"""Tag each problem in problems.jsonl as machine-checkable or not, using Claude. Writes classified.jsonl.
Resumable: problems already in classified.jsonl are skipped.

setup:  pip install anthropic   then   ant auth login   (or set ANTHROPIC_API_KEY)
usage:  python classify.py [max_new]
"""
import json, os, sys
import anthropic

IN, OUT = "problems.jsonl", "classified.jsonl"
MODEL = "claude-haiku-5-5"

SYSTEM = """You triage scraped text (paper abstracts, Q&A questions) for a catalogue of OPEN chemistry problems
whose solutions can be checked by a program, like the Erdos problems catalogue for math.

Decide:
- is_open_problem: does the text pose or point to a question nobody has answered yet? A how-to or homework
  question, a tool announcement, or a paper that only solves something is not an open problem.
- checkable: could a submitted answer be verified by code or a formal proof, without new lab experiments
  or expert judgement? Examples that qualify: a counterexample to a chemical-graph-index conjecture,
  more terms of an isomer count, a lower-energy cluster structure, a molecule beating a computed score,
  a proof in Lean. A question that needs a new experiment, or whose "answer" is an explanation, does not.
- kind: the best fitting category.
- statement: the open problem restated in one precise sentence (empty if not an open problem).
- verifier: one sentence on how a program would check a claimed solution (empty if not checkable)."""

SCHEMA = {
    "type": "object",
    "properties": {
        "is_open_problem": {"type": "boolean"},
        "checkable": {"type": "boolean"},
        "kind": {"type": "string", "enum": [
            "proof_or_counterexample", "enumeration", "optimization_record",
            "computed_property", "experimental", "conceptual", "not_a_problem"]},
        "statement": {"type": "string"},
        "verifier": {"type": "string"},
    },
    "required": ["is_open_problem", "checkable", "kind", "statement", "verifier"],
    "additionalProperties": False,
}


def classify(client, p):
    r = client.messages.create(  # Haiku has no server-side refusal fallback; refusals are just recorded
        model=MODEL,
        max_tokens=2048,
        system=SYSTEM,
        output_config={"effort": "low", "format": {"type": "json_schema", "schema": SCHEMA}},
        messages=[{"role": "user", "content": f"Source: {p['source']}\nTitle: {p['title']}\n\n{p.get('text') or ''}"}],
    )
    if r.stop_reason == "refusal":
        return {"error": "refusal"}
    if r.stop_reason == "max_tokens":
        return {"error": "max_tokens"}
    return json.loads(next(b.text for b in r.content if b.type == "text"))


def main():
    max_new = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    done = set()
    if os.path.exists(OUT):
        with open(OUT, encoding="utf-8") as f:
            done = {(p["source"], str(p["id"])) for p in map(json.loads, f)}
    client = anthropic.Anthropic()
    n = kept = 0
    with open(IN, encoding="utf-8") as fin, open(OUT, "a", encoding="utf-8") as fout:
        for p in map(json.loads, fin):
            if (p["source"], str(p["id"])) in done or n >= max_new:
                continue
            try:
                p["triage"] = classify(client, p)
            except anthropic.APIStatusError as e:
                print(f"{p['source']} {p['id']}: API error {e.status_code}, skipping", file=sys.stderr)
                continue
            fout.write(json.dumps(p, ensure_ascii=False) + "\n")
            fout.flush()
            n += 1
            t = p["triage"]
            if t.get("is_open_problem") and t.get("checkable"):
                kept += 1
                print(f"+ [{t['kind']}] {t['statement'][:110]}")
    print(f"classified {n} new, {kept} open and checkable -> {OUT}")


if __name__ == "__main__":
    main()
