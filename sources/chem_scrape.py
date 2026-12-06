"""Pull candidate open chemistry problems from arXiv, ChemRxiv and Stack Exchange into problems.jsonl.
Then run classify.py to tag which ones are machine-checkable.

usage: python chem_scrape.py [max_per_query]
"""
import gzip, json, re, sys, time, urllib.parse, urllib.request
import xml.etree.ElementTree as ET

UA = {"User-Agent": "chem-open-problems-scraper/0.1"}
OUT = "problems.jsonl"

CHEMRXIV_TERMS = ["conjecture", "open problem", "remains unknown", "remains unsolved", "unresolved question"]
SE_SITES = ["chemistry", "mattermodeling"]
OPEN = '(abs:conjecture OR abs:"open problem" OR abs:"open question" OR abs:"remains unknown" OR abs:"remains unsolved")'
ARXIV_QUERIES = [
    f"(cat:physics.chem-ph OR cat:cond-mat.mtrl-sci) AND {OPEN}",
    '(abs:"Wiener index" OR abs:"Randic index" OR abs:"Zagreb index" OR abs:benzenoid OR abs:"chemical graph"'
    f' OR abs:fullerene OR abs:"Kekule structure") AND {OPEN}',
    '(cat:math.DS OR cat:q-bio.MN OR cat:math.CA OR cat:math.AG) AND (abs:"reaction network" OR abs:"reaction networks"'
    f' OR abs:"mass-action" OR abs:"mass action") AND {OPEN}',
]
ATOM = {"a": "http://www.w3.org/2005/Atom"}


def get(url):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=30) as r:
        data = r.read()
        if r.headers.get("Content-Encoding") == "gzip" or data[:2] == b"\x1f\x8b":
            data = gzip.decompress(data)
    return json.loads(data)


def strip_html(s):
    return re.sub(r"<[^>]+>", " ", s or "").strip()


def arxiv(limit):
    for query in ARXIV_QUERIES:
        start = 0
        while start < limit:
            q = urllib.parse.urlencode({"search_query": query, "start": start, "max_results": 100,
                                        "sortBy": "submittedDate", "sortOrder": "descending"})
            try:
                req = urllib.request.Request(f"https://export.arxiv.org/api/query?{q}", headers=UA)
                with urllib.request.urlopen(req, timeout=60) as r:
                    entries = ET.fromstring(r.read()).findall("a:entry", ATOM)
            except Exception as e:
                print(f"arxiv failed: {e}", file=sys.stderr)
                break
            if not entries:
                break
            for e in entries:
                url = e.findtext("a:id", "", ATOM)
                yield {
                    "source": "arxiv",
                    "id": url.rsplit("/abs/", 1)[-1],
                    "url": url,
                    "title": " ".join(e.findtext("a:title", "", ATOM).split()),
                    "text": " ".join(e.findtext("a:summary", "", ATOM).split()),
                    "tags": [c.get("term") for c in e.findall("a:category", ATOM)],
                    "date": e.findtext("a:published", "", ATOM),
                    "query": ["chem/materials", "chemical graph theory", "reaction networks"][ARXIV_QUERIES.index(query)],
                }
            start += 100
            time.sleep(3)  # arXiv asks for 3s between calls


def chemrxiv(limit):
    # ChemRxiv's own API is behind a Cloudflare challenge; Crossref indexes all ChemRxiv DOIs (prefix 10.26434).
    for term in CHEMRXIV_TERMS:
        offset = 0
        while offset < limit:
            q = urllib.parse.urlencode({"filter": "prefix:10.26434", "query": term, "rows": 50,
                                        "offset": offset, "select": "DOI,title,abstract,created"})
            try:
                items = get(f"https://api.crossref.org/works?{q}")["message"]["items"]
            except Exception as e:
                print(f"chemrxiv '{term}' failed: {e}", file=sys.stderr)
                break
            if not items:
                break
            for it in items:
                # Crossref matches words loosely; keep only exact-phrase hits
                blob = f"{(it.get('title') or [''])[0]} {it.get('abstract') or ''}".lower()
                if term not in blob:
                    continue
                yield {
                    "source": "chemrxiv",
                    "id": it["DOI"],
                    "url": f"https://doi.org/{it['DOI']}",
                    "title": (it.get("title") or [""])[0],
                    "text": strip_html(it.get("abstract")),
                    "query": term,
                    "date": it.get("created", {}).get("date-time"),
                }
            offset += 50
            time.sleep(3)  # Crossref returns 429 at 1s spacing


def stackexchange(limit):
    for site in SE_SITES:
        page = 1
        while (page - 1) * 100 < limit:
            q = urllib.parse.urlencode({"site": site, "pagesize": 100, "page": page,
                                        "order": "desc", "sort": "votes", "filter": "withbody"})
            try:
                d = get(f"https://api.stackexchange.com/2.3/questions/unanswered?{q}")
            except Exception as e:
                print(f"stackexchange {site} failed: {e}", file=sys.stderr)
                break
            for it in d.get("items", []):
                yield {
                    "source": f"se:{site}",
                    "id": it["question_id"],
                    "url": it["link"],
                    "title": strip_html(it["title"]),
                    "text": strip_html(it.get("body")),
                    "tags": it.get("tags", []),
                    "score": it.get("score"),
                    "date": it.get("creation_date"),
                }
            if not d.get("has_more") or d.get("quota_remaining", 1) <= 0:
                break
            time.sleep(d.get("backoff", 0) + 0.5)
            page += 1


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    seen, counts = set(), {}
    with open(OUT, "w", encoding="utf-8") as f:
        for src in (arxiv(limit), chemrxiv(limit), stackexchange(limit)):
            for p in src:
                key = (p["source"], p["title"].lower())  # title, not id: ChemRxiv versions get separate DOIs
                if key in seen:
                    continue
                seen.add(key)
                f.write(json.dumps(p, ensure_ascii=False) + "\n")
                counts[p["source"]] = counts.get(p["source"], 0) + 1
    print(f"wrote {sum(counts.values())} problems to {OUT}: {counts}")


if __name__ == "__main__":
    main()
