#!/usr/bin/env python3
"""Check the glossary and show where its terms stand in the texts:

    tools/glossary.py [FILE ...] [--uses ID]      without a file, web/content/glossary.json

An entry: id, term, group, forms (every way in which the texts write it), plain (what it is), example (from this paper), at (the passage of the
funnel edition that defines it), sources ([{cite, where, url}]), and not (passages where the word means something else)."""
import collections, html, json, pathlib, re, sys
R = pathlib.Path(__file__).resolve().parent.parent; args = sys.argv[1:]; uses = args[args.index("--uses")+1] if "--uses" in args else None
files = [a for i, a in enumerate(args) if not a.startswith("--") and (not i or args[i-1] != "--uses")] or [str(R/"web/content/glossary.json")]
GROUPS = ["space", "floer", "diagrams", "covers"]; bad = []
def text(h): return html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", re.sub(r"<annotation.*?</annotation>", "", h)))).replace("\u2060", "")
def passages(name): return {p["id"]: p for s in json.loads((R/f"web/public/data/{name}.json").read_text())["sections"] for p in s["passages"] if p["kind"] != "ref"}
ours, theirs = passages("funnel"), passages("original"); words = {k: text(p["html"]) for k, p in {**ours, **theirs}.items()}
all_ = [t for f in files for t in json.loads(pathlib.Path(f).read_text())]; seen, forms = set(), {}
for t in all_:
    say = lambda x: bad.append(f"{t.get('id')}: {x}")
    for k in ("id", "term", "group", "forms", "plain", "sources"):
        if not t.get(k): say(f"has no {k}")
    if set(t)-{"id", "term", "group", "forms", "plain", "example", "at", "sources", "not"}: say(f"unknown fields {set(t)}")
    if t.get("id") in seen: say("stands twice")
    seen.add(t.get("id"))
    if t.get("group") not in GROUPS: say(f"group is none of {GROUPS}")
    if t.get("at") and t["at"] not in ours: say(f"at names no passage of the funnel edition: {t['at']}")
    for n in t.get("not", []):
        if n not in words: say(f"not names no passage: {n}")
    for k, most in (("plain", 50), ("example", 45)):
        x = t.get(k, ""); n = len(re.sub(r"\$[^$]*\$", "x", x).split())
        if n > most: say(f"{k} has {n} words, more than {most}")
        if x.count("$") % 2: say(f"{k} has an open formula")
        if m := re.search(r"—|–(?=\s)|\b(rests on|leaves out|lives|talks|speaks|simply|just|basically|essentially|crucial|key)\b|, not \b", x): say(f"{k} has “{m[0]}”")
    for s in t.get("sources", []):
        if not s.get("cite") or not s.get("where"): say("a source has no cite or no place in it")
    for f in t.get("forms", []):
        if f.lower() in forms and forms[f.lower()] != t["id"]: say(f"“{f}” also belongs to {forms[f.lower()]}")
        forms[f.lower()] = t["id"]
find = re.compile(r"(?<![\w-])("+"|".join(re.escape(f) for f in sorted(forms, key=len, reverse=True))+r")(?![\w-])", re.I) if forms else None
count = collections.defaultdict(lambda: [0, 0]); used = collections.Counter(); skip = {t["id"]: set(t.get("not", [])) for t in all_ if t.get("id")}
for k, x in words.items():
    for m in find.finditer(x) if find else []:
        i = forms[m[1].lower()]; used[m[1].lower()] += 1
        if k in skip[i]: continue
        count[i][k not in ours] += 1
        if uses == i: print(f"  {k}: …{x[max(0, m.start()-50):m.start()]}[{m[1]}]{x[m.end():m.end()+50]}…")
for t in all_:
    if not count[t["id"]][0] and not count[t["id"]][1]: bad.append(f"{t['id']}: its forms occur in neither text")
    for f in t.get("forms", []):
        if not used[f.lower()]: bad.append(f"{t['id']}: the form “{f}” never occurs (or only within a longer form)")
print("\n".join(f"  {t['id']}: {count[t['id']][0]} in the funnel edition, {count[t['id']][1]} in the paper" for t in all_) if not uses else "")
print(f"{len(all_)} terms, {len(bad)} faults"); print("\n".join("  "+b for b in bad)); sys.exit(bool(bad))
