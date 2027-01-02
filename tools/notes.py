#!/usr/bin/env python3
"""Check the notes beside a part of the funnel edition: tools/notes.py PART (or all)."""
import json, pathlib, re, sys
R = pathlib.Path(__file__).resolve().parent.parent; E = R/"edition"
TOPICS = {"strands", "space", "disks", "floer", "counts", "gradings", "mirror"}; SCENES = {"red", "adjacent", "same", "cover", "pentagon", "faces", "surfaces", "turns", "points"}
BANNED = r"\u2014| -- |\bnot (?:just|only|merely)\b|\bnote that\b|\bcrucial|\bkey (?:insight|step|idea|point)\b|\bin essence\b|\bessentially\b|\bintuitively\b|\bthink of\b|\btells us\b|\bencod|\bcaptur|\blives? (?:in|on)\b|\bleverag|\bunlock|\bdelve|\bsimply\b|\bclearly\b|\bobviously\b|\bof course\b|\bit is easy to see\b|\brobust\b|\bin other words\b|\bat its heart\b|\bpowerful\b|\belegant\b|\bbeautiful"
COMMAND = r"(?:Take|Put|Follow|Write|Compare|Try|Start|Fix|Set|Consider|Suppose|Draw|Imagine|Choose|Place|Move|Replace|Remove|Add|Now|Count|Read|Look|Trace|Test|Keep|Use|Give|Join|Turn|Cut|Rotate)\b"
STATUS = r"(?:This|It|The statement|The declaration)(?: step)? is (?:stated|proved|not proved|a definition)\b|\bstated and not proved\b"
RELATIVE = r"above|below|here|there|this|next (?:paragraph|section|passage)|(?:the )?previous (?:paragraph|section|passage)|the next paragraphs?|preceding paragraph|earlier|later"
def sentences(s): return [x for x in re.split(r"(?<=[.?!])\s+(?=[A-Z$])", re.sub(r"\$[^$]*\$", "X", re.sub(r"<[^>]*>", "", s))) if x.strip()]
def words(s): return len(re.sub(r"\s+", " ", re.sub(r"<[^>]*>|\$[^$]*\$", " X ", s)).split())
def passages(t):
    m = list(re.finditer(r"\\psg\{([^}]*)\}", t)); return {x[1]: t[x.end():(m[k+1].start() if k+1 < len(m) else len(t))] for k, x in enumerate(m)}
text = {}
for f in sorted((E/"short/parts").glob("*.tex")): text[f.stem] = passages(re.sub(r"(?<!\\)%.*", "", f.read_text()))
text["0"] = {k.replace("0-", "abstract-", 1): v for k, v in text["0"].items()}
every = {i: b for p in text.values() for i, b in p.items()}
def roles(name):
    f = E/f"figures/{name}.svg"; return {r for c in re.findall(r'class="([^"]*)"', f.read_text()) for r in re.findall(r"\b[fs]-([a-z]+(?:-[bc])?)(?= |$)", c)} if f.exists() else set()
STYLE = set(re.findall(r"\\definecolor\{([a-z]+(?:-[bc])?)\}", (E/"figures/figstyle.sty").read_text()))
def rules(k, n):
    """What has to be settled in the note beside passage k."""
    bad = []; say = lambda s: bad.append(f"{k}: {s}")
    if n.get("topic") not in TOPICS: say(f"topic {n.get('topic')}")
    if "scene" in n and n["scene"] not in SCENES: say(f"scene {n['scene']}")
    pts, rows, guide = n.get("points", []), n.get("rows", []), n.get("guide", []); body = every.get(k, ""); fig = bool(re.search(r"\\begin\{x?figure\}", body))
    if not 1 <= len(pts) <= 4: say(f"{len(pts)} points")
    if len(rows) > 3: say(f"{len(rows)} questions")
    if fig and not 3 <= len(guide) <= 6: say(f"a figure with {len(guide)} steps")
    if guide and not fig: say("a guide without a figure")
    if fig:
        have = set().union(*[roles(x) for x in re.findall(r"\\drawing\{([^}]*)\}", body)] or [set()]) or STYLE
        for s in guide:
            if x := [r for r in s.get("light", []) if r not in have]: say(f"light {x} does not occur in the drawing ({', '.join(sorted(have))})")
            if words(s["text"]) > 45: say(f"a step with {words(s['text'])} words")
    for p in pts:
        if not 1 <= words(p["lead"]) <= 9 or not p["lead"].endswith("."): say(f"the heading “{p['lead']}” is not a noun phrase or a statement of at most nine words")
        if not p.get("words"): say(f"“{p['lead']}” names no phrase of its passage (words)")
        if not 12 <= words(p["text"]) <= 80: say(f"“{p['lead']}” has {words(p['text'])} words")
        tie = p.get("lean") or {}
        for part in ("says", "differs"):
            if words(tie.get(part, "")) > 55: say(f"{part} of {tie['name']} has {words(tie[part])} words")
            if m := re.search(STATUS, tie.get(part, "")): say(f"“{m[0]}” in the comparison with {tie['name']}. The page shows above it whether the code is a proof")
        for t in (p["text"], tie.get("says", ""), tie.get("differs", "")):
            if "?" in re.sub(r"\$[^$]*\$|<[^>]*>", "", t): say(f"a question inside “{t[:60]}”. Questions stand in `rows`")
            if sum(bool(re.match(COMMAND, x)) for x in sentences(t)) > 1: say(f"a chain of commands in “{t[:60]}”")
            for x in sentences(t):
                if words(x) > 42: say(f"a sentence with {words(x)} words: {x[:70]}")
        # The build checks quotations against rendered text with the reader’s own matcher.
    for r in rows:
        if words(r["q"]) > 16 or not r["q"].endswith("?"): say(f"question “{r['q']}”")
        if words(r["html"]) > 90: say(f"the answer to “{r['q']}” has {words(r['html'])} words")
    everything = [p["lead"]+" "+p["text"] for p in pts]+[p["lean"][x] for p in pts if p.get("lean") for x in ("says", "differs")]+[r["q"]+" "+r["html"] for r in rows]+[s["text"] for s in guide]
    for s in everything:
        if m := re.search(BANNED, re.sub(r"\$[^$]*\$", " ", s), re.I): say(f"“{m[0]}” in: {s[:90]}")
        if s.count("$") % 2: say(f"an odd number of dollar signs: {s[:80]}")
        for h in re.findall(r'href="([^"]*)"', s):
            if h.startswith("#/"):
                if h[2:] not in every and not h.startswith("#/ref-"): say(f"link to {h}, which is no passage")
            elif not h.startswith("https://") and h != "licences.txt": say(f"link to {h}")
        if t := set(re.findall(r"</?([a-z]+)", s))-{"i", "a", "sup", "sub"}: say(f"tags {t}")
        for h in re.findall(r"<a[^>]*>([^<]*)</a>", s):
            if re.fullmatch(RELATIVE, h.strip(), re.I): say(f"the link “{h}” does not name its place")
        if m := re.search(r".{0,20}\\['`\"^~=.](?![a-z]).{0,12}", s): say(f"an accent in a formula, where a plain sign is meant: {m[0]}")
    for x in [*pts, *rows]:
        s = x.get("source")
        if s and (not s.get("title") or not s.get("who") or not re.match(r"https://|#/", s.get("to", ""))): say(f"source {s}")
        if s and s["to"].startswith("https") and not s.get("where"): say(f"the source “{s['title'][:50]}” has no exact place")
    for x in n.get("symbols", []):
        if words(x["meaning"]) > 32: say(f"the meaning of {x['symbol']} has {words(x['meaning'])} words")
    for x in [*n.get("uses", []), *(n.get("usedBy") or [])]:
        if words(x["why"]) > 40: say(f"the reason for the link to {x['id']} has {words(x['why'])} words")
    return bad
def check(part):
    bad = []; f = R/f"web/content/notes/{part}.json"
    if not f.exists(): return [f"{f.relative_to(R)} does not exist"]
    try: d = json.loads(f.read_text())
    except json.JSONDecodeError as e: return [str(e)]
    ids = list(text.get(part, {})); leads = {}
    bad += [f"{i} has no note" for i in ids if i not in d]+[f"{k} is no passage of part {part}" for k in d if k not in ids]
    if not bad and list(d) != ids: bad.append("the entries are not in the order of the text")
    for k, n in d.items():
        bad += rules(k, n)
        for p in n.get("points", []): leads.setdefault(p["lead"], []).append(k)
    bad += [f"the lead “{l}” stands {len(v)} times ({', '.join(v[:4])})" for l, v in leads.items() if len(v) > 2]
    return bad
if __name__ == "__main__":
    parts = [p for p in sys.argv[1:] if p != "all"] or list(text); wrong = 0
    for p in parts:
        b = check(p); wrong += len(b); print(f"{p}: {'all checks passed' if not b else str(len(b))+' to settle'}"); print("\n".join("- "+x for x in b))
    sys.exit(bool(wrong))
