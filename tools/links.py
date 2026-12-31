#!/usr/bin/env python3
"""Build the reader records and Literature Links from the same phrase readings.

Run after tools/layers.py. With --check validate the inputs and compare the generated
outputs without rewriting them. The labeled links and library annotations in
literature-links/ remain available alongside the phrase-specific annotations.
"""
import hashlib, json, pathlib, re, sys, subprocess
import reader
import time
R = pathlib.Path(__file__).resolve().parent.parent; TEX = R/"paper/original/main.tex"; tex = TEX.read_text()
REPO = "https://github.com/wcook04/coulomb-reader"; LIBRARY = "https://github.com/FormalCommons/symplectic-geometry"
source = json.loads((R/"literature-links/declarations.json").read_text()); inv, places = source["declarations"], source["places"]; related = json.loads((R/"literature-links/library.json").read_text()); bad = []
live = "\n".join(re.sub(r"(?<!\\)%.*", "", l) for l in tex.split("\n"))
def line_of(x):
    """The line on which the declaration starts. In its file the name can stand without the namespaces that are open there."""
    parts = x["name"].split("."); short = "|".join(re.escape(".".join(parts[k:])) for k in range(len(parts)))
    start = re.compile(rf"(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|private)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev|class|instance)\s+(?:{short})(?![\w.'])")
    hits = [k+1 for k, l in enumerate((R/"lean"/x["file"]).read_text().split("\n")) if start.match(l)]
    if len(hits) != 1: bad.append(f"{x['name']}: {len(hits)} declarations with this name in {x['file']}")
    return hits[0] if hits else 1
def block(file, line):
    """The declaration that starts at `line` (with its docstring), up to the next empty line; the proof of a long theorem is left out."""
    l = (R/"lean"/file).read_text().split("\n"); a = line-1
    if not l[a].lstrip().startswith("/--"):
        k = a-1
        while k >= 0 and l[k].lstrip().startswith("@["): k -= 1
        if k >= 0 and l[k].rstrip().endswith("-/"):
            while k >= 0 and not l[k].lstrip().startswith("/-"): k -= 1
            if k >= 0 and l[k].lstrip().startswith("/--"): a = k
    # A local include supplies hypotheses to a theorem. Keep it and any local attributes.
    while a > 0 and re.fullmatch(r"(?:@\[.*\]|(?:include|open|variable) .* in)", l[a-1].strip()):
        a -= 1
    z, deep = a, 0
    while z < len(l) and (l[z].strip() or deep > 0): deep += l[z].count("/-")-l[z].count("-/"); z += 1
    code = l[a:z]; cut = next((k for k, x in enumerate(code) if re.search(r":= by\s*$|^\s+by\s*$", x)), None)
    if cut is not None and z-a-cut > 14: code = code[:cut+1]+[f"  -- the proof has {z-a-cut-1} lines"]
    return a+1, "\n".join(code)
def place(x):
    if x.get("label"):
        if live.count("\\label{"+x["label"]+"}") != 1: bad.append(f"{x['name']}: the label {x['label']!r} stands {live.count(chr(92)+'label{'+x['label']+'}')} times in main.tex")
        return {"label": x["label"]}
    if x.get("lines"): return {"lines": x["lines"]}
    return None
base = related[0]["subject"][0]; subject = lambda loc, title: [{**{k: v for k, v in base.items() if k not in ("location", "title")}, "uri": "../paper/original/main.tex", "sha256": hashlib.sha256(TEX.read_bytes()).hexdigest(), "location": loc, "title": title}]
items, rows = {}, []
for x in inv:
    line = line_of(x); first, code = block(x["file"], line); kind = x["status"]; loc = place(x)
    items[x["name"]] = item = {"title": x["title"], "name": x["name"], "file": x["file"], "line": first, "to": f"{REPO}/blob/main/lean/{x['file']}#L{first}", "code": code, "from": "here", "status": kind, "says": x["says"]}
    if x.get("differs"): item["differs"] = x["differs"]
    if kind == "proved" and reader.assumes_main_theorem(code): item["assumes"] = True
    if loc:
        if x.get("relation") not in ("exactMatch", "closeMatch", "broadMatch", "narrowMatch", "relatedMatch"): bad.append(f"{x['name']}: relation {x.get('relation')!r}")
        rows.append({"subject": subject(loc, x["paper"]), "object": [{"type": "lean", "uri": "../lean", "location": {"declaration": x["name"], "module": x["file"][:-5].replace("/", "."), "lines": [line]}}],
                     "relation": x["relation"], "status": "formalized" if kind != "stated" else "partial", "kind": x.get("kind", "definition" if kind == "definition" else "theorem"), "id": re.sub(r"[^a-z0-9]+", "-", x["name"].lower()).strip("-"),
                     "note": (x["says"]+(" "+x["differs"] if x.get("differs") else "")+(" The declaration is a proposition; no proof of it is given in Lean." if kind == "stated" else "")).strip()})
funnel = "\n".join(re.sub(r"(?<!\\)%.*", "", f.read_text()) for f in sorted((R/"edition/short/parts").glob("*.tex")))
for at, names in places.items():
    if at[0] == "#" and "\\psg{"+at[1:]+"}" not in funnel: bad.append(f"{at}: no passage of the funnel edition")
    if at[0] != "#" and ("\\label{"+at+"}" not in live or "\\label{"+at+"}" not in funnel): bad.append(f"{at}: this label does not stand in both texts")
    bad += [f"{at}: {n} is not in the list" for n in names if n not in items]
shown = {n: items[n] for n in items if any(n in v for v in places.values())}
for r in related: rows.append({**r, "subject": subject(r["subject"][0]["location"], r["subject"][0]["title"])})
def check(v, s, at, root):
    """The part of JSON Schema that companion.schema.json uses."""
    if "$ref" in s: return check(v, root["$defs"][s["$ref"].rsplit("/", 1)[1]], at, root)
    t = {"object": dict, "array": list, "string": str, "integer": int}.get(s.get("type")); e = []
    if t and not isinstance(v, t): return [f"{at}: not of type {s['type']}"]
    if "enum" in s and v not in s["enum"]: e.append(f"{at}: {v!r} is not allowed")
    if isinstance(v, str):
        if len(v) < s.get("minLength", 0): e.append(f"{at}: empty")
        if "pattern" in s and not re.search(s["pattern"], v): e.append(f"{at}: {v!r} does not fit the pattern")
    if isinstance(v, int) and v < s.get("minimum", v): e.append(f"{at}: too small")
    if isinstance(v, list):
        if len(v) < s.get("minItems", 0) or len(v) > s.get("maxItems", 1e9): e.append(f"{at}: wrong number of entries")
        if isinstance(s.get("items"), dict): e += [y for k, x in enumerate(v) for y in check(x, s["items"], f"{at}[{k}]", root)]
    if isinstance(v, dict):
        e += [f"{at}: {k} is missing" for k in s.get("required", []) if k not in v]; p = s.get("properties", {}); q = s.get("patternProperties", {})
        for k, x in v.items():
            hit = [p[k]] if k in p else []; hit += [y for r, y in q.items() if re.search(r, k)]
            if not hit and s.get("additionalProperties") is False: e.append(f"{at}: unknown field {k}")
            for y in hit:
                if isinstance(y, dict): e += check(x, y, f"{at}.{k}", root)
    for y in s.get("allOf", []): e += check(v, y, at, root)
    if "if" in s: e += check(v, s["then"] if not check(v, s["if"], at, root) else s.get("else", {}), at, root)
    if "const" in s and v != s["const"]: e.append(f"{at}: not {s['const']!r}")
    if "oneOf" in s and (n := sum(not check(v, y, at, root) for y in s["oneOf"])) != 1: e.append(f"{at}: fits {n} of the forms, not one")
    if "anyOf" in s and all(check(v, y, at, root) for y in s["anyOf"]): e.append(f"{at}: fits none of the forms")
    if "not" in s and not check(v, s["not"], at, root): e.append(f"{at}: has a form that is excluded")
    return e
about = (R/"formalization.yaml").read_text()
named = re.findall(r'declaration: "([^"]+)"\s+file: "lean/([^"]+)"', about)+[(n, m.replace(".", "/")+".lean") for n, m in re.findall(r'lean: "([^"]+)"\s+module: "([^"]+)"', about)]
if len(named) != len(re.findall(r"^\s+(?:- )?(?:declaration|lean): ", about, re.M)): bad.append("formalization.yaml: a declaration without its file")
for name, file in named: line_of({"name": name, "file": file})
if "--verify-sources" in sys.argv:
    # Serial requests, leaving the public repository a pause between requests.
    for url in reader.load(reader.CONTENT / "sources.json"):
        if not url.startswith("https://"):
            sys.exit(f"Expected an HTTPS source: {url}")
        result = subprocess.run(["curl", "--fail", "--location", "--silent", "--show-error",
                                 "--proto", "=https", "--max-time", "25", "--output", "/dev/null", url])
        if result.returncode:
            bad.append(f"source did not resolve: {url}")
        time.sleep(3.1)

joined = reader.join(items, places, block, bad)
if not bad:
    rows.extend(reader.literature(joined, subject))
schema = reader.load(R/"tools/schema/companion.schema.json")
for r in rows:
    bad += [f"{r['id']}: {m}" for m in check(r, schema, "", schema)]
if len({r["id"] for r in rows}) < len(rows):
    bad.append("two annotations with one id")
if bad:
    sys.exit("\n".join(sorted(bad)))

subprocess.run(["node", "--experimental-strip-types", "scripts/check-passages.ts"], cwd=R/"web",
               input=json.dumps(joined, ensure_ascii=False), text=True, check=True)
# Keep the legacy label-based projection for existing consumers.
outputs = {
    **dict(reader.projections(joined)),
    R/"literature-links/coulomb.jsonl": "".join(json.dumps(r, ensure_ascii=False)+"\n" for r in rows),
    R/"web/content/lean.json": json.dumps({"places": places, "items": shown}, indent=1, ensure_ascii=False)+"\n",
}
if "--check" in sys.argv:
    for path, data in outputs.items():
        if not path.exists() or path.read_text() != data:
            sys.exit(f"Out of date: {path.relative_to(R)}. Run python3 tools/links.py")
else:
    for path, data in outputs.items():
        reader.write(path, data)
print(f"{len(rows)} Literature Links fit the schema. {len(joined['records'])} passage records checked.")
