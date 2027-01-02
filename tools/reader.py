"""Join each passage to its note, source passages, dependencies and Lean declarations."""
import hashlib
import html
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[1]
WEB = ROOT / "web"
CONTENT = WEB / "content"
DATA = WEB / "public/data"


def unique(entries):
    obj = {}
    for key, value in entries:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def load(path):
    return json.loads(path.read_text(), object_pairs_hook=unique)


def write(path, value):
    if not path.exists() or path.read_text() != value:
        path.parent.mkdir(parents=True, exist_ok=True)
        temp = path.with_suffix(path.suffix + ".tmp")
        temp.write_text(value)
        temp.replace(path)


def paper(version):
    return {p["id"]: p for s in load(DATA / (version + ".json"))["sections"] for p in s["passages"]}


def declarations():
    """Index public declarations in the project's namespaces, preserving line numbers."""
    found = {}
    start = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|public|unsafe)\s+)*"
        r"(theorem|lemma|def|structure|inductive|abbrev|class|instance)\s+([\w.'₀-₉]+)")
    for path in sorted((ROOT / "lean/CoulombFloer").glob("*.lean")):
        ns = []
        text = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n" * m[0].count("\n"), path.read_text(), flags=re.S)
        for line, s in enumerate(text.splitlines(), 1):
            if s.startswith("namespace "):
                ns.append(s.split()[1])
            elif ns and s.strip() == "end " + ns[-1]:
                ns.pop()
            m = start.match(s)
            if m and m[2] != "where":
                name = ".".join([*ns, m[2]])
                if name in found:
                    raise ValueError(f"ambiguous Lean name {name}")
                found[name] = (f"CoulombFloer/{path.name}", line, m[1])
    return found


# A predicate with arguments defines a condition. It is only an outstanding claim
# when the source asks for a proof of that condition. Old entries have explicit
# status in declarations.json. New Prop statements default to "stated".
PREDICATES = {
    "IsMinuscule", "IsElementary", "GeneratingFamily", "LocalMove", "BaseTriangle", "PositiveCurve", "BigonSigns",
    "CofinalSpeed", "TriangleSheets", "FibreCorner", "OneZeroMap", "CrossFiltration",
    "VertexFiltration", "RobustDiagram", "LowerCompetitor",
    "DiagramEmbedding", "BoundaryCofinality", "ExtendsMultiplier", "CylinderCorner",
    "CylinderTriangle", "SingleDisk", "DiskCount", "DoubleCross", "AvoidsPuncture",
    "DisjointPair", "PositivePair", "PairCorner", "PairTriangle", "PairBigon", "PairProduct", "PositiveUnordered", "ArgumentChange",
    "BranchPole", "DotPairAt",
}


def status_of(name, file, kind, code):
    if kind in ("lemma", "theorem"):
        return "proved"
    if (kind == "def" and file.startswith("CoulombFloer/Reader") and
            name.removeprefix("Coulomb.") not in PREDICATES and
            re.search(r":\s*Prop\s*:=", code)):
        return "stated"
    return "definition"


def assumes_main_theorem(code):
    """Whether a proved result has the main theorem, which Lean does not prove, among its hypotheses."""
    signature = re.sub(r"/--.*?-/", "", code, flags=re.S).split(":= by")[0]
    return bool(re.search(r"\(\s*\w+\s*:\s*MainTheorem\w*", signature))


def passage_notes():
    notes = {}
    for f in sorted((CONTENT / "notes").glob("*.json")):
        if f.name == "sample.json":
            continue
        part = load(f)
        if notes.keys() & part.keys():
            raise ValueError(f"{f.name}: duplicate notes {notes.keys() & part.keys()}")
        notes.update(part)
    return notes


def graph_for(records, passages, errors):
    """Preserve the proof spine and citations. Merge the passage-level edges."""
    old = load(CONTENT / "graph.json")
    ids, nodes, edges = {}, {}, {}
    for node in old["nodes"]:
        key, name = node["id"], node["name"]
        target = next((i for i, p in passages.items() if p.get("label") == key), None)
        if not target:
            target = next((i for i, p in passages.items() if p.get("n") and
                           f"{p.get('what')} {p['n']}" == name), None)
        if name.startswith("Section "):
            target = name.split()[1] + "-1"
        if name == "Equation (2)":
            target = next(i for i, p in passages.items() if 'class="eq-n">(2)<' in p["html"])
        if not target and not node.get("cited") and not node.get("at"):
            errors.append(f"unresolved graph node {key}")
        ids[key] = target or key
        nodes[ids[key]] = {**node, "id": ids[key]}
    for node in nodes.values():
        if node.get("cited"):
            for number in re.findall(r"\[(\d+)", node["name"]):
                if f"ref-{number}" not in passages:
                    errors.append(f"missing reference {number} in the graph")
        if "at" in node:
            node["at"] = ids.get(node["at"], next((i for i,p in passages.items() if p.get("label") == node["at"]), node["at"]))
            if node["at"] not in records:
                errors.append(f"unknown graph destination {node['at']}")
    for edge in old["edges"]:
        a, b = ids[edge["from"]], ids[edge["to"]]
        if not edge["why"].strip():
            errors.append(f"no reason for {a} to {b}")
        edges[a, b] = {**edge, "from": a, "to": b}
    proof_keys = list(edges)
    spine = {ids[s["id"]]: {**s, "id": ids[s["id"]]} for s in old["spine"]}
    for i, record in records.items():
        p, note = passages[i], record["note"]
        if "spine" in note:
            if i not in spine or not note["spine"].strip():
                errors.append(f"{i}: no proof step for this summary")
            else:
                spine[i]["says"] = note["spine"]
        sec, number = i.split("-")
        name = f"{p['what']} {p['n']}" if p.get("what") and p.get("n") else (
            f"Abstract ¶{number}" if sec == "abstract" else f"§{sec} ¶{number}")
        nodes.setdefault(i, dict(id=i, name=name, title=p.get("name") or note["points"][0]["lead"].rstrip("."),
                                 section=sec, kind=p["kind"], topic=note["topic"]))
        if "graphTitle" in note:
            if not note["graphTitle"].strip():
                errors.append(f"{i}: empty graph title")
            nodes[i]["title"] = html.escape(note["graphTitle"])
        for side in ("uses", "usedBy"):
            for rel in note.get(side, []):
                other = rel["id"]
                if i == other or (other not in records and not nodes.get(other, {}).get("cited")):
                    errors.append(f"{i}: invalid graph connection to {other}")
                    continue
                if not rel.get("why", "").strip():
                    errors.append(f"{i}: no reason for graph connection to {other}")
                a, b = (other, i) if side == "uses" else (i, other)
                # A shared legacy card may point to a special case. A note can
                # replace that card on this edge without changing any other use.
                if "replaces" in rel:
                    old_key = (rel["replaces"], i) if side == "uses" else (i, rel["replaces"])
                    if old_key not in proof_keys or (a, b) in edges:
                        errors.append(f"{i}: cannot retarget proof edge {old_key}")
                        continue
                    proof_keys[proof_keys.index(old_key)] = (a, b)
                    edges[a, b] = edges.pop(old_key)
                # Some links explain a limitation of a comparison. They help
                # readers navigate but are not hypotheses of the proof.
                if rel.get("contextOnly"):
                    if (a, b) not in proof_keys:
                        errors.append(f"{i}: no proof edge to qualify from {a} to {b}")
                    else:
                        proof_keys.remove((a, b))
                edges[a, b] = {**edges.get((a, b), {}), "from": a, "to": b, "why": rel.get("why", "")}
    for (a, b), e in edges.items():
        if not e["why"].strip() or a not in nodes or b not in nodes:
            errors.append(f"invalid proof edge {a} to {b}")
    connected = {v for edge in edges for v in edge}
    errors.extend(f"{i}: missing graph links" for i in records.keys() - connected)
    return dict(nodes=[nodes[i] for i in dict.fromkeys([*records, *nodes])], edges=list(edges.values()), proofEdges=[edges[k] for k in proof_keys],
                spine=list(spine.values()))


def original_range(lines, passage):
    # Pandoc can locate the last displayed symbol but omit the closing TeX
    # commands. A quoted matrix or cases expression needs the complete source.
    a, b = passage["lines"]
    if not 1 <= a <= b <= len(lines):
        raise ValueError(f"invalid source range for {passage['id']}: {a} to {b}")
    while b < len(lines) and re.fullmatch(r"(?:\\end\{[^{}]+\}|\$\$|\\\])", lines[b].strip()):
        b += 1
    return [a, b]


def owner_match_key(passage):
    kind = passage["kind"]
    if kind == "statement" and passage.get("what") and passage.get("n"):
        return kind, passage["what"], passage["n"]
    if kind == "proof" and passage.get("proves"):
        return kind, passage["proves"]
    return None


def join(items, places, block, errors):
    funnel, original = paper("funnel"), paper("original")
    source = (ROOT / "paper/original/main.tex").read_text().splitlines()
    changes = load(CONTENT / "changes.json")
    notes = passage_notes()
    expected = {k for k, p in funnel.items() if p["kind"] != "ref"}
    errors.extend(f"{i}: note without passage" for i in notes.keys() - expected)
    errors.extend(f"{i}: no explanatory note" for i in expected - notes.keys())
    decl = declarations()
    records, reverse, readings = {}, {}, {}
    if changes.keys() != expected:
        errors.append(f"passage and change ids disagree: {changes.keys() ^ expected}")
    full = {k for path in (DATA / "full").glob("*.json") for k in load(path)}
    for name, item in items.items():
        if name not in decl or decl[name][0] != item["file"]:
            errors.append(f"unresolved declaration in the catalogue: {name}")
    for i, p in funnel.items():
        if i not in expected or i not in notes:
            continue
        n = notes[i]
        change = changes.get(i, {})
        origins = change.get("from", [])
        for target in change.get("full", []):
            if target not in full:
                errors.append(f"{i}: missing passage of the detailed version {target}")
        for o in origins:
            if o not in original:
                errors.append(f"{i}: missing original {o}")
            reverse.setdefault(o, i)
        if not n.get("points"):
            raise ValueError(f"{i}: empty note")
        if not any(point.get("lean") for point in n["points"]):
            errors.append(f"{i}: no Lean declaration")
        # Notation can first appear in an explanation, even beside plain prose.
        # A reader in either edition needs the definitions in that same note.
        symbols = n.get("symbols", [])
        if not symbols and any("$" in point["text"] for point in n["points"]):
            errors.append(f"{i}: no definitions for notation in the explanation")
        definitions = set()
        for sym in symbols:
            symbol, target = sym["symbol"], sym["id"]
            if target not in expected or not sym["meaning"].strip() or not symbol.strip():
                errors.append(f"{i}: invalid definition {sym}")
                continue
            if "$" in symbol:
                errors.append(f"{i}: definition symbol must omit dollar signs: {symbol!r}")
                continue
            key = (symbol, target)
            if key in definitions:
                errors.append(f"{i}: duplicate definition of {symbol!r} at {target}")
                continue
            definitions.add(key)
            sym["symbolHtml"] = "$" + symbol + "$"
        # A declaration may serve different arguments. Share its source code,
        # but keep this passage's explanation with the point that uses it.
        readings_here = {}
        for point in n["points"]:
            quote = point.get("words", "")
            tie = point.get("lean", {})
            if not quote or not point["text"].strip() or not point["lead"].strip():
                errors.append(f"{i}: missing phrase or explanation")
            point["quote"] = quote
            originals = point.get("originalWords", {})
            point["originalQuotes"] = originals
            for o, words in originals.items():
                if o not in origins or not words.strip():
                    errors.append(f"{i}: quote does not belong to {o}")
                    continue
                readings.setdefault(o, []).append(i)
            name = tie.get("name")
            if "lean" not in point:
                continue
            if not name or not all(tie.get(k, "").strip() for k in ("says", "differs")):
                errors.append(f"{i}: missing Lean comparison for {quote!r}")
                continue
            if name not in decl:
                errors.append(f"{i}: unknown declaration {name}")
                continue
            file, line, kind = decl[name]
            if name not in items:
                first, code = block(file, line)
                status = status_of(name, file, kind, code)
                items[name] = {"name": name, "file": file, "line": first,
                               "code": code, "from": "here", "status": status}
                if status == "proved" and assumes_main_theorem(code):
                    items[name]["assumes"] = True
            readings_here.setdefault(name, {"title": point["lead"], "says": tie["says"],
                                            "differs": tie["differs"]})
        names = list(readings_here)
        for label in (p.get("label"), p.get("proves"), "#" + i):
            names.extend(places.get(label, []))
        links = []
        for name in dict.fromkeys(names):
            item = items[name]
            links.append({**item, **readings_here.get(name, {}),
                          "to": f"data/lean/{pathlib.Path(item['file']).name}.html#L{decl[name][1]}"})
        # An authors' paragraph such as “Thus we have shown that” can supply a
        # second quote. A graph card for Proposition 5.10 should open the proposition.
        def same_number(o):
            candidate = original.get(o, {})
            return bool(p.get("what") and p.get("n") and
                        (candidate.get("what"), candidate.get("n")) == (p["what"], p["n"]))
        origins = sorted(origins, key=same_number, reverse=True)
        records[i] = dict(note=n, originals=origins, lean=links,
                          sourceLines={o: original_range(source, original[o]) for o in origins if o in original})
    for o, p in original.items():
        owners = readings.get(o, [])
        if owners:
            # The note of the same statement or proof, else of a passage in the same section.
            key, section = owner_match_key(p), o[1:].rsplit("-", 1)[0]
            reverse[o] = next((i for i in owners if key and owner_match_key(funnel[i]) == key),
                              next((i for i in owners if i.rsplit("-", 1)[0] == section), owners[0]))
        elif p["kind"] != "ref":
            errors.append(f"{o}: no phrase in the authors' paper")
    return dict(records=records, original=reverse, graph=graph_for(records, funnel, errors))


def projections(joined):
    yield CONTENT / "joined.json", json.dumps(joined, ensure_ascii=False, separators=(",", ":")) + "\n"
    # Link to this checkout of the code, including work that has never been published.
    for file in sorted({x["file"] for r in joined["records"].values() for x in r["lean"]}):
        path = ROOT / "lean" / file
        lines = (f'<span id="L{j}">{j:4}  {html.escape(s)}</span>' for j, s in enumerate(path.read_text().splitlines(), 1))
        yield DATA / "lean" / (path.name + ".html"), (
              f'<!doctype html><meta charset="utf-8"><title>{path.name}</title>'
              '<style>:root{color-scheme:light dark} :target{background:Mark;color:MarkText}</style>'
              '<pre>' + "\n".join(lines) + '</pre>\n')


def edition_locations():
    """Use the edition's own TeX for added statements, examples and proof steps."""
    locations = {}
    for f in sorted((ROOT / "edition/short/parts").glob("*.tex")):
        lines = f.read_text().splitlines()
        starts = [(j, m[1]) for j, line in enumerate(lines, 1)
                  if (m := re.match(r"^\\psg\{([^}]+)\}", line))]
        digest = hashlib.sha256(f.read_bytes()).hexdigest()
        for k, (j, key) in enumerate(starts):
            end = starts[k + 1][0] - 1 if k + 1 < len(starts) else len(lines)
            while end > j and not lines[end-1].strip():
                end -= 1
            i = key.replace("0-", "abstract-", 1) if key.startswith("0-") else key
            locations[i] = dict(type="latex", uri="../" + f.relative_to(ROOT).as_posix(),
                                sha256=digest, location={"lines": [j, end]})
    return locations


def literature(joined, subject):
    """The relation is to the quoted phrase. A related lemma need not prove the paper's claim."""
    locations, index = edition_locations(), declarations()
    for i, row in joined["records"].items():
        items = {x["name"]: x for x in row["lean"]}
        for j, p in enumerate(row["note"]["points"], 1):
            tie = p.get("lean")
            if not tie:
                continue
            name = tie["name"]
            item = items[name]
            file, line, _ = index[name]
            sources = [{**locations[i], "title": f"Funnel edition, {i}", "transcription": p["words"]}]
            for o, excerpt in p.get("originalWords", {}).items():
                source = subject({"lines": row["sourceLines"][o]}, f"Authors’ paper, {o}")[0]
                sources.append({**source, "transcription": excerpt})
            yield {"id": f"passage-{i.replace('.', '-')}-{j}", "subject": sources,
                   "object": [{"type": "lean", "uri": "../lean", "location": {
                       "declaration": name, "module": file[:-5].replace("/", "."), "lines": [line]}}],
                   "relation": "relatedMatch",
                   "kind": "definition" if item["status"] == "definition" else "theorem",
                   "status": "partial" if item["status"] == "stated" else "formalized",
                   "note": tie["says"] + " " + tie["differs"]}
