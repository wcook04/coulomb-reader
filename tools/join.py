#!/usr/bin/env python3
"""Join edition/sections/parts/N*.tex into edition/sections/N.tex, and edition/changes/parts/N*.json into edition/changes/N.json."""
import json, pathlib, re
E = pathlib.Path(__file__).resolve().parent.parent / "edition"
(E / "changes").mkdir(exist_ok=True)
groups = {}
for p in sorted((E / "sections/parts").glob("*.tex")):
    groups.setdefault(re.match(r"\d+|A", p.name).group(), []).append(p)
for n, parts in groups.items():
    (E / f"sections/{n}.tex").write_text("\n".join(p.read_text().rstrip() + "\n" for p in parts))
    changes = {}
    for p in parts:
        q = E / "changes/parts" / (p.stem + ".json")
        for k, v in (json.loads(q.read_text()) if q.exists() else {}).items():
            if k in changes: raise SystemExit(f"{q.name}: {k} stands in two parts")
            changes[k] = v
    (E / f"changes/{n}.json").write_text(json.dumps(changes, ensure_ascii=False, indent=1) + "\n")
print("joined", {n: [p.stem for p in v] for n, v in groups.items()})
