#!/bin/bash
# pdf.sh          the whole edition        -> web/public/funnel.pdf
# pdf.sh 3 OUT    only section 3, for a look -> OUT/3.pdf (references to other sections are printed as ??)
# The references and the list of changes at the end come from edition/edition.bib.json and edition/changes by way of tools/text.py tex.
set -euo pipefail
cd "$(dirname "$0")/.."; R=$PWD; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
ln -s "$R/edition/sections" "$R/edition/figures" "$R/edition/edition.sty" "$B/"
if [ $# -gt 0 ]; then
  N=$1; OUT=${2:-.}; NAME=$N
  sed -E -e "/input\{sections\/[^$N]\.tex\}|tableofcontents/d" -e "s/^\\\\input\{sections/\\\\setcounter{section}{$((N - 1))}&/" edition/edition.tex > "$B/$NAME.tex"
  python3 tools/text.py tex "$B" "$N"
else
  OUT=web/public; NAME=funnel; cp edition/edition.tex "$B/$NAME.tex"; python3 tools/text.py tex "$B"
fi
# First from the packages that Tectonic has already, which needs no network.
set_tex() { tectonic "$@" --chatter minimal --keep-logs "$NAME.tex" > out 2>&1; }
(cd "$B" && { set_tex --only-cached || set_tex; }) || { grep -v "^warning" "$B/out" | head -40; exit 1; }
grep -E "^LaTeX Warning: (Reference|Citation|Label)|^! |Missing character|Float too large|^Overfull .hbox \(([3-9]|[1-9][0-9]+)\." "$B/$NAME.log" | sort | uniq -c | sort -rn | head -40 || true
mv "$B/$NAME.pdf" "$OUT/$NAME.pdf"; pdfinfo "$OUT/$NAME.pdf" | awk -v f="$OUT/$NAME.pdf" '/^Pages/ {print f ": " $2 " pages"}'
