#!/bin/bash
# fig.sh NAME: compile edition/figures/NAME.tex (standalone TikZ) to NAME.pdf and NAME.svg, and print the path of a PNG preview.
# In the SVG every colour of figstyle.sty becomes a class (r-ink, r-disk, ...), so the website can light one role and follow its theme.
set -e
cd "$(dirname "$0")/../edition/figures"; S=${TMPDIR:-/tmp}/fig-$1; mkdir -p "$S"
draw() { perl -e 'alarm 240; exec @ARGV' tectonic "$@" --chatter minimal --outdir "$S"; }
{ draw "$1.tex" --only-cached 2>/dev/null || draw "$1.tex"; } && mv "$S/$1.pdf" "$1.pdf" && pdftocairo -svg "$1.pdf" "$S/$1.svg" && python3 -I ../../tools/svg_roles.py "$S/$1.svg" figstyle.sty "$1.svg" && pdftocairo -png -r 130 -singlefile "$1.pdf" "$S/$1" && echo "$S/$1.png"
