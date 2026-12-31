#!/bin/bash
# fetch.sh: get the authors' source and PDF from arXiv (2406.04258v1, CC BY 4.0) into paper/, where the other tools read them.
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p paper/original
curl -fsSL ${SOURCE:-https://arxiv.org/e-print/2406.04258v1} | tar -xz -C paper/original
curl -fsSL -o paper/original.pdf ${PDF:-https://arxiv.org/pdf/2406.04258v1}
shasum -a 256 -c <<'SUMS'
dee3a4f64a8561fb1dc2bda3e22716c19faf86b2c21becfe35ab57eb43c29dd3  paper/original/main.tex
1766792724fdb0e27b275a10207ea3b4222a7da2d37591422d78b9d67742c70d  paper/original/main.bbl
47e4b4c971ad2366d9c502bd5fba97b0d6e068ca1c26732d8fd9c3d8d31df444  paper/original/main.toc
SUMS
