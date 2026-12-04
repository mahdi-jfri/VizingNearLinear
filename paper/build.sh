#!/bin/sh
# Build the corrected copy of the paper: runs pdflatex and bibtex in build/, reports errors,
# undefined references and multiply defined labels, and copies the PDF to
# vizing-near-linear-corrected.pdf.
cd "$(dirname "$0")" || exit 1
mkdir -p build
run() { pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build general-graphs.tex > build/stdout.txt 2>&1; }
run || { echo "pdflatex failed, see build/general-graphs.log"; exit 1; }
(cp bibliography.bib build/ && cd build && bibtex general-graphs > bibtex.txt 2>&1)
run && run || { echo "pdflatex failed, see build/general-graphs.log"; exit 1; }
ok=1
if grep -n '^!' build/general-graphs.log; then ok=0; fi
if grep -n -E 'Reference .* undefined|There were undefined references' build/general-graphs.log; then ok=0; fi
if grep -n -E 'multiply defined' build/general-graphs.log; then ok=0; fi
if grep -n 'FIXKIND MISSING' build/general-graphs.log; then ok=0; fi
[ -f build/general-graphs.pdf ] || ok=0
if [ $ok -eq 0 ]; then echo "errors, see build/general-graphs.log"; exit 1; fi
cp build/general-graphs.pdf vizing-near-linear-corrected.pdf
echo "vizing-near-linear-corrected.pdf: $(pdfinfo vizing-near-linear-corrected.pdf 2>/dev/null | sed -n 's/^Pages: *//p') pages"
