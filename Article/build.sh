#!/bin/sh
# Use the pre-release epoch to make the PDF stable within the same TeX installation.
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798197614
export FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=nonstopmode main.tex
bibtex main
for run in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode main.tex
done
if grep -E 'Warning:|Overfull|Underfull|Missing character|^!' main.log
then
  echo 'Review final LaTeX diagnostics.' >&2
  exit 1
fi
