#!/bin/sh
# Rebuild from this release's Markdown. Requires Pandoc, XeLaTeX,
# DejaVu Serif/Mono and Latin Modern Math (see docs/PDF-BUILD.md).
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export TEXMFVAR="${TEXMFVAR:-$tmp/texmf-var}" TEXMFCONFIG="${TEXMFCONFIG:-$tmp/texmf-config}"
mkdir -p "$TEXMFVAR" "$TEXMFCONFIG"
# Keep the bibliography in a compact, readable 9pt block without changing the proof's typography.
awk '/^## Appendix: verification and scope$/{print ""; print "\\clearpage"; print ""} /^## References$/{print ""; print "\\clearpage"; print ""; print "\\begingroup\\small\\setlength{\\parskip}{3pt}"; print ""; refs=1} {print} END {if(refs){print ""; print "\\endgroup"}}' "$here/solution.md" > "$tmp/input.md"
cat > "$tmp/header.tex" <<'EOF'
\usepackage{microtype}
\setlength{\emergencystretch}{3em}
\lefthyphenmin=2
\righthyphenmin=3
\widowpenalty=10000
\clubpenalty=10000
EOF
pandoc "$tmp/input.md" --from markdown+raw_tex --to latex --standalone \
  -V fontsize=10pt -V papersize=letter -V geometry:margin=0.9in \
  -V mainfont="DejaVu Serif" -V monofont="DejaVu Sans Mono" \
  -V mathfont="Latin Modern Math" -M author="Benjamin Haslam" \
  -H "$tmp/header.tex" --pdf-engine=xelatex -o "$tmp/solution.tex"
# Markdown already has the visible author in the research note. Pandoc's
# metadata is retained for the PDF, while a duplicate title is not inserted.
(cd "$tmp" && xelatex -interaction=nonstopmode -halt-on-error solution.tex > compile-1.txt &&
 xelatex -interaction=nonstopmode -halt-on-error solution.tex > compile-2.txt)
if grep -E 'Overfull|Missing character' "$tmp/solution.log"; then
    echo "PDF contains layout or glyph warnings; inspect before release" >&2
    exit 1
fi
cp "$tmp/solution.pdf" "$here/solution.pdf"
