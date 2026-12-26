# Build the manuscript PDF

Run from the release directory:

```sh
sh docs/build_pdf.sh
```

The script converts `solution.md` to LaTeX with Pandoc, starts the verification appendix and references on new pages, uses compact 9-point type for the bibliography only, and runs XeLaTeX twice. It fails on overfull boxes or missing glyphs. The rendered PDF was inspected page by page. The reference environment used Pandoc 3.1.11.1, XeTeX 0.999996 (TeX Live 2025/dev, Debian), LaTeX2e 2024-11-01 patch level 2, DejaVu Serif and DejaVu Sans Mono, and Latin Modern Math. A standard complete TeX Live installation should have its format databases and fonts configured. A restricted system may require explicitly setting its writable TeX/font caches. The build is intended to reproduce the manuscript content and layout; exact PDF bytes across installations and timestamps are not claimed.

The Markdown proof and formal source archive are authoritative. The PDF is the reading copy; the Lean dependency and replay pins are separate from the typesetting dependencies.
