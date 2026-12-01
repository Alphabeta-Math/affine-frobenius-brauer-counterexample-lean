# English PDF build evidence

The manuscript builds to **5 pages** with pdfLaTeX through latexmk. It has no
undefined references, TeX warnings, or overfull/underfull boxes in the final log.
The author rendered and inspected all five pages; the final diagram-heading
spacing was inspected again after the last build. Extracted PDF text, link
URIs, page bounds and SHA256 hashes are retained in `receipt.json` and
`pdf-text.txt`. This is PDF-production evidence, not Lean proof evidence.

## Standard TeX Live requirements

Install a normal TeX Live distribution containing LaTeX, AMS mathematics,
Latin Modern, geometry, microtype, PGF/TikZ with `arrows.meta`, and hyperref.
On Ubuntu/Debian these are supplied by `texlive-latex-base`,
`texlive-latex-recommended`, `texlive-pictures`, `lmodern`, and `latexmk`.
There is no bibliography processor or external image dependency; the genuine
string diagrams are native TikZ in the source.

From the repository root:

```sh
mkdir -p english/build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=english/build english/affine-frobenius-brauer-counterexample.tex
cp english/build/affine-frobenius-brauer-counterexample.pdf english/affine-frobenius-brauer-counterexample.pdf
```

The equivalent direct route is two successful `pdflatex` passes with
`-interaction=nonstopmode -halt-on-error -output-directory=english/build`.

## Actual environment and command

The available minimal TeX installation lacked TikZ and microtype. The author
downloaded the standard `texlive-pictures` and `texlive-latex-recommended`
packages, version `2025.20260124-1`, into ignored `english/build/` and extracted
them locally with `dpkg-deb -x`. No system package installation or other
repository change was made. The actual build command was:

```sh
TEXINPUTS="$PWD/english/build/texpackages/usr/share/texlive/texmf-dist/tex//:" latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=english/build english/affine-frobenius-brauer-counterexample.tex
```

These temporary local TeX-package files are not dependencies to vendor or
commit. With the standard packages installed, the ordinary command above
works without the TEXINPUTS override.

`latexmk-output.log` is the complete successful final invocation;
`pdflatex.log` is its final LaTeX pass. Engine: pdfTeX
3.141592653-2.6-1.40.28, TeX Live 2025/Debian; latexmk 4.87.
