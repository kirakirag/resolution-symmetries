# Two hierarchies for resolution with symmetries

[Read the preprint](two-hierarchies.pdf) or build it from [main.tex](main.tex).

The manuscript uses standard TeX Live packages including NewTX, Inconsolata, AMS-LaTeX, mathtools, booktabs, fancyhdr, microtype and hyperref. The bibliography and tables are in the source file. No BibTeX run or external graphics are needed.

Run from this directory with pdfLaTeX. A third pass stabilizes references if the pagination changes.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The output is `main.pdf`. The copy in this directory is named `two-hierarchies.pdf`.

[Lean statements](../lean/README.md) · [CC BY 4.0](LICENSE.md)
