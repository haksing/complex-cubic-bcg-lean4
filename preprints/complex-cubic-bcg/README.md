# Complex Cubic Elliptic Gamma Values (Working Manuscript)

- **Title:** *Reciprocity, global unitness, and abelian generation for complex cubic elliptic gamma values*
- **Author:** Sang Hak Jung (`tkdgkr02@gmail.com`)
- **PDF:** [`main.pdf`](main.pdf) (`131` pages, `amsart`, built with `0` errors, `0` warnings, `0` undefined references, `0` overfull boxes)
- **Status:** AI-assisted working manuscript shared as raw research data alongside `48/48` kernel-verified Lean 4 specifications (`../../lean/Hilbert12/`), `512` exact Python checks (`../../computations/verify_paper_calculations.py`), and `12/12` native `PARI/GP` certifications (`../../computations/pari_gp/`). Unformalized analytic and global steps have not undergone independent human peer review.

## Building from LaTeX source

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Citation

If referencing this working manuscript or verification archive, please cite it explicitly as an unrefereed AI-assisted working manuscript / research dataset:

```bibtex
@misc{jung2026complex_cubic_bcg,
  author       = {Jung, Sang Hak},
  title        = {Reciprocity, global unitness, and abelian generation for complex cubic elliptic gamma values},
  year         = {2026},
  howpublished = {Working manuscript and Lean 4 verification archive (AI-assisted research data)}
}
```
