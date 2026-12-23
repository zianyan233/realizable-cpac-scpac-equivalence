# Proper realizable computable PAC learning

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554449.svg)](https://doi.org/10.5281/zenodo.25554449)

Yuanhongde Wang · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · cs.LG / cs.LO · 15 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source problem](TARGET.md) · [Adversarial review](REVIEW.md) · [Lean transcript](lean/build.log) · [Exact checks](verify.log)

**Proper CPAC and proper strong CPAC coincide in the realizable setting.** This answers the open problem in [Kattermann and Krapp, COLT 2026, Remark 21](https://raw.githubusercontent.com/mlresearch/v336/main/assets/kattermann26a/kattermann26a.pdf#page=9). Their definition permits divergence on inconsistent samples. The proof covers arbitrary nonempty binary classes on effectively coded countable domains, including classes without unique finite identification.

For a realizable sample of length $k$, give each position mass $1/k$. Learning to error at most $1/(k+1)$ forces an exact fit. Search the original learner's outputs until one fits. Properness ensures the search can succeed only on a realizable sample. Finite VC dimension then gives a computable sample bound for this new learner.

| Requirement | Result | Paper |
| --- | --- | --- |
| A replacement learner may be partial | A uniform program transformation gives a consistent learner with domain exactly the realizable samples. | Theorem 1 |
| A numerical bound must be extracted from the learner index alone | The halting set is necessary and sufficient, even for a single threshold at accuracy and failure probability $1/10$. | Theorem 4 |
| The learner must stay fixed | A learner for just two constants can force every sample bound to compute the halting set. | Theorem 5 |
| All learners must halt everywhere | A decidable family of two-point supports separates the notions at VC dimension one and Littlestone dimension two. | Proposition 6, Theorem 7 and Proposition 8 |

The proof of the first row can also be read off from Lemmas 13 and 19 and Corollary 15 of the [source paper](https://proceedings.mlr.press/v336/kattermann26a.html). The [revised appendix](https://arxiv.org/pdf/2511.02644v2#page=21) resolves two different questions. This is an independent, AI-assisted preprint prepared with OpenAI Codex. It has not undergone peer review.

## Replay the exact checks

From the repository root with Python 3.10 or later, run

```bash
set -o pipefail
python3 verification/verify.py | diff -u verify.log -
```

An empty diff indicates a match. The [verifier](verification/verify.py) uses only the standard library. It counts resampling words with multiplicity, tests opposite unseen labels, enumerates finite marker families, compares the total learner to a complete reference catalogue, and checks integer and rational bounds. [Scope and sample spaces](verification/README.md) detail what is exhaustive.

## Check the Lean proofs

The [Lake project](lean/) pins Lean 4.35.0 and Mathlib v4.35.0. With Elan, Git, Python 3 and util-linux installed, run

```bash
cd lean
flock -x /tmp/math-sprint-lean-build.lock lake exe cache get \
  Mathlib.Computability.Halting Mathlib.Data.Fintype.Pi \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset
bash check.sh
```

The [build script](lean/check.sh) takes the same lock for compilation and audits all 16 reports from [the root module](lean/Realizable.lean). The [recorded build](lean/build.log) was made after clearing the project's own build directory. It has zero errors, warnings or proof placeholders. The axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

| File | Main statements |
| --- | --- |
| [Search](lean/Realizable/Search.lean) | A computable map on program indices, bounded simulation, exact domain, properness and preservation of output codes |
| [Empirical](lean/Realizable/Empirical.lean) | Ordered resampling with multiplicities and the integer loss gap |
| [Lower](lean/Realizable/Lower.lean) | VC finiteness by flipping unseen labels and the main theorem `Realizable.finite_reduction` |
| [Total](lean/Realizable/Total.lean) | Decidability of realizability from a total proper learner with a computable rate |
| [Stars](lean/Realizable/Stars.lean) | VC dimension one, an undecidable trace and the total-learner lower bound |

**Formal scope.** The main Lean theorem takes two finite consequences of ordinary PAC learning and proves the exact-domain ERM criterion, a stronger form of the condition in the source's Corollary 15(3). The paper supplies the probability interpretation, the generalization bound, the degree results, and the remaining arguments for the examples. The package contains no end-to-end formalization of general probability theory for PAC learning.

## Rebuild the manuscript

```bash
cd paper
export SOURCE_DATE_EPOCH=1797292800
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

[Preferred citation](CITATION.cff) · [MIT license for software and documentation](LICENSE) · [CC BY 4.0 for the paper](paper/LICENSE)
