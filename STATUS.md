STATUS: SOLVED

[COLT 2026, Kattermann and Krapp, §3, Remark 21](TARGET.md) asks whether proper realizable CPAC and proper realizable SCPAC coincide for arbitrary binary classes. **They do.** A replacement learner can be computed from the original learner and halts exactly on the realized samples. The equivalence uses the partial-learner convention of the proceedings.

[Theorem 1 and proof](paper/main.pdf) · [LaTeX](paper/main.tex) · [Adversarial review](REVIEW.md) · [Exact checks](verify.log) · [Lean build](lean/build.log)

The [formal reduction](lean/Realizable/Lower.lean) derives the exact-domain ERM criterion from two finite PAC tests. Lean also proves computability of the program transformation and the total-learner obstruction. The paper proves the distribution-wide bounds and additional results. Lean 4.35.0 with Mathlib v4.35.0 built with zero errors, warnings or proof placeholders. All 16 axiom reports use only standard axioms.

This status records the mathematical conclusion of an independent, AI-assisted preprint. Peer review and priority have not been established. No publication or remote submission was made.
