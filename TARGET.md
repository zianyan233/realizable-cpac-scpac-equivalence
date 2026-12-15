# Locked problem · Lane 61 · 15 December 2026

David Kattermann and Lothar Sebastian Krapp,
[*Recursively Enumerably Representable Classes and Computable Versions of the Fundamental Theorem of Statistical Learning*](https://proceedings.mlr.press/v336/kattermann26a.html),
in Steve Hanneke and Tor Lattimore (eds.), Proceedings of Thirty Ninth Conference on Learning Theory (COLT 2026), PMLR **336**, 3950–3969.
Section 3, **Remark 21**, immediately following Proposition 20,
[PDF p. 9](https://raw.githubusercontent.com/mlresearch/v336/main/assets/kattermann26a/kattermann26a.pdf#page=9) (volume p. 3958).
Proceedings PDF SHA-256 `8a4c7381e88879f7428c01d2729297550feac5df64e2778fbd229968aea70fcd`.

The open problem is stated in prose. The final sentence verbatim, with the line break joined, reads

> We do not know whether or not this holds for general classes in the realizable case.

The remark names the issue as “equivalence of proper CPAC and SCPAC”. Does requiring a computable sample bound shrink the set of properly realizably computably PAC learnable classes when the unique identification property of Proposition 20 is dropped? The preceding sentence discusses failure of equivalence in the agnostic case. We will state both the equivalence and the answer to the separation question explicitly.

Use Definitions 1, 2 and 6. Realizable learners may be partial, must halt on every realized sample, and must output a code for a total member of the class whenever they halt. Strong learnability requires some computable sample bound. The learner may change.

## Selection check

I checked the 122-entry sprint exclusion list and the available lane targets. The [revised manuscript](https://arxiv.org/pdf/2511.02644v2) retains the open statement in Remark 21. Its Appendix C settles both numbered questions from the proceedings, which are excluded here. Searches for the authors, proper realizable CPAC versus SCPAC, computable ERM, and computable sample bounds located the agnostic results of [Sterkenburg](https://proceedings.mlr.press/v178/sterkenburg22a.html) and [Delle Rose et al.](https://proceedings.mlr.press/v195/delle-rose23a.html) and the RER result of [Agarwal et al.](https://proceedings.mlr.press/v117/agarwal20b.html). I found no explicit resolution of Remark 21 for general classes in this model. This is a search report, not a priority guarantee.
