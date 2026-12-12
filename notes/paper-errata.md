# Errata of *Dynamic e-closure for online hypotheses with any-time-valid evidence: closure principles and projective mergers*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Theorem 3.12: the loss must vanish when there is no true null

- **Where:** arXiv:2608.09927v1, §3.6, Theorem 3.12, with the conditions (3.11)–(3.12); restated as
  Theorem B.1 in Appendix B.2.
- **Error:** the theorem asks for a loss `f_S(R) ∈ [0, 1]` that is monotone in `S` (3.11) and local,
  `f_S(R) = f_{S ∩ R}(R)` (3.12). These conditions allow `f_∅(R) > 0`, for instance the constant
  loss `f ≡ 1`, and then the forward principle fails. Take one hypothesis with null `H_1 = {Q}`, an
  event `A` with `Q(A) = 1/2`, a probability measure `P ≠ Q` with `P(A) = 1`, the constant
  intersection process `E^{\{1\}}_t = 2 · 𝟙_A` (an e-process for `H_1`, as `E_Q[2 · 𝟙_A] = 1`),
  `α = 1/2` and `f ≡ 1`. Under `P` there is no true null, `α E^{\{1\}}_t = 1` almost surely, so the
  closure contains every set, and the loss at every time is `f_∅(R) = 1 > α`.
- **Correction:** add `f_∅(R) = 0` for every `R`, which the FDP and the examples of the paper (the
  family-wise error loss, weighted FDP losses) satisfy. The proofs then go through. They do not use
  the bound `f ≤ 1`, and they use locality (3.12) only for the setwise persistence of the closure.
- **Lean:** `DeHeide2026Dynamic.theorem_3_12` proves the forward and characterization parts with
  `f ∅ R = 0` and monotonicity, and assumes locality only for the setwise persistence of the closure.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-12.
