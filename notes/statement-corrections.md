# Statement corrections

Errors found in this project's own headline statements after phase 1, where the paper is right.
The statements stay frozen until the user decides, with `/lml:formalize-paper decide`.

## Theorem 3.12: setwise persistence needs a local loss

- **Statement:** `DeHeide2026Dynamic.theorem_3_12`, as frozen at the end of phase 1.
- **Problem:** the statement assumes `f ∅ R = 0` and `f` nondecreasing in the true nulls, and drops
  the locality condition `f S R = f (S ∩ R) R` of the paper, (3.15). Its second part also claims that
  the dynamic e-closure is setwise persistent, `Monotone (dynamicEClosure f α E I)`, which is false
  without locality. The other claims (control at stopping times, control of the supremum loss, the
  two characterizations) hold as stated. The paper's result is not affected: it assumes (3.15).
- **Evidence:** take the loss `f S R = 1` for `S` nonempty and `f ∅ R = 0`, no hypothesis arrived at
  time `0` and one hypothesis `i` arrived from time `1`, and the collection `E = 0`, which is
  coherent, time-monotone and made of e-processes. At time `0` there is no constraint, so the
  closure contains the empty rejection set; at time `1` it does not, as `f {i} ∅ = 1 > α * 0`. Lean
  check: `DeHeide2026Dynamic.exists_not_monotone_dynamicEClosure`, in
  `DeHeide2026Dynamic/DH2026/Theorem3_12Correction.lean`, proved without `sorry`; applied to the
  second part of `theorem_3_12` it gives `False`.
- **Proposed correction:** add the hypothesis `hfl : ∀ S R, f S R = f (S ∩ R) R`, as in the paper. The
  statement with it is proved, as `DeHeide2026Dynamic.dynamic_closure_of_local` in the same file.
  The alternative is to drop the persistence claim, which keeps the other parts for nonlocal losses.
- **Found:** round of 2026-12-12 (the commit that adds this entry).
- **Decision:** pending.
