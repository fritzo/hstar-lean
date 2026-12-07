# Robust strict contexts

A strict one-hole context `C` (`C[⊥] = ⊥`) is *robust* when every
convergent input stays convergent: `∀ w ≠ ⊥, C[w] ≠ ⊥`.

## Checked results

- **Finite-context characterization (`Hstar/RobustStrictContexts.lean`):**
  For a finite, TOP-free, hole-linear Böhm tree `C : Bohm 1` with
  `C.fill ⊥ = ⊥`, `Bohm.robustArgs_iff_of_strict` proves
  `C.robustArgs = true ↔ C.Robust`. The total Boolean procedure
  `Bohm.robustArgs` checks that `C` has a surviving callback spine passing
  enough arguments to expose any convergent `w`.
- **Linear contexts are additive:** A hole-linear context preserves binary
  joins in its hole, so testing convergence on a join decomposes across
  branches.
- **Multi-hole and generic-test extensions:** Checked in the same module
  family (`Hstar/RobustStrictContexts.lean` and related `Bohm/` modules;
  see [module-index.md](module-index.md)).
