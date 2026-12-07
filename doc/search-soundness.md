# Search soundness premises

Checked semantic contracts for sound pruning of finite joins in lambda-join
search over `Hstar.Observation.Behavior`.

- **Local additivity (`Hstar/SearchAdditivity.lean`):** Mutually recursive
  syntactic additivity tests (`isAdditive`) with semantic soundness:
  certified contexts preserve binary joins.
- **Scoped occurrences (`Hstar/SearchOccurrences.lean`,
  `Hstar/TypedSearchOccurrences.lean`):** Path-based finite pruning under
  binders with payloads, extended through checked binding contracts
  (`Hstar/SearchBindings.lean`) and continuation-domain observers
  (`Hstar/SearchObservers.lean`).
- **Sudoku peer pattern (`Hstar/Archive/SearchSudokuPattern.lean`):**
  Checked ten-argument peer check and nested choice/check path certificates
  with compiled finite pruning.
- **Universal additivity (`Hstar/UniversalAdditivity.lean`,
  `Hstar/Archive/PairUniversalAdditivity.lean`):** Exact convergence-test
  characterization (`not_universallyAdditive_iff`), an incomparable
  universally additive pair, an identity-payload counterexample, and the
  Church-pair criterion (`pair_universallyAdditive_iff`: a pair is
  universally additive iff the join collapses to the pair of joined fields).

Remaining tasks (`S2.2`, `S4`) are tracked in
[todo.md](todo.md#search-soundness-premises).
