module

public import Hstar.EGraph.Distill
public import Hstar.LambdaKappa.SharedMachine

/-!
# Cost-preserving shortcuts, cycle conservativity, and cost-destruction obstructions

Formalizes the operational separation between **cost-blind extensional
canonicalization** (see `Hstar.EGraph.Distill`) and **cost-preserving runtime
rewriting**:

1. **Exponential cost-destruction obstruction (`cost_regression_exponential`):**
   Constructs an explicit family of closed `LambdaKappa 0` pairs
   `(fastTop k, slowTop k)` that are extensionally equal in `H*` (both denote
   `TOP`), where `nodes (slowTop k) < nodes (fastTop k)`, yet `fastTop k` halts
   at `TOP` in `2` deterministic `SharedMachine` steps while `slowTop k`
   requires exactly `slowSteps k ≥ 2^k` steps (and no fewer). Thus any
   cost-blind size-reducing extensional rewrite can cause exponential runtime
   regression.
2. **Exact step savings for certified forward shortcuts
   (`DetSteps.deterministic_halt`, `DetSteps.shortcut_saves_steps`):**
   In `SharedMachine`, replacing a state `s₁` by any certified forward
   `DetSteps d` successor `s₂` strictly reduces remaining evaluation steps to
   halting by `d`, regardless of whether syntactic size increases.
3. **Unconditional cycle conservativity and termination preservation
   (`transGen_union_of_sub_transGen`, `cycle_conservative_of_forward_shortcuts`,
   `acc_union_of_forward_shortcuts`):**
   Augmenting any base transition relation `R` with certified forward shortcuts
   `C ⊆ R^+` preserves reachability (`(R ∪ C)^+ = R^+`), cannot introduce new
   cycles, and preserves strong normalization (`Acc`), without requiring `C` to
   decrease term size.
4. **Size-decreasing counterexample
   (`size_decreasing_fact_breaks_cycle_conservativity`):**
   Exhibits two closed `LambdaKappa 0` terms `a, b` with identical `H*`
   denotation where an acyclic size-increasing beta-step `R a b` combined with
   a sound strictly size-decreasing fact `C b a` (`nodes a < nodes b`) creates
   a 2-cycle in `R ∪ C`.
5. **Topological conflict-free loading for a non-interning rewrite table
   (`loadRulesSeq_of_loadSafeOrder`, `loadRulesSeq_order_matters`):**
   Extends sequential rule installation beyond interreduced size-decreasing
   rules for a pure rewrite table that does not intern parsed subterms: even
   when rules increase syntactic size, strict sequential loading succeeds with
   zero collisions and zero rule mutations whenever earlier rule LHSs do not
   occur as subterms of later rule LHS children or RHSs.
6. **Hash-consing interning loader (`loadRulesHashCons_of_hashConsSafe`,
   `hashConsSafe_append`, `loadRulesHashCons_premature_intern_fails`):**
   Models a hash-consing parser that interns every uncached constructor subterm
   `(g, y) ↦ .app g y` while parsing rule operands. Premature interning flips
   the order behavior: on the same two rules `(r₁, r₂)`, `[r₁, r₂]` now fails
   with a collision (because parsing `r₁`'s RHS interns `r₂`'s LHS before `r₂`
   loads), whereas `[r₂, r₁]` succeeds by rewriting `r₁`'s RHS on the fly.
   Collision-free, mutation-free one-pass loading into a hash-consing table
   therefore requires bidirectional subterm-disjointness (`HashConsSafe`),
   which composes cleanly across a base rule set and appended forward shortcuts
   (`hashConsSafe_append`).
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)
open Hstar.LambdaKappa
open Hstar.LambdaKappa.SharedMachine

/-! ### 1. Exponential cost-destruction obstruction under size-reducing rewriting -/

/-- Closed identity combinator `λx. x` in `LambdaKappa 0`. -/
def idLK : LambdaKappa 0 := .lam (.var 0)

/-- Closed Church numeral `2` (`λf x. f (f x)`) in `LambdaKappa 0`. -/
def twiceLK : LambdaKappa 0 :=
  .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

/-- Iterated squaring tower `2 (2 (... (2 id)))` of linear syntax size
`7 * k + 2` that forces `2^k` identity calls in call-by-name `SharedMachine`. -/
def iterTwice : Nat → LambdaKappa 0
  | 0 => idLK
  | k + 1 => .app twiceLK (iterTwice k)

/-- Slow closed term `(iterTwice k) TOP` of size `7 * k + 4`. -/
def slowTop (k : Nat) : LambdaKappa 0 := .app (iterTwice k) .top

/-- Linear padding chain `.kon^n .top` of size `n + 1`. -/
def padKon : Nat → LambdaKappa 0
  | 0 => .top
  | n + 1 => .kon (padKon n)

/-- Fast closed term `(kon TOP) (padKon (8 * k + 1))` of size `8 * k + 5`,
strictly larger than `slowTop k` yet halting in 2 `SharedMachine` steps. -/
def fastTop (k : Nat) : LambdaKappa 0 := .app (.kon .top) (padKon (8 * k + 1))

/-- Exact `SharedMachine` step count of `iterTwice k` applied to one stack
argument. -/
def iterTwiceSteps : Nat → Nat
  | 0 => 2
  | k + 1 => 2 * iterTwiceSteps k + 8

/-- Exact `SharedMachine` step count of `slowTop k` to reach halted `TOP`. -/
def slowSteps (k : Nat) : Nat := iterTwiceSteps k + 1

theorem slowSteps_formula (k : Nat) : slowSteps k + 7 = 10 * 2 ^ k := by
  unfold slowSteps
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterTwiceSteps, Nat.pow_succ]
    omega

theorem two_pow_le_slowSteps (k : Nat) : 2 ^ k ≤ slowSteps k := by
  have h := slowSteps_formula k
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

theorem nodes_iterTwice (k : Nat) : nodes (iterTwice k) = 8 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 1 + 7 + nodes (iterTwice k) = 8 * (k + 1) + 2
    rw [ih]; omega

theorem nodes_slowTop (k : Nat) : nodes (slowTop k) = 8 * k + 4 := by
  change 1 + nodes (iterTwice k) + 1 = 8 * k + 4
  rw [nodes_iterTwice]; omega

theorem nodes_padKon (n : Nat) : nodes (padKon n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + nodes (padKon n) = n + 1 + 1
    rw [ih]; omega

theorem nodes_fastTop (k : Nat) : nodes (fastTop k) = 8 * k + 5 := by
  change 1 + (1 + 1) + nodes (padKon (8 * k + 1)) = 8 * k + 5
  rw [nodes_padKon]; omega

theorem nodes_slowTop_lt_fastTop (k : Nat) : nodes (slowTop k) < nodes (fastTop k) := by
  rw [nodes_slowTop, nodes_fastTop]; omega

private theorem detStep_var_of_getElem? {h : Heap} {m : Nat} {v : Fin m}
    {env : Fin m → Nat} {st : List Nat} {c : HeapClos} (hp : h[env v]? = some c) :
    DetStep ⟨h, m, .var v, env, st⟩ ⟨h, c.scope, c.term, c.env, st⟩ := by
  have hlt : env v < h.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp
    cases hp
  have hget : h[env v] = c := by
    rw [List.getElem?_eq_getElem hlt] at hp
    exact Option.some.inj hp
  have hs : DetStep ⟨h, m, .var v, env, st⟩
      ⟨h, (h[env v]).scope, (h[env v]).term, (h[env v]).env, st⟩ := .var hlt
  have hst :
      (⟨h, (h[env v]).scope, (h[env v]).term, (h[env v]).env, st⟩ : State) =
      ⟨h, c.scope, c.term, c.env, st⟩ := by
    cases hget; rfl
  rwa [hst] at hs

private theorem getElem?_append_left_of_some {α : Type*} {l ext : List α} {p : Nat} {x : α}
    (hp : l[p]? = some x) : (l ++ ext)[p]? = some x := by
  have hlt : p < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp
    cases hp
  rwa [List.getElem?_append_left hlt]

private theorem iterTwice_eval :
    ∀ (k : Nat) {h : Heap} {p : Nat} {c : HeapClos} {st : List Nat},
      h[p]? = some c →
      ∃ ext : Heap,
        DetSteps (iterTwiceSteps k)
          ⟨h, 0, iterTwice k, Fin.elim0, p :: st⟩
          ⟨h ++ ext, c.scope, c.term, c.env, st⟩ := by
  intro k
  induction k with
  | zero =>
    intro h p c st hp
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    have hs1 : DetStep ⟨h, 0, idLK, Fin.elim0, p :: st⟩
        ⟨h, 1, .var 0, Fin.cases p Fin.elim0, st⟩ := .lam
    have hs2 : DetStep ⟨h, 1, .var 0, Fin.cases p Fin.elim0, st⟩
        ⟨h, c.scope, c.term, c.env, st⟩ := detStep_var_of_getElem? (by simpa using hp)
    exact .step hs1 (.step hs2 (.refl _))
  | succ k ih =>
    intro h p c st hp
    let ck : HeapClos := ⟨0, iterTwice k, Fin.elim0⟩
    let pk : Nat := h.length
    let h1 : Heap := h ++ [ck]
    let env2 : Fin 2 → Nat := Fin.cases p (Fin.cases pk Fin.elim0)
    let qClos : HeapClos := ⟨2, .app (.var 1) (.var 0), env2⟩
    let q : Nat := h1.length
    let h2 : Heap := h1 ++ [qClos]
    have hpk_h1 : h1[pk]? = some ck := by simp [h1, pk]
    have hpk_h2 : h2[pk]? = some ck := getElem?_append_left_of_some hpk_h1
    have hq_h2 : h2[q]? = some qClos := by simp [h2, q]
    have hs1 : DetStep ⟨h, 0, iterTwice (k + 1), Fin.elim0, p :: st⟩
        ⟨h1, 0, twiceLK, Fin.elim0, pk :: p :: st⟩ := .app
    have hs2 : DetStep ⟨h1, 0, twiceLK, Fin.elim0, pk :: p :: st⟩
        ⟨h1, 1, .lam (.app (.var 1) (.app (.var 1) (.var 0))),
          Fin.cases pk Fin.elim0, p :: st⟩ := .lam
    have hs3 : DetStep
        ⟨h1, 1, .lam (.app (.var 1) (.app (.var 1) (.var 0))),
          Fin.cases pk Fin.elim0, p :: st⟩
        ⟨h1, 2, .app (.var 1) (.app (.var 1) (.var 0)), env2, st⟩ := .lam
    have hs4 : DetStep ⟨h1, 2, .app (.var 1) (.app (.var 1) (.var 0)), env2, st⟩
        ⟨h2, 2, .var 1, env2, q :: st⟩ := .app
    have hs5 : DetStep ⟨h2, 2, .var 1, env2, q :: st⟩
        ⟨h2, 0, iterTwice k, Fin.elim0, q :: st⟩ :=
      detStep_var_of_getElem? (h := h2) (m := 2) (v := 1) (env := env2) (st := q :: st) (c := ck)
        hpk_h2
    obtain ⟨ext1, hrun1⟩ := ih (h := h2) (p := q) (c := qClos) (st := st) hq_h2
    let h3 : Heap := h2 ++ ext1
    let q'Clos : HeapClos := ⟨2, .var 0, env2⟩
    let q' : Nat := h3.length
    let h4 : Heap := h3 ++ [q'Clos]
    have hpk_h3 : h3[pk]? = some ck := getElem?_append_left_of_some hpk_h2
    have hpk_h4 : h4[pk]? = some ck := getElem?_append_left_of_some hpk_h3
    have hq'_h4 : h4[q']? = some q'Clos := by simp [h4, q']
    have hs6 : DetStep ⟨h3, 2, .app (.var 1) (.var 0), env2, st⟩
        ⟨h4, 2, .var 1, env2, q' :: st⟩ := .app
    have hs7 : DetStep ⟨h4, 2, .var 1, env2, q' :: st⟩
        ⟨h4, 0, iterTwice k, Fin.elim0, q' :: st⟩ :=
      detStep_var_of_getElem? (h := h4) (m := 2) (v := 1) (env := env2) (st := q' :: st) (c := ck)
        hpk_h4
    obtain ⟨ext2, hrun2⟩ := ih (h := h4) (p := q') (c := q'Clos) (st := st) hq'_h4
    let h5 : Heap := h4 ++ ext2
    have hp_h5 : h5[p]? = some c :=
      getElem?_append_left_of_some
        (getElem?_append_left_of_some
          (getElem?_append_left_of_some
            (getElem?_append_left_of_some
              (getElem?_append_left_of_some hp))))
    have hs8 : DetStep ⟨h5, 2, .var 0, env2, st⟩ ⟨h5, c.scope, c.term, c.env, st⟩ :=
      detStep_var_of_getElem? (h := h5) (m := 2) (v := 0) (env := env2) (st := st) (c := c)
        (by simpa [env2] using hp_h5)
    have hcomb1 : DetSteps (iterTwiceSteps k + 2)
        ⟨h3, 2, .app (.var 1) (.var 0), env2, st⟩
        ⟨h5, 2, .var 0, env2, st⟩ :=
      .step hs6 (.step hs7 hrun2)
    have hcomb2 : DetSteps ((iterTwiceSteps k + 2) + 1)
        ⟨h3, 2, .app (.var 1) (.var 0), env2, st⟩
        ⟨h5, c.scope, c.term, c.env, st⟩ :=
      hcomb1.trans (.step hs8 (.refl _))
    have hcomb3 : DetSteps (iterTwiceSteps k + ((iterTwiceSteps k + 2) + 1))
        ⟨h2, 0, iterTwice k, Fin.elim0, q :: st⟩
        ⟨h5, c.scope, c.term, c.env, st⟩ :=
      hrun1.trans hcomb2
    have hsteps : iterTwiceSteps (k + 1) =
        (iterTwiceSteps k + ((iterTwiceSteps k + 2) + 1)) + 1 + 1 + 1 + 1 + 1 := by
      simp only [iterTwiceSteps]; omega
    have hh5 : h5 = h ++ ([ck] ++ [qClos] ++ ext1 ++ [q'Clos] ++ ext2) := by
      simp [h5, h4, h3, h2, h1, List.append_assoc]
    refine ⟨[ck] ++ [qClos] ++ ext1 ++ [q'Clos] ++ ext2, ?_⟩
    rw [← hh5, hsteps]
    exact .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 hcomb3))))

theorem slowTop_eval (k : Nat) :
    ∃ h' : Heap,
      DetSteps (slowSteps k) (State.init (slowTop k)) ⟨h', 0, .top, Fin.elim0, []⟩ := by
  let h1 : Heap := [⟨0, .top, Fin.elim0⟩]
  have hs1 : DetStep (State.init (slowTop k))
      ⟨h1, 0, iterTwice k, Fin.elim0, [0]⟩ := .app
  have hp : h1[0]? = some ⟨0, .top, Fin.elim0⟩ := rfl
  obtain ⟨ext, hrun⟩ := iterTwice_eval k (h := h1) (p := 0) (c := ⟨0, .top, Fin.elim0⟩) (st := []) hp
  exact ⟨h1 ++ ext, .step hs1 hrun⟩

theorem fastTop_eval (k : Nat) :
    DetSteps 2 (State.init (fastTop k))
      ⟨[⟨0, padKon (8 * k + 1), Fin.elim0⟩], 0, .top, Fin.elim0, []⟩ :=
  .step .app (.step .kon (.refl _))

/-! ### 2. Determinism and exact step savings for certified forward shortcuts -/

/-- Exact step savings of a certified forward shortcut: if `s₁` reaches `s₂` in
`d` deterministic steps and halts at `s_final` in `m` steps, then `d ≤ m` and
`s₂` reaches `s_final` in `m - d` steps. -/
theorem shortcut_saves_steps {d m : Nat} {s₁ s₂ s_final : State}
    (hshort : DetSteps d s₁ s₂)
    (hrun : DetSteps m s₁ s_final)
    (hhalt : detStep s_final = none) :
    d ≤ m ∧ DetSteps (m - d) s₂ s_final := by
  induction hshort generalizing m with
  | refl s =>
    exact ⟨Nat.zero_le m, by simpa using hrun⟩
  | @step d' s₀ s' s₂ hstep _ ih =>
    cases hrun with
    | refl =>
      have hsome := (detStep_eq_some_iff s_final s').mpr hstep
      rw [hhalt] at hsome
      cases hsome
    | @step m' _ s'' _ hstep' hrest =>
      have heq : s' = s'' := hstep.deterministic hstep'
      subst heq
      obtain ⟨hle, hrem⟩ := ih hrest
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrem⟩

/-- Deterministic halting uniqueness: two halted deterministic runs from the
same state have the exact same step count and final state. -/
theorem deterministic_halt {m₁ m₂ : Nat} {s s₁ s₂ : State}
    (h₁ : DetSteps m₁ s s₁) (hh₁ : detStep s₁ = none)
    (h₂ : DetSteps m₂ s s₂) (hh₂ : detStep s₂ = none) :
    m₁ = m₂ ∧ s₁ = s₂ := by
  obtain ⟨hle1, hrem1⟩ := shortcut_saves_steps h₁ h₂ hh₂
  obtain ⟨hle2, _⟩ := shortcut_saves_steps h₂ h₁ hh₁
  have hmeq : m₁ = m₂ := Nat.le_antisymm hle1 hle2
  subst hmeq
  simp only [Nat.sub_self] at hrem1
  cases hrem1
  exact ⟨rfl, rfl⟩

/-- **Exponential cost-destruction obstruction:** for every `k`, `fastTop k`
and `slowTop k` are extensionally equal in `H*`, `slowTop k` is strictly smaller
in syntax size (`nodes (slowTop k) < nodes (fastTop k)`), yet `fastTop k` halts
at `TOP` in `2` `SharedMachine` steps while every halted deterministic run of
`slowTop k` takes at least `2^k` (in fact, exactly `slowSteps k`) steps. -/
theorem cost_regression_exponential (k : Nat) :
    denote Fin.elim0 (fastTop k) = denote Fin.elim0 (slowTop k) ∧
    nodes (slowTop k) < nodes (fastTop k) ∧
    (∃ h_fast, DetSteps 2 (State.init (fastTop k)) ⟨h_fast, 0, .top, Fin.elim0, []⟩) ∧
    (∃ h_slow, DetSteps (slowSteps k) (State.init (slowTop k)) ⟨h_slow, 0, .top, Fin.elim0, []⟩) ∧
    2 ^ k ≤ slowSteps k ∧
    ∀ m s', DetSteps m (State.init (slowTop k)) s' → detStep s' = none → m = slowSteps k := by
  obtain ⟨h_slow, hslow_run⟩ := slowTop_eval k
  have hfast_run := fastTop_eval k
  have hden_fast : denote Fin.elim0 (fastTop k) = Top.top := by
    have hs := hfast_run.denote_eq (State.wf_init (fastTop k))
    rw [State.denote_init] at hs
    exact hs.trans Observation.Behavior.denote_top
  have hden_slow : denote Fin.elim0 (slowTop k) = Top.top := by
    have hs := hslow_run.denote_eq (State.wf_init (slowTop k))
    rw [State.denote_init] at hs
    exact hs.trans Observation.Behavior.denote_top
  refine ⟨hden_fast.trans hden_slow.symm, nodes_slowTop_lt_fastTop k,
    ⟨_, hfast_run⟩, ⟨h_slow, hslow_run⟩, two_pow_le_slowSteps k, ?_⟩
  intro m s' hrun hhalt
  exact (deterministic_halt hrun hhalt hslow_run rfl).1

/-! ### 3. Unconditional cycle conservativity and termination preservation -/

/-- Any relation `C ⊆ R^+` of certified forward shortcuts adds zero new
reachable pairs to `R^+`. -/
theorem transGen_union_of_sub_transGen {α : Type*} {R C : α → α → Prop}
    (hC : ∀ a b, C a b → Relation.TransGen R a b) (a b : α) :
    Relation.TransGen (fun x y => R x y ∨ C x y) a b ↔ Relation.TransGen R a b := by
  constructor
  · intro h
    induction h with
    | single hstep =>
      rcases hstep with hr | hc
      · exact .single hr
      · exact hC _ _ hc
    | tail _ hstep ih =>
      rcases hstep with hr | hc
      · exact ih.tail hr
      · exact ih.trans (hC _ _ hc)
  · intro h
    induction h with
    | single hr => exact .single (Or.inl hr)
    | tail _ hr ih => exact ih.tail (Or.inl hr)

/-- **Unconditional cycle conservativity:** certified forward shortcuts
`C ⊆ R^+` can never introduce a cycle not already present in `R`, even when `C`
increases syntactic term size. -/
theorem cycle_conservative_of_forward_shortcuts {α : Type*} {R C : α → α → Prop}
    (hC : ∀ a b, C a b → Relation.TransGen R a b) (a : α) :
    Relation.TransGen (fun x y => R x y ∨ C x y) a a ↔ Relation.TransGen R a a :=
  transGen_union_of_sub_transGen hC a a

private theorem transGen_swap {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) : Relation.TransGen (fun b a => R a b) y x := by
  induction h with
  | single hr => exact .single hr
  | tail _ hr ih => exact Relation.TransGen.trans (.single hr) ih

/-- **Strong-normalization preservation:** if `R` is terminating (accessible)
from `a`, then `R ∪ C` is also terminating from `a` for any forward shortcuts
`C ⊆ R^+`. -/
theorem acc_union_of_forward_shortcuts {α : Type*} {R C : α → α → Prop}
    (hC : ∀ a b, C a b → Relation.TransGen R a b) {a : α}
    (hacc : Acc (fun y x => R x y) a) :
    Acc (fun y x => R x y ∨ C x y) a := by
  have htrans : Acc (Relation.TransGen (fun y x => R x y)) a := hacc.transGen
  have hsub : Subrelation (fun y x => R x y ∨ C x y) (Relation.TransGen (fun y x => R x y)) := by
    intro y x hstep
    rcases hstep with hr | hc
    · exact .single hr
    · exact transGen_swap (hC x y hc)
  exact Subrelation.accessible hsub htrans

/-! ### 4. Counterexample: sound size-decreasing facts break cycle conservativity -/

private def dupArg : LambdaKappa 0 := .app (.kon .top) (.kon .top)
private def dupLhs : LambdaKappa 0 := .app (.lam (.app (.var 0) (.var 0))) dupArg
private def dupRhs : LambdaKappa 0 := .app dupArg dupArg

/-- **Size-decreasing facts break cycle conservativity:** there exist closed
`LambdaKappa 0` terms `a, b` with identical `H*` denotation and `nodes a < nodes b`
such that an acyclic single-step base relation `R` (`R a b`, modeling a
duplicating beta step) combined with a sound strictly size-decreasing fact `C`
(`C b a`) creates a 2-cycle in `R ∪ C`. -/
theorem size_decreasing_fact_breaks_cycle_conservativity :
    ∃ (a b : LambdaKappa 0) (R C : LambdaKappa 0 → LambdaKappa 0 → Prop),
      denote Fin.elim0 a = denote Fin.elim0 b ∧
      nodes a < nodes b ∧
      (∀ x y, R x y → denote Fin.elim0 x = denote Fin.elim0 y) ∧
      (∀ x, ¬ Relation.TransGen R x x) ∧
      (∀ x y, C x y → denote Fin.elim0 x = denote Fin.elim0 y ∧ nodes y < nodes x) ∧
      Relation.TransGen (fun x y => R x y ∨ C x y) a a := by
  let R : LambdaKappa 0 → LambdaKappa 0 → Prop := fun x y => x = dupLhs ∧ y = dupRhs
  let C : LambdaKappa 0 → LambdaKappa 0 → Prop := fun x y => x = dupRhs ∧ y = dupLhs
  have hnodes : nodes dupLhs < nodes dupRhs := by decide
  have hne : dupLhs ≠ dupRhs := fun h => Nat.ne_of_lt hnodes (congrArg nodes h)
  have hden_arg : denote Fin.elim0 dupArg = Top.top := by
    change Behavior.app (denote Fin.elim0 (.kon .top)) (denote Fin.elim0 (.kon .top)) = Top.top
    rw [denote_kon_apply]
    exact Observation.Behavior.denote_top
  have hden_rhs : denote Fin.elim0 dupRhs = Top.top := by
    change Behavior.app (denote Fin.elim0 dupArg) (denote Fin.elim0 dupArg) = Top.top
    rw [hden_arg]
    exact Observation.Behavior.top_apply Top.top
  have hden_lhs : denote Fin.elim0 dupLhs = Top.top := by
    change Behavior.app (denote Fin.elim0 (.lam (.app (.var 0) (.var 0))))
      (denote Fin.elim0 dupArg) = Top.top
    rw [denote_lam_apply]
    change Behavior.app (denote Fin.elim0 dupArg) (denote Fin.elim0 dupArg) = Top.top
    rw [hden_arg]
    exact Observation.Behavior.top_apply Top.top
  have hden : denote Fin.elim0 dupLhs = denote Fin.elim0 dupRhs := hden_lhs.trans hden_rhs.symm
  have hacyc : ∀ x, ¬ Relation.TransGen R x x := by
    intro x hcyc
    cases hcyc with
    | single hr => exact hne (hr.1.symm.trans hr.2)
    | @tail b _ hhead hlast =>
      cases hhead with
      | single h1 => exact hne (hlast.1.symm.trans h1.2)
      | tail _ h1 => exact hne (hlast.1.symm.trans h1.2)
  refine ⟨dupLhs, dupRhs, R, C, hden, hnodes, ?_, hacyc, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩; exact hden
  · rintro _ _ ⟨rfl, rfl⟩; exact ⟨hden.symm, hnodes⟩
  · exact .tail (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)

/-! ### 5. Topological conflict-free loading for complexity-increasing shortcuts -/

/-- `HasSubterm sub t` holds when `sub` occurs anywhere inside `t`. -/
inductive HasSubterm (sub : Term) : Term → Prop where
  | self : HasSubterm sub sub
  | appL {f x : Term} : HasSubterm sub f → HasSubterm sub (.app f x)
  | appR {f x : Term} : HasSubterm sub x → HasSubterm sub (.app f x)

/-- No subterm of `t` matches any key defined in `tbl`, ensuring `Irreducible tbl t`. -/
theorem irreducible_of_no_subterm {tbl : Term → Term → Option Term} {t : Term}
    (h : ∀ f x, tbl f x ≠ none → ¬ HasSubterm (.app f x) t) :
    Irreducible tbl t := by
  induction t with
  | s => exact .s
  | k => exact .k
  | j => exact .j
  | app f x ihf ihx =>
    refine .app (ihf fun a b hab hsub => h a b hab (.appL hsub))
      (ihx fun a b hab hsub => h a b hab (.appR hsub)) ?_
    cases hlook : tbl f x with
    | none => rfl
    | some r => exact (h f x (by rw [hlook]; simp) .self).elim

/-- Topological load-safety condition for a sequence of binary rules (including
size-increasing forward shortcuts): no earlier rule's LHS key collides with a
later rule's LHS key or occurs as a subterm of any later rule's LHS children or
RHS. -/
inductive LoadSafeOrder : List BinRule → Prop where
  | nil : LoadSafeOrder []
  | cons {p : BinRule} {rest : List BinRule} :
      (∀ q ∈ rest,
        p.1 ≠ q.1 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.1.1 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.1.2 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.2) →
      LoadSafeOrder rest →
      LoadSafeOrder (p :: rest)

private theorem loadRulesSeqFrom_of_loadSafeOrder {tbl : Term → Term → Option Term}
    (rules : List BinRule)
    (hsafe : LoadSafeOrder rules)
    (hdisj : ∀ q ∈ rules, tbl q.1.1 q.1.2 = none)
    (hnosub : ∀ q ∈ rules, ∀ a b, tbl a b ≠ none →
      ¬ HasSubterm (.app a b) q.1.1 ∧
      ¬ HasSubterm (.app a b) q.1.2 ∧
      ¬ HasSubterm (.app a b) q.2) :
    ∃ tbl', loadRulesSeqFrom tbl rules = some tbl' ∧
      ∀ a b, tbl' a b = (rulesLookup rules a b).or (tbl a b) := by
  induction hsafe generalizing tbl with
  | nil =>
    exact ⟨tbl, rfl, fun _ _ => by simp [rulesLookup]⟩
  | @cons p rest hfront hrest ih =>
    rcases p with ⟨⟨f, x⟩, r⟩
    have hnone : tbl f x = none := hdisj ((f, x), r) List.mem_cons_self
    have hns := hnosub ((f, x), r) List.mem_cons_self
    have hf_eq : canonBottomUp tbl f = f :=
      canonBottomUp_of_irreducible (irreducible_of_no_subterm fun a b hab => (hns a b hab).1)
    have hx_eq : canonBottomUp tbl x = x :=
      canonBottomUp_of_irreducible (irreducible_of_no_subterm fun a b hab => (hns a b hab).2.1)
    have hr_eq : canonBottomUp tbl r = r :=
      canonBottomUp_of_irreducible (irreducible_of_no_subterm fun a b hab => (hns a b hab).2.2)
    let tbl₁ : Term → Term → Option Term :=
      fun a b => if a = f ∧ b = x then some r else tbl a b
    have hload : loadRuleStrict tbl ((f, x), r) = some tbl₁ := by
      unfold loadRuleStrict
      exact ite_eq_left ⟨hf_eq, hx_eq, hr_eq, hnone⟩
    have hdisj₁ : ∀ q ∈ rest, tbl₁ q.1.1 q.1.2 = none := by
      intro q hq
      dsimp only [tbl₁]
      have hne : ¬ (q.1.1 = f ∧ q.1.2 = x) := by
        rintro ⟨h1, h2⟩
        exact (hfront q hq).1 (Prod.ext h1.symm h2.symm)
      rw [ite_eq_right hne]
      exact hdisj q (List.mem_cons_of_mem _ hq)
    have hnosub₁ : ∀ q ∈ rest, ∀ a b, tbl₁ a b ≠ none →
        ¬ HasSubterm (.app a b) q.1.1 ∧
        ¬ HasSubterm (.app a b) q.1.2 ∧
        ¬ HasSubterm (.app a b) q.2 := by
      intro q hq a b hab
      dsimp only [tbl₁] at hab
      by_cases hfx : a = f ∧ b = x
      · rcases hfx with ⟨rfl, rfl⟩
        exact ⟨(hfront q hq).2.1, (hfront q hq).2.2.1, (hfront q hq).2.2.2⟩
      · rw [ite_eq_right hfx] at hab
        exact hnosub q (List.mem_cons_of_mem _ hq) a b hab
    obtain ⟨tbl', hseq, hspec⟩ := ih hdisj₁ hnosub₁
    refine ⟨tbl', ?_, fun a b => ?_⟩
    · simp only [loadRulesSeqFrom, hload, hseq]
    · rw [hspec a b]
      unfold rulesLookup
      simp only [List.find?_cons]
      by_cases hab : (f, x) = (a, b)
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        have hnot_rest : rest.find? (fun q => decide (q.1 = (f, x))) = none := by
          rw [List.find?_eq_none]
          intro q hq hdec
          have hqeq : q.1 = (f, x) := of_decide_eq_true hdec
          exact (hfront q hq).1 hqeq.symm
        simp [hnot_rest, tbl₁]
      · have hne_ab : ¬ (a = f ∧ b = x) := by
          rintro ⟨rfl, rfl⟩; exact hab rfl
        have hdec : decide ((f, x) = (a, b)) = false := decide_eq_false hab
        rw [hdec]
        simp only [Option.or, tbl₁, ite_eq_right hne_ab]

/-- **Conflict-free topological loading for complexity-increasing shortcuts:**
any list of binary rules in `LoadSafeOrder` (including rules whose RHS is
syntactically larger than their LHS) loads sequentially into a strict
single-value hash-cons table with zero collisions and zero rule mutations,
reproducing `rulesLookup rules` identically. -/
theorem loadRulesSeq_of_loadSafeOrder (rules : List BinRule) (hsafe : LoadSafeOrder rules) :
    ∃ tbl, loadRulesSeq rules = some tbl ∧ ∀ a b, tbl a b = rulesLookup rules a b := by
  obtain ⟨tbl, hload, hspec⟩ := loadRulesSeqFrom_of_loadSafeOrder (tbl := fun _ _ => none)
    rules hsafe (fun _ _ => rfl) (fun _ _ _ _ h => (h rfl).elim)
  refine ⟨tbl, hload, fun a b => ?_⟩
  rw [hspec a b, Option.or_none]

/-- **Load order matters for complexity-increasing shortcuts:** there exist two
sound `H*` rules `r₁, r₂` (where `r₁` is size-increasing and `r₂` rewrites a
subterm of `r₁`'s RHS) such that sequential loading fails in order `[r₂, r₁]`
and succeeds with zero collisions in topological order `[r₁, r₂]`. -/
theorem loadRulesSeq_order_matters :
    ∃ (r₁ r₂ : BinRule),
      denoteTerm (.app r₁.1.1 r₁.1.2) = denoteTerm r₁.2 ∧
      denoteTerm (.app r₂.1.1 r₂.1.2) = denoteTerm r₂.2 ∧
      termWeight (.app r₁.1.1 r₁.1.2) < termWeight r₁.2 ∧
      loadRulesSeq [r₂, r₁] = none ∧
      ∃ tbl, loadRulesSeq [r₁, r₂] = some tbl ∧
        ∀ a b, tbl a b = rulesLookup [r₁, r₂] a b := by
  -- r₁: (K S) K  →  (K S) (K S K)  (sound: both denote S; size-increasing: 3 < 5)
  -- r₂: (K S) K  would collide, so use:
  -- r₁: (K J) K  →  (K J) ((K S) K)  (sound: both denote J; weight 3 < 5)
  -- r₂: (K S) K  →  S                (sound: both denote S; subterm of r₁'s RHS!)
  let r₁ : BinRule := ((.app .k .j, .k), .app (.app .k .j) (.app (.app .k .s) .k))
  let r₂ : BinRule := ((.app .k .s, .k), .s)
  have hk : ∀ x y : Behavior, Behavior.app (Behavior.app (denoteTerm .k) x) y = x :=
    CombinatoryAlgebra.app_k
  have hs₁ : denoteTerm (.app r₁.1.1 r₁.1.2) = denoteTerm r₁.2 := by
    change Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .j)) (denoteTerm .k) =
      Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .j))
        (Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .s)) (denoteTerm .k))
    rw [hk, hk]
  have hs₂ : denoteTerm (.app r₂.1.1 r₂.1.2) = denoteTerm r₂.2 :=
    hk (denoteTerm .s) (denoteTerm .k)
  have hwt : termWeight (.app r₁.1.1 r₁.1.2) < termWeight r₁.2 := by decide
  have hfail : loadRulesSeq [r₂, r₁] = none := by
    unfold loadRulesSeq loadRulesSeqFrom loadRuleStrict
    have hstep1 : canonBottomUp (fun _ _ => none) (.app .k .s) = .app .k .s := rfl
    have hstep2 : canonBottomUp (fun _ _ => none) .k = .k := rfl
    have hstep3 : canonBottomUp (fun _ _ => none) .s = .s := rfl
    simp only [r₂, r₁, hstep1, hstep2, hstep3, and_self, ite_true]
    have hmut :
        canonBottomUp
          (fun a b => if a = .app .k .s ∧ b = .k then some .s else none)
          (.app (.app .k .j) (.app (.app .k .s) .k)) =
        .app (.app .k .j) .s := by
      simp [canonBottomUp]
    have hne : Term.app (.app .k .j) .s ≠ .app (.app .k .j) (.app (.app .k .s) .k) := by decide
    have hcond : ¬ (canonBottomUp (fun a b => if a = .app .k .s ∧ b = .k then some .s else none)
        (.app .k .j) = .app .k .j ∧
      canonBottomUp (fun a b => if a = .app .k .s ∧ b = .k then some .s else none) .k = .k ∧
      canonBottomUp (fun a b => if a = .app .k .s ∧ b = .k then some .s else none)
        (.app (.app .k .j) (.app (.app .k .s) .k)) =
        .app (.app .k .j) (.app (.app .k .s) .k) ∧
      (if Term.app .k .j = .app .k .s ∧ Term.k = .k then some Term.s else none) = none) := by
      rintro ⟨_, _, h3, _⟩
      rw [hmut] at h3
      exact hne h3
    unfold loadRulesSeqFrom loadRuleStrict
    dsimp only
    rw [ite_eq_right hcond]
  have hsafe : LoadSafeOrder [r₁, r₂] := by
    refine .cons (fun q hq => ?_) (.cons (fun _ h => by cases h) .nil)
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro hsub
      cases hsub with
      | appL h => cases h
      | appR h => cases h
    · intro hsub; cases hsub
    · intro hsub; cases hsub
  exact ⟨r₁, r₂, hs₁, hs₂, hwt, hfail, loadRulesSeq_of_loadSafeOrder [r₁, r₂] hsafe⟩

/-! ### 6. Hash-consing interning loader and bidirectional subterm-disjointness -/

/-- Parse and hash-cons a term bottom-up into a single-value application table:
cached keys return their stored result, while uncached constructor subterms are
interned as identity entries `(g, y) ↦ .app g y`. -/
def internBottomUp (tbl : Term → Term → Option Term) :
    Term → Term × (Term → Term → Option Term)
  | .s => (.s, tbl)
  | .k => (.k, tbl)
  | .j => (.j, tbl)
  | .app f x =>
    let (g, tbl₁) := internBottomUp tbl f
    let (y, tbl₂) := internBottomUp tbl₁ x
    match tbl₂ g y with
    | some r => (r, tbl₂)
    | none =>
      (.app g y, fun a b => if a = g ∧ b = y then some (.app g y) else tbl₂ a b)

/-- Load one binary rule into a hash-consing table: parse and intern `f`, `x`,
and `r` bottom-up, then install `(g, y) ↦ r'` with a single-value invariant
(succeeding iff the key is unoccupied or already maps to `r'`). -/
def loadRuleHashCons (tbl : Term → Term → Option Term) (rule : BinRule) :
    Option (Term → Term → Option Term) :=
  let ((f, x), r) := rule
  let (g, tbl₁) := internBottomUp tbl f
  let (y, tbl₂) := internBottomUp tbl₁ x
  let (r', tbl₃) := internBottomUp tbl₂ r
  match tbl₃ g y with
  | none => some (fun a b => if a = g ∧ b = y then some r' else tbl₃ a b)
  | some prev => if prev = r' then some tbl₃ else none

/-- Sequentially load a list of rules into a hash-consing table starting from
`tbl`, failing on any single-value E-node collision. -/
def loadRulesHashConsFrom (tbl : Term → Term → Option Term) :
    List BinRule → Option (Term → Term → Option Term)
  | [] => some tbl
  | rule :: rest =>
    match loadRuleHashCons tbl rule with
    | none => none
    | some tbl' => loadRulesHashConsFrom tbl' rest

/-- Sequentially load a list of rules into an initially empty hash-consing
table. -/
def loadRulesHashCons (rules : List BinRule) : Option (Term → Term → Option Term) :=
  loadRulesHashConsFrom (fun _ _ => none) rules

/-- Bidirectional subterm-disjointness for a sequence of rules loaded into a
hash-consing table: distinct rules have distinct LHS keys, no rule's LHS occurs
in its own LHS children or RHS, and across every pair of rules neither rule's
LHS occurs in the other rule's LHS children or RHS. -/
inductive HashConsSafe : List BinRule → Prop where
  | nil : HashConsSafe []
  | cons {p : BinRule} {rest : List BinRule} :
      (¬ HasSubterm (.app p.1.1 p.1.2) p.1.1 ∧
       ¬ HasSubterm (.app p.1.1 p.1.2) p.1.2 ∧
       ¬ HasSubterm (.app p.1.1 p.1.2) p.2) →
      (∀ q ∈ rest,
        p.1 ≠ q.1 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.1.1 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.1.2 ∧
        ¬ HasSubterm (.app p.1.1 p.1.2) q.2 ∧
        ¬ HasSubterm (.app q.1.1 q.1.2) p.1.1 ∧
        ¬ HasSubterm (.app q.1.1 q.1.2) p.1.2 ∧
        ¬ HasSubterm (.app q.1.1 q.1.2) p.2) →
      HashConsSafe rest →
      HashConsSafe (p :: rest)

private theorem internBottomUp_spec {tbl : Term → Term → Option Term} {t : Term}
    (hno : ∀ a b r, tbl a b = some r → HasSubterm (.app a b) t → r = .app a b) :
    (internBottomUp tbl t).1 = t ∧
    (∀ a b r, tbl a b = some r → (internBottomUp tbl t).2 a b = some r) ∧
    (∀ a b r, (internBottomUp tbl t).2 a b = some r →
      tbl a b = some r ∨ (tbl a b = none ∧ r = .app a b ∧ HasSubterm (.app a b) t)) := by
  induction t generalizing tbl with
  | s =>
    exact ⟨rfl, fun _ _ _ h => h, fun _ _ _ h => Or.inl h⟩
  | k =>
    exact ⟨rfl, fun _ _ _ h => h, fun _ _ _ h => Or.inl h⟩
  | j =>
    exact ⟨rfl, fun _ _ _ h => h, fun _ _ _ h => Or.inl h⟩
  | app f x ihf ihx =>
    have hnof : ∀ a b r, tbl a b = some r → HasSubterm (.app a b) f → r = .app a b :=
      fun a b r h hsub => hno a b r h (.appL hsub)
    obtain ⟨hf_val, hf_mono, hf_new⟩ := ihf hnof
    let tbl₁ := (internBottomUp tbl f).2
    have hnox : ∀ a b r, tbl₁ a b = some r → HasSubterm (.app a b) x → r = .app a b := by
      intro a b r h hsub
      rcases hf_new a b r h with h0 | ⟨_, hr, _⟩
      · exact hno a b r h0 (.appR hsub)
      · exact hr
    obtain ⟨hx_val, hx_mono, hx_new⟩ := ihx hnox
    let tbl₂ := (internBottomUp tbl₁ x).2
    have hmatch :
        internBottomUp tbl (.app f x) =
        match tbl₂ f x with
        | some r => (r, tbl₂)
        | none => (.app f x, fun a b => if a = f ∧ b = x then some (.app f x) else tbl₂ a b) := by
      simp only [internBottomUp, hf_val, hx_val, tbl₁, tbl₂]
    rw [hmatch]
    cases hlook : tbl₂ f x with
    | some r =>
      have hr : r = .app f x := by
        rcases hx_new f x r hlook with h1 | ⟨_, hr', _⟩
        · rcases hf_new f x r h1 with h0 | ⟨_, hr', _⟩
          · exact hno f x r h0 .self
          · exact hr'
        · exact hr'
      subst hr
      refine ⟨rfl, fun a b r' h => hx_mono a b r' (hf_mono a b r' h), fun a b r' h => ?_⟩
      rcases hx_new a b r' h with h1 | ⟨h1n, hr', hsubx⟩
      · rcases hf_new a b r' h1 with h0 | ⟨h0n, hr', hsubf⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h0n, hr', .appL hsubf⟩
      · cases h0 : tbl a b with
        | some r0 =>
          have h1 : tbl₁ a b = some r0 := hf_mono a b r0 h0
          rw [h1] at h1n
          cases h1n
        | none => exact Or.inr ⟨rfl, hr', .appR hsubx⟩
    | none =>
      refine ⟨rfl, ?_, ?_⟩
      · intro a b r' h
        have h2 : tbl₂ a b = some r' := hx_mono a b r' (hf_mono a b r' h)
        by_cases hab : a = f ∧ b = x
        · rcases hab with ⟨rfl, rfl⟩
          rw [h2] at hlook
          cases hlook
        · dsimp only
          rw [ite_eq_right hab]
          exact h2
      · intro a b r' h
        dsimp only at h
        by_cases hab : a = f ∧ b = x
        · rcases hab with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩] at h
          have hr' := Option.some.inj h
          subst hr'
          cases h0 : tbl a b with
          | some r0 =>
            have h2 : tbl₂ a b = some r0 := hx_mono a b r0 (hf_mono a b r0 h0)
            rw [h2] at hlook
            cases hlook
          | none => exact Or.inr ⟨rfl, rfl, .self⟩
        · rw [ite_eq_right hab] at h
          rcases hx_new a b r' h with h1 | ⟨h1n, hr', hsubx⟩
          · rcases hf_new a b r' h1 with h0 | ⟨h0n, hr', hsubf⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h0n, hr', .appL hsubf⟩
          · cases h0 : tbl a b with
            | some r0 =>
              have h1 : tbl₁ a b = some r0 := hf_mono a b r0 h0
              rw [h1] at h1n
              cases h1n
            | none => exact Or.inr ⟨rfl, hr', .appR hsubx⟩

private theorem loadRulesHashConsFrom_of_hashConsSafe {tbl : Term → Term → Option Term}
    (rules : List BinRule)
    (hsafe : HashConsSafe rules)
    (hdisj : ∀ q ∈ rules, tbl q.1.1 q.1.2 = none)
    (hno : ∀ q ∈ rules, ∀ a b r, tbl a b = some r →
      (HasSubterm (.app a b) q.1.1 ∨ HasSubterm (.app a b) q.1.2 ∨ HasSubterm (.app a b) q.2) →
      r = .app a b) :
    ∃ tbl', loadRulesHashConsFrom tbl rules = some tbl' ∧
      (∀ a b r, tbl a b = some r → tbl' a b = some r) ∧
      (∀ q ∈ rules, tbl' q.1.1 q.1.2 = some q.2) ∧
      (∀ a b r, tbl' a b = some r →
        tbl a b = some r ∨
        rulesLookup rules a b = some r ∨
        r = .app a b) := by
  induction hsafe generalizing tbl with
  | nil =>
    exact ⟨tbl, rfl, (fun _ _ _ h => h), (fun _ h => by cases h), (fun _ _ _ h => Or.inl h)⟩
  | @cons p rest hself hfront hrest ih =>
    rcases p with ⟨⟨f, x⟩, r⟩
    have hp_none : tbl f x = none := hdisj ((f, x), r) List.mem_cons_self
    have hp_no := hno ((f, x), r) List.mem_cons_self
    obtain ⟨hf_val, hf_mono, hf_new⟩ :=
      internBottomUp_spec (tbl := tbl) (t := f) (fun a b r' h hs => hp_no a b r' h (Or.inl hs))
    let tbl₁ := (internBottomUp tbl f).2
    have hx_no : ∀ a b r', tbl₁ a b = some r' → HasSubterm (.app a b) x → r' = .app a b := by
      intro a b r' h hs
      rcases hf_new a b r' h with h0 | ⟨_, hr', _⟩
      · exact hp_no a b r' h0 (Or.inr (Or.inl hs))
      · exact hr'
    obtain ⟨hx_val, hx_mono, hx_new⟩ := internBottomUp_spec (tbl := tbl₁) (t := x) hx_no
    let tbl₂ := (internBottomUp tbl₁ x).2
    have hr_no : ∀ a b r', tbl₂ a b = some r' → HasSubterm (.app a b) r → r' = .app a b := by
      intro a b r' h hs
      rcases hx_new a b r' h with h1 | ⟨_, hr', _⟩
      · rcases hf_new a b r' h1 with h0 | ⟨_, hr', _⟩
        · exact hp_no a b r' h0 (Or.inr (Or.inr hs))
        · exact hr'
      · exact hr'
    obtain ⟨hr_val, hr_mono, hr_new⟩ := internBottomUp_spec (tbl := tbl₂) (t := r) hr_no
    let tbl₃ := (internBottomUp tbl₂ r).2
    have htbl3_new : ∀ a b r', tbl₃ a b = some r' →
        tbl a b = some r' ∨
        (tbl a b = none ∧ r' = .app a b ∧
          (HasSubterm (.app a b) f ∨ HasSubterm (.app a b) x ∨ HasSubterm (.app a b) r)) := by
      intro a b r' h
      rcases hr_new a b r' h with h2 | ⟨h2n, hr', hsr⟩
      · rcases hx_new a b r' h2 with h1 | ⟨h1n, hr', hsx⟩
        · rcases hf_new a b r' h1 with h0 | ⟨h0n, hr', hsf⟩
          · exact Or.inl h0
          · exact Or.inr ⟨h0n, hr', Or.inl hsf⟩
        · cases h0 : tbl a b with
          | some r0 =>
            have h1 : tbl₁ a b = some r0 := hf_mono a b r0 h0
            rw [h1] at h1n; cases h1n
          | none => exact Or.inr ⟨rfl, hr', Or.inr (Or.inl hsx)⟩
      · cases h0 : tbl a b with
        | some r0 =>
          have h2 : tbl₂ a b = some r0 := hx_mono a b r0 (hf_mono a b r0 h0)
          rw [h2] at h2n; cases h2n
        | none => exact Or.inr ⟨rfl, hr', Or.inr (Or.inr hsr)⟩
    have htbl3_fx : tbl₃ f x = none := by
      cases h3 : tbl₃ f x with
      | none => rfl
      | some r' =>
        rcases htbl3_new f x r' h3 with h0 | ⟨_, _, hsf | hsx | hsr⟩
        · rw [hp_none] at h0; cases h0
        · exact (hself.1 hsf).elim
        · exact (hself.2.1 hsx).elim
        · exact (hself.2.2 hsr).elim
    let tbl₄ : Term → Term → Option Term :=
      fun a b => if a = f ∧ b = x then some r else tbl₃ a b
    have hload : loadRuleHashCons tbl ((f, x), r) = some tbl₄ := by
      simp only [loadRuleHashCons, hf_val, hx_val, hr_val, tbl₁, tbl₂, tbl₃, htbl3_fx, tbl₄]
    have hmono4 : ∀ a b r', tbl a b = some r' → tbl₄ a b = some r' := by
      intro a b r' h
      have h3 := hr_mono a b r' (hx_mono a b r' (hf_mono a b r' h))
      dsimp only [tbl₄]
      by_cases hab : a = f ∧ b = x
      · rcases hab with ⟨rfl, rfl⟩
        rw [hp_none] at h; cases h
      · rw [ite_eq_right hab]; exact h3
    have hdisj4 : ∀ q ∈ rest, tbl₄ q.1.1 q.1.2 = none := by
      intro q hq
      have hfq := hfront q hq
      have hne : ¬ (q.1.1 = f ∧ q.1.2 = x) := by
        rintro ⟨h1, h2⟩
        exact hfq.1 (Prod.ext h1.symm h2.symm)
      dsimp only [tbl₄]
      rw [ite_eq_right hne]
      cases h3 : tbl₃ q.1.1 q.1.2 with
      | none => rfl
      | some r' =>
        rcases htbl3_new q.1.1 q.1.2 r' h3 with h0 | ⟨_, _, hsf | hsx | hsr⟩
        · rw [hdisj q (List.mem_cons_of_mem _ hq)] at h0; cases h0
        · exact (hfq.2.2.2.2.1 hsf).elim
        · exact (hfq.2.2.2.2.2.1 hsx).elim
        · exact (hfq.2.2.2.2.2.2 hsr).elim
    have hno4 : ∀ q ∈ rest, ∀ a b r', tbl₄ a b = some r' →
        (HasSubterm (.app a b) q.1.1 ∨ HasSubterm (.app a b) q.1.2 ∨ HasSubterm (.app a b) q.2) →
        r' = .app a b := by
      intro q hq a b r' h hsub
      have hfq := hfront q hq
      dsimp only [tbl₄] at h
      by_cases hab : a = f ∧ b = x
      · rcases hab with ⟨rfl, rfl⟩
        rcases hsub with hs1 | hs2 | hs3
        · exact (hfq.2.1 hs1).elim
        · exact (hfq.2.2.1 hs2).elim
        · exact (hfq.2.2.2.1 hs3).elim
      · rw [ite_eq_right hab] at h
        rcases htbl3_new a b r' h with h0 | ⟨_, hr', _⟩
        · exact hno q (List.mem_cons_of_mem _ hq) a b r' h0 hsub
        · exact hr'
    obtain ⟨tbl', hrest_load, hrest_mono, hrest_rules, hrest_cls⟩ := ih hdisj4 hno4
    refine ⟨tbl', ?_, ?_, ?_, ?_⟩
    · simp only [loadRulesHashConsFrom, hload, hrest_load]
    · intro a b r' h
      exact hrest_mono a b r' (hmono4 a b r' h)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact hrest_mono f x r (by simp [tbl₄])
      · exact hrest_rules q hqr
    · intro a b r' h
      rcases hrest_cls a b r' h with h4 | hlook | hid
      · dsimp only [tbl₄] at h4
        by_cases hab : a = f ∧ b = x
        · rcases hab with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩] at h4
          have hr' := Option.some.inj h4
          subst hr'
          exact Or.inr (Or.inl (by simp [rulesLookup]))
        · rw [ite_eq_right hab] at h4
          rcases htbl3_new a b r' h4 with h0 | ⟨_, hr', _⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inr hr')
      · by_cases hab : (f, x) = (a, b)
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          have hnone : rest.find? (fun q => decide (q.1 = (f, x))) = none := by
            rw [List.find?_eq_none]
            intro q hq hdec
            exact (hfront q hq).1 (of_decide_eq_true hdec).symm
          unfold rulesLookup at hlook
          rw [hnone] at hlook
          cases hlook
        · refine Or.inr (Or.inl ?_)
          unfold rulesLookup at hlook ⊢
          simp only [List.find?_cons, decide_eq_false hab]
          exact hlook
      · exact Or.inr (Or.inr hid)

/-- **Conflict-free, mutation-free hash-consing loader:** any list of rules
satisfying bidirectional subterm-disjointness (`HashConsSafe`, including
size-increasing forward shortcuts) loads cleanly in one pass of
`loadRulesHashCons`: every rule is installed verbatim without collisions, and
every other occupied table slot is an identity interning `(a, b) ↦ .app a b`. -/
theorem loadRulesHashCons_of_hashConsSafe (rules : List BinRule) (hsafe : HashConsSafe rules) :
    ∃ tbl, loadRulesHashCons rules = some tbl ∧
      (∀ q ∈ rules, tbl q.1.1 q.1.2 = some q.2) ∧
      (∀ a b r, tbl a b = some r → rulesLookup rules a b = some r ∨ r = .app a b) := by
  obtain ⟨tbl, hload, _, hrules, hcls⟩ :=
    loadRulesHashConsFrom_of_hashConsSafe (tbl := fun _ _ => none) rules hsafe
      (fun _ _ => rfl) (fun _ _ _ _ _ h => by cases h)
  refine ⟨tbl, hload, hrules, fun a b r h => ?_⟩
  rcases hcls a b r h with h0 | hlook | hid
  · cases h0
  · exact Or.inl hlook
  · exact Or.inr hid

/-- **Composing base rules with appended shortcuts:** if `base` and `shortcuts`
are each `HashConsSafe`, have disjoint LHS keys, and are mutually
subterm-disjoint, then `base ++ shortcuts` is `HashConsSafe` (and hence loads
cleanly into a hash-consing table in one pass). -/
theorem hashConsSafe_append {base shortcuts : List BinRule}
    (hbase : HashConsSafe base) (hshort : HashConsSafe shortcuts)
    (hcross : ∀ p ∈ base, ∀ q ∈ shortcuts,
      p.1 ≠ q.1 ∧
      ¬ HasSubterm (.app p.1.1 p.1.2) q.1.1 ∧
      ¬ HasSubterm (.app p.1.1 p.1.2) q.1.2 ∧
      ¬ HasSubterm (.app p.1.1 p.1.2) q.2 ∧
      ¬ HasSubterm (.app q.1.1 q.1.2) p.1.1 ∧
      ¬ HasSubterm (.app q.1.1 q.1.2) p.1.2 ∧
      ¬ HasSubterm (.app q.1.1 q.1.2) p.2) :
    HashConsSafe (base ++ shortcuts) := by
  induction hbase with
  | nil => exact hshort
  | @cons p rest hself hfront _ ih =>
    refine .cons hself (fun q hq => ?_) (ih fun r hr => hcross r (List.mem_cons_of_mem _ hr))
    rcases List.mem_append.mp hq with hqr | hqs
    · exact hfront q hqr
    · exact hcross p List.mem_cons_self q hqs

/-- **Premature interning flips the order behavior under hash-consing:** on the
same two sound `H*` rules `r₁` (size-increasing) and `r₂` (whose LHS occurs in
`r₁`'s RHS) from `loadRulesSeq_order_matters`, the pure-table order `[r₁, r₂]`
**fails** under `loadRulesHashCons` (because parsing `r₁`'s RHS interns
`r₂`'s LHS before `r₂` loads), whereas the reverse order `[r₂, r₁]` succeeds
(rewriting `r₁`'s RHS on the fly through `r₂`). -/
theorem loadRulesHashCons_premature_intern_fails :
    ∃ (r₁ r₂ : BinRule),
      denoteTerm (.app r₁.1.1 r₁.1.2) = denoteTerm r₁.2 ∧
      denoteTerm (.app r₂.1.1 r₂.1.2) = denoteTerm r₂.2 ∧
      termWeight (.app r₁.1.1 r₁.1.2) < termWeight r₁.2 ∧
      loadRulesHashCons [r₁, r₂] = none ∧
      ∃ tbl, loadRulesHashCons [r₂, r₁] = some tbl ∧
        tbl r₂.1.1 r₂.1.2 = some r₂.2 ∧
        tbl r₁.1.1 r₁.1.2 = some (.app (.app .k .j) .s) := by
  let r₁ : BinRule := ((.app .k .j, .k), .app (.app .k .j) (.app (.app .k .s) .k))
  let r₂ : BinRule := ((.app .k .s, .k), .s)
  have hk : ∀ x y : Behavior, Behavior.app (Behavior.app (denoteTerm .k) x) y = x :=
    CombinatoryAlgebra.app_k
  have hs₁ : denoteTerm (.app r₁.1.1 r₁.1.2) = denoteTerm r₁.2 := by
    change Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .j)) (denoteTerm .k) =
      Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .j))
        (Behavior.app (Behavior.app (denoteTerm .k) (denoteTerm .s)) (denoteTerm .k))
    rw [hk, hk]
  have hs₂ : denoteTerm (.app r₂.1.1 r₂.1.2) = denoteTerm r₂.2 :=
    hk (denoteTerm .s) (denoteTerm .k)
  have hwt : termWeight (.app r₁.1.1 r₁.1.2) < termWeight r₁.2 := by decide
  have hfail : loadRulesHashCons [r₁, r₂] = none := by
    simp [loadRulesHashCons, loadRulesHashConsFrom, loadRuleHashCons, internBottomUp, r₁, r₂]
  have hok :
      ∃ tbl, loadRulesHashCons [r₂, r₁] = some tbl ∧
        tbl r₂.1.1 r₂.1.2 = some r₂.2 ∧
        tbl r₁.1.1 r₁.1.2 = some (.app (.app .k .j) .s) := by
    simp [loadRulesHashCons, loadRulesHashConsFrom, loadRuleHashCons, internBottomUp, r₁, r₂]
  exact ⟨r₁, r₂, hs₁, hs₂, hwt, hfail, hok⟩

end Hstar.EGraph
