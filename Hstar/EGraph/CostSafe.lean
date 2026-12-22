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
5. **Topological conflict-free loading for complexity-increasing shortcuts
   (`loadRulesSeq_of_loadSafeOrder`, `loadRulesSeq_order_matters`):**
   Extends sequential hash-cons installation beyond interreduced size-decreasing
   rules: even when rules increase syntactic size, strict sequential loading
   succeeds with zero collisions and zero rule mutations whenever earlier rule
   LHSs do not occur as subterms of later rule LHS children or RHSs. A concrete
   2-rule example shows that installation order is essential.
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

end Hstar.EGraph
