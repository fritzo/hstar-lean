module

public import Hstar.LambdaKappa.Metadata

/-!
# Shared-heap Krivine machine and invariant cost semantics for `LambdaKappa`

Raw substitution in `LambdaKappa` suffers exponential size explosion (see
`Hstar.LambdaKappa.EagerGrowth` and `Hstar.LambdaKappa.EagerCappedGrowth`).
This module defines an acyclic heap-based Krivine machine (`SharedMachine`)
for `LambdaKappa` with deterministic steps (`DetStep`) and angelic `join`
branching (`AngelicStep`), and proves:

1. **Exact `H*` soundness:** Every deterministic step preserves the concrete
   contextual denotation in `Observation.Behavior` (`DetSteps.denote_eq`),
   every angelic step respects the observation order (`AngelicSteps.denote_le`),
   and a `join` state's denotation is the exact join of its two branches
   (`State.denote_join`).
2. **Linear heap and stack growth:** Every step allocates at most one heap cell
   and pushes at most one stack pointer, so `k` steps from a state `s` satisfy
   `s'.heap.length ≤ s.heap.length + k` and `s'.stack.length ≤ s.stack.length + k`.
3. **Subterm invariance and polynomial state size:** Every code term and every
   heap entry visited during a run is a scoped subterm of the initial term
   (`AngelicSteps.subtermsOf`), bounding total pointer-word memory after `k`
   steps by `(maxScope t + 2) * (k + 1)` (`AngelicSteps.sharedSize_le_init`).
4. **Exponential separation from raw eager substitution:** On the exact
   `EagerCappedGrowth` benchmark family (`closedBench k`, whose inner
   `source 0 k` has `10 * k + 5` input nodes and `4 * 2^k + 1` expanded nodes),
   the shared machine evaluates to `TOP` in `7 * k + 9` deterministic steps and
   `3 * k + 4` heap cells (`closedBench_linear_shared_eval`).
-/

@[expose] public section

namespace Hstar.LambdaKappa.SharedMachine

open Observation (Behavior)
open Observation.Behavior (bot_apply top_apply sup_app)

/-- A closure stored on the shared heap: a scoped `LambdaKappa` term together
with an environment mapping each free variable to a heap address. -/
structure HeapClos where
  scope : Nat
  term : LambdaKappa scope
  env : Fin scope → Nat

/-- An acyclic shared heap, stored oldest-first so appending preserves all
existing addresses. -/
abbrev Heap := List HeapClos

/-- Acyclicity invariant: every pointer inside heap entry `i` refers to a
strictly earlier entry `< i`. -/
def Heap.WF (h : Heap) : Prop :=
  ∀ (i : Nat) (hi : i < h.length) (v : Fin (h[i]).scope), (h[i]).env v < i

theorem Heap.wf_nil : Heap.WF [] := fun _ hi => (Nat.not_lt_zero _ hi).elim

private theorem heapClos_env_lt_of_eq {c1 c2 : HeapClos} {b : Nat} (heq : c1 = c2)
    (h : ∀ v : Fin c2.scope, c2.env v < b) : ∀ v : Fin c1.scope, c1.env v < b := by
  subst heq; exact h

theorem Heap.wf_append_singleton {h : Heap} (hwf : h.WF) (c : HeapClos)
    (hc : ∀ v : Fin c.scope, c.env v < h.length) :
    Heap.WF (h ++ [c]) := by
  intro i hi v
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < h.length
  · exact heapClos_env_lt_of_eq (List.getElem_append_left hlt) (hwf i hlt) v
  · have heq : i = h.length := by omega
    subst heq
    have hget : (h ++ [c])[h.length] = c := by simp
    exact heapClos_env_lt_of_eq hget hc v

/-- Evaluate heap address `p` in an acyclic heap `h` (returning `⊥` out of
bounds so callers avoid dependent bounds proofs). -/
def evalPtr (h : Heap) (hwf : h.WF) (p : Nat) : Behavior :=
  if hp : p < h.length then
    LambdaKappa.denote (fun v => evalPtr h hwf ((h[p]).env v)) (h[p]).term
  else
    ⊥
termination_by p
decreasing_by
  exact hwf p hp v

theorem evalPtr_of_lt (h : Heap) (hwf : h.WF) {p : Nat} (hp : p < h.length) :
    evalPtr h hwf p =
      LambdaKappa.denote (fun v => evalPtr h hwf ((h[p]).env v)) (h[p]).term := by
  rw [evalPtr, dite_eq_left hp]

/-- Extending a well-formed heap at the end preserves the denotation of all
existing addresses. -/
theorem evalPtr_append_of_lt {h : Heap} (hwf : h.WF) (c : HeapClos)
    (hc : ∀ v : Fin c.scope, c.env v < h.length) {p : Nat} (hp : p < h.length) :
    evalPtr (h ++ [c]) (Heap.wf_append_singleton hwf c hc) p = evalPtr h hwf p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have hp' : p < (h ++ [c]).length := by simp; omega
    rw [evalPtr_of_lt (h ++ [c]) _ hp', evalPtr_of_lt h hwf hp]
    have hget : (h ++ [c])[p] = h[p] := List.getElem_append_left hp
    have hstep :
        ∀ (c1 c2 : HeapClos) (heq : c1 = c2)
          (h1 : ∀ v : Fin c1.scope, c1.env v < p),
          LambdaKappa.denote (fun v => evalPtr (h ++ [c]) (Heap.wf_append_singleton hwf c hc) (c1.env v)) c1.term =
          LambdaKappa.denote (fun v => evalPtr h hwf (c2.env v)) c2.term := by
      intro c1 c2 heq h1
      subst heq
      congr 1
      funext v
      exact ih (c1.env v) (h1 v) (Nat.lt_trans (h1 v) hp)
    exact hstep _ _ hget (fun v => Heap.wf_append_singleton hwf c hc p hp' v)

/-- The newly pushed closure evaluates to its term in the previous heap. -/
theorem evalPtr_append_last {h : Heap} (hwf : h.WF) (c : HeapClos)
    (hc : ∀ v : Fin c.scope, c.env v < h.length) :
    evalPtr (h ++ [c]) (Heap.wf_append_singleton hwf c hc) h.length =
      LambdaKappa.denote (fun v => evalPtr h hwf (c.env v)) c.term := by
  have hp' : h.length < (h ++ [c]).length := by simp
  rw [evalPtr_of_lt (h ++ [c]) _ hp']
  have hget : (h ++ [c])[h.length] = c := by simp
  have hstep :
      ∀ (c1 c2 : HeapClos) (heq : c1 = c2) (hc2 : ∀ v : Fin c2.scope, c2.env v < h.length),
        LambdaKappa.denote (fun v => evalPtr (h ++ [c2]) (Heap.wf_append_singleton hwf c2 hc2) (c1.env v)) c1.term =
        LambdaKappa.denote (fun v => evalPtr h hwf (c2.env v)) c2.term := by
    intro c1 c2 heq hc2
    cases heq
    congr 1
    funext v
    exact evalPtr_append_of_lt hwf c1 hc2 (hc2 v)
  exact hstep _ c hget hc

/-- Apply a behavior to a list of argument behaviors from left to right. -/
def applyStack (f : Behavior) : List Behavior → Behavior
  | [] => f
  | x :: xs => applyStack (Behavior.app f x) xs

theorem applyStack_mono {f g : Behavior} (h : f ≤ g) (xs : List Behavior) :
    applyStack f xs ≤ applyStack g xs := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x xs ih => exact ih (Observation.Behavior.app_mono h le_rfl)

theorem applyStack_sup (f g : Behavior) (xs : List Behavior) :
    applyStack (f ⊔ g) xs = applyStack f xs ⊔ applyStack g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyStack, sup_app]
    exact ih _ _

/-- Machine state: acyclic heap, active scoped term, active environment, and
argument stack of heap pointers. -/
structure State where
  heap : Heap
  scope : Nat
  code : LambdaKappa scope
  env : Fin scope → Nat
  stack : List Nat

/-- Well-formedness of a machine state: the heap is acyclic and all active
environment and stack pointers are in bounds. -/
def State.WF (s : State) : Prop :=
  s.heap.WF ∧ (∀ v : Fin s.scope, s.env v < s.heap.length) ∧
    (∀ p ∈ s.stack, p < s.heap.length)

/-- Initial machine state for a closed term `t : LambdaKappa 0`. -/
def State.init (t : LambdaKappa 0) : State where
  heap := []
  scope := 0
  code := t
  env := Fin.elim0
  stack := []

theorem State.wf_init (t : LambdaKappa 0) : (State.init t).WF :=
  ⟨Heap.wf_nil, fun v => Fin.elim0 v, fun _ hp => (List.not_mem_nil hp).elim⟩

/-- Exact concrete contextual denotation of a well-formed machine state. -/
def State.denote (s : State) (hs : s.WF) : Behavior :=
  applyStack
    (LambdaKappa.denote (fun v => evalPtr s.heap hs.1 (s.env v)) s.code)
    (s.stack.map (evalPtr s.heap hs.1))

theorem State.denote_init (t : LambdaKappa 0) :
    (State.init t).denote (State.wf_init t) = LambdaKappa.denote Fin.elim0 t := by
  unfold State.denote State.init applyStack
  simp only [List.map_nil]
  congr 1
  funext v
  exact Fin.elim0 v

/-- Total shared pointer-word size of a machine state: active environment
width, stack length, and sum of stored environment widths (+1 header per cell). -/
def State.sharedSize (s : State) : Nat :=
  s.scope + s.stack.length + (s.heap.map (fun c => c.scope + 1)).sum

/-! ### Deterministic and angelic shared-heap transitions -/

/-- Deterministic one-step transition relation (halts on head values with empty
stack and on `join`, which requires angelic branching). -/
inductive DetStep : State → State → Prop where
  | app {h : Heap} {n : Nat} {f a : LambdaKappa n} {env : Fin n → Nat} {stack : List Nat} :
      DetStep ⟨h, n, .app f a, env, stack⟩
        ⟨h ++ [⟨n, a, env⟩], n, f, env, h.length :: stack⟩
  | lam {h : Heap} {n : Nat} {b : LambdaKappa (n + 1)} {env : Fin n → Nat}
      {p : Nat} {rest : List Nat} :
      DetStep ⟨h, n, .lam b, env, p :: rest⟩
        ⟨h, n + 1, b, Fin.cases p env, rest⟩
  | kon {h : Heap} {n : Nat} {b : LambdaKappa n} {env : Fin n → Nat}
      {p : Nat} {rest : List Nat} :
      DetStep ⟨h, n, .kon b, env, p :: rest⟩
        ⟨h, n, b, env, rest⟩
  | var {h : Heap} {n : Nat} {v : Fin n} {env : Fin n → Nat} {stack : List Nat}
      (hp : env v < h.length) :
      DetStep ⟨h, n, .var v, env, stack⟩
        ⟨h, (h[env v]).scope, (h[env v]).term, (h[env v]).env, stack⟩
  | top {h : Heap} {n : Nat} {env : Fin n → Nat} {p : Nat} {rest : List Nat} :
      DetStep ⟨h, n, .top, env, p :: rest⟩
        ⟨h, n, .top, env, rest⟩
  | bot {h : Heap} {n : Nat} {env : Fin n → Nat} {p : Nat} {rest : List Nat} :
      DetStep ⟨h, n, .bot, env, p :: rest⟩
        ⟨h, n, .bot, env, rest⟩

/-- Executable one-step deterministic transition function. -/
def detStep (s : State) : Option State :=
  match s with
  | ⟨h, n, .app f a, env, stack⟩ =>
    some ⟨h ++ [⟨n, a, env⟩], n, f, env, h.length :: stack⟩
  | ⟨h, n, .lam b, env, p :: rest⟩ =>
    some ⟨h, n + 1, b, Fin.cases p env, rest⟩
  | ⟨h, n, .kon b, env, _ :: rest⟩ =>
    some ⟨h, n, b, env, rest⟩
  | ⟨h, _, .var v, env, stack⟩ =>
    if hp : env v < h.length then
      let c := h[env v]
      some ⟨h, c.scope, c.term, c.env, stack⟩
    else none
  | ⟨h, n, .top, env, _ :: rest⟩ =>
    some ⟨h, n, .top, env, rest⟩
  | ⟨h, n, .bot, env, _ :: rest⟩ =>
    some ⟨h, n, .bot, env, rest⟩
  | _ => none

theorem detStep_eq_some_iff (s s' : State) : detStep s = some s' ↔ DetStep s s' := by
  constructor
  · rcases s with ⟨h, n, code, env, stack⟩
    cases code with
    | app f a =>
      simp only [detStep, Option.some.injEq]
      rintro rfl; exact .app
    | lam b =>
      cases stack with
      | nil => simp [detStep]
      | cons p rest =>
        simp only [detStep, Option.some.injEq]
        rintro rfl; exact .lam
    | kon b =>
      cases stack with
      | nil => simp [detStep]
      | cons p rest =>
        simp only [detStep, Option.some.injEq]
        rintro rfl; exact .kon
    | var v =>
      simp only [detStep]
      split
      · rename_i hp
        simp only [Option.some.injEq]
        rintro rfl; exact .var hp
      · intro hnone; cases hnone
    | top =>
      cases stack with
      | nil => simp [detStep]
      | cons p rest =>
        simp only [detStep, Option.some.injEq]
        rintro rfl; exact .top
    | bot =>
      cases stack with
      | nil => simp [detStep]
      | cons p rest =>
        simp only [detStep, Option.some.injEq]
        rintro rfl; exact .bot
    | join _ _ => simp [detStep]
  · intro hstep
    cases hstep with
    | app | lam | kon | top | bot => rfl
    | var hp => simp only [detStep, dite_eq_left hp]

theorem DetStep.deterministic {s s₁ s₂ : State} (h₁ : DetStep s s₁) (h₂ : DetStep s s₂) :
    s₁ = s₂ := by
  have e₁ := (detStep_eq_some_iff s s₁).mpr h₁
  have e₂ := (detStep_eq_some_iff s s₂).mpr h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- Angelic one-step relation: deterministic steps plus left/right `join`
branch selection. -/
inductive AngelicStep : State → State → Prop where
  | det {s s' : State} : DetStep s s' → AngelicStep s s'
  | joinLeft {h : Heap} {n : Nat} {l r : LambdaKappa n} {env : Fin n → Nat} {stack : List Nat} :
      AngelicStep ⟨h, n, .join l r, env, stack⟩ ⟨h, n, l, env, stack⟩
  | joinRight {h : Heap} {n : Nat} {l r : LambdaKappa n} {env : Fin n → Nat} {stack : List Nat} :
      AngelicStep ⟨h, n, .join l r, env, stack⟩ ⟨h, n, r, env, stack⟩

/-- Exact `k`-step deterministic execution. -/
inductive DetSteps : Nat → State → State → Prop where
  | refl (s : State) : DetSteps 0 s s
  | step {k : Nat} {s s₁ s₂ : State} : DetStep s s₁ → DetSteps k s₁ s₂ → DetSteps (k + 1) s s₂

/-- Exact `k`-step angelic execution. -/
inductive AngelicSteps : Nat → State → State → Prop where
  | refl (s : State) : AngelicSteps 0 s s
  | step {k : Nat} {s s₁ s₂ : State} :
      AngelicStep s s₁ → AngelicSteps k s₁ s₂ → AngelicSteps (k + 1) s s₂

theorem DetSteps.toAngelic {k : Nat} {s s' : State} (h : DetSteps k s s') :
    AngelicSteps k s s' := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step (.det h1) ih

theorem DetSteps.trans {k₁ k₂ : Nat} {s₁ s₂ s₃ : State}
    (h₁ : DetSteps k₁ s₁ s₂) (h₂ : DetSteps k₂ s₂ s₃) :
    DetSteps (k₁ + k₂) s₁ s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

theorem AngelicSteps.trans {k₁ k₂ : Nat} {s₁ s₂ s₃ : State}
    (h₁ : AngelicSteps k₁ s₁ s₂) (h₂ : AngelicSteps k₂ s₂ s₃) :
    AngelicSteps (k₁ + k₂) s₁ s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

/-! ### Well-formedness and exact `H*` soundness -/

theorem DetStep.wf {s s' : State} (hstep : DetStep s s') (hs : s.WF) : s'.WF := by
  rcases hs with ⟨hwf, henv, hstack⟩
  cases hstep with
  | app =>
    refine ⟨Heap.wf_append_singleton hwf _ henv, ?_, ?_⟩
    · intro v
      simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (henv v)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
      · simp only [List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt (hstack p hp)
  | lam =>
    refine ⟨hwf, ?_, fun q hq => hstack q (List.mem_cons_of_mem _ hq)⟩
    intro v
    refine Fin.cases ?_ (fun i => henv i) v
    exact hstack _ List.mem_cons_self
  | kon =>
    exact ⟨hwf, henv, fun q hq => hstack q (List.mem_cons_of_mem _ hq)⟩
  | var hp =>
    exact ⟨hwf, fun w => Nat.lt_trans (hwf _ hp w) hp, hstack⟩
  | top =>
    exact ⟨hwf, henv, fun q hq => hstack q (List.mem_cons_of_mem _ hq)⟩
  | bot =>
    exact ⟨hwf, henv, fun q hq => hstack q (List.mem_cons_of_mem _ hq)⟩

theorem AngelicStep.wf {s s' : State} (hstep : AngelicStep s s') (hs : s.WF) : s'.WF := by
  cases hstep with
  | det hd => exact hd.wf hs
  | joinLeft => exact hs
  | joinRight => exact hs

theorem DetSteps.wf {k : Nat} {s s' : State} (h : DetSteps k s s') (hs : s.WF) : s'.WF := by
  induction h with
  | refl => exact hs
  | step h1 _ ih => exact ih (h1.wf hs)

theorem AngelicSteps.wf {k : Nat} {s s' : State} (h : AngelicSteps k s s') (hs : s.WF) : s'.WF := by
  induction h with
  | refl => exact hs
  | step h1 _ ih => exact ih (h1.wf hs)

/-- Every deterministic step preserves the exact `H*` denotation. -/
theorem DetStep.denote_eq {s s' : State} (hstep : DetStep s s') (hs : s.WF) :
    s.denote hs = s'.denote (hstep.wf hs) := by
  cases hstep with
  | @app h n f a env stack =>
    have hwf : h.WF := hs.1
    have henv : ∀ v : Fin n, env v < h.length := hs.2.1
    have hstack : ∀ p ∈ stack, p < h.length := hs.2.2
    have hwf' : (h ++ [HeapClos.mk n a env]).WF := Heap.wf_append_singleton hwf ⟨n, a, env⟩ henv
    unfold State.denote
    simp only [List.map_cons, applyStack]
    have hcongr_f :
        LambdaKappa.denote (fun v => evalPtr (h ++ [⟨n, a, env⟩]) hwf' (env v)) f =
        LambdaKappa.denote (fun v => evalPtr h hwf (env v)) f := by
      congr 1; funext v; exact evalPtr_append_of_lt hwf ⟨n, a, env⟩ henv (henv v)
    have hcongr_a :
        evalPtr (h ++ [⟨n, a, env⟩]) hwf' h.length =
        LambdaKappa.denote (fun v => evalPtr h hwf (env v)) a :=
      evalPtr_append_last hwf ⟨n, a, env⟩ henv
    have hcongr_st :
        stack.map (evalPtr (h ++ [⟨n, a, env⟩]) hwf') = stack.map (evalPtr h hwf) := by
      apply List.map_congr_left
      intro p hp
      exact evalPtr_append_of_lt hwf ⟨n, a, env⟩ henv (hstack p hp)
    rw [hcongr_f, hcongr_a, hcongr_st]
    rfl
  | lam =>
    unfold State.denote
    simp only [List.map_cons, applyStack, denote_lam_apply]
    congr 2
    funext v
    refine Fin.cases rfl (fun _ => rfl) v
  | kon =>
    unfold State.denote
    simp only [List.map_cons, applyStack, denote_kon_apply]
  | @var h n v env stack hp =>
    unfold State.denote
    have hvar : LambdaKappa.denote (fun w => evalPtr h hs.1 (env w)) (.var v) =
        evalPtr h hs.1 (env v) := rfl
    rw [hvar, evalPtr_of_lt h hs.1 hp]
  | @top h n env p rest =>
    unfold State.denote
    simp only [List.map_cons, applyStack]
    have htop : LambdaKappa.denote (fun v => evalPtr h hs.1 (env v)) .top = Top.top :=
      Observation.Behavior.denote_top
    rw [htop, top_apply]
  | @bot h n env p rest =>
    unfold State.denote
    simp only [List.map_cons, applyStack]
    have hbot : LambdaKappa.denote (fun v => evalPtr h hs.1 (env v)) .bot = ⊥ :=
      Observation.Behavior.denote_bottom
    rw [hbot, bot_apply]

theorem DetSteps.denote_eq {k : Nat} {s s' : State} (h : DetSteps k s s') (hs : s.WF) :
    s.denote hs = s'.denote (h.wf hs) := by
  induction h with
  | refl => rfl
  | step h1 _ ih => exact (h1.denote_eq hs).trans (ih (h1.wf hs))

/-- A `join` state denotes the exact join of its left and right branches. -/
theorem State.denote_join {h : Heap} {n : Nat} {l r : LambdaKappa n}
    {env : Fin n → Nat} {stack : List Nat}
    (hs : (⟨h, n, .join l r, env, stack⟩ : State).WF) :
    (⟨h, n, .join l r, env, stack⟩ : State).denote hs =
      (⟨h, n, l, env, stack⟩ : State).denote hs ⊔
      (⟨h, n, r, env, stack⟩ : State).denote hs := by
  unfold State.denote
  rw [LambdaKappa.denote_join, applyStack_sup]

/-- Every angelic step respects the `H*` observation order. -/
theorem AngelicStep.denote_le {s s' : State} (hstep : AngelicStep s s') (hs : s.WF) :
    s'.denote (hstep.wf hs) ≤ s.denote hs := by
  cases hstep with
  | det hd => exact (hd.denote_eq hs).symm.le
  | joinLeft =>
    rw [State.denote_join hs]
    exact le_sup_left
  | joinRight =>
    rw [State.denote_join hs]
    exact le_sup_right

theorem AngelicSteps.denote_le {k : Nat} {s s' : State} (h : AngelicSteps k s s') (hs : s.WF) :
    s'.denote (h.wf hs) ≤ s.denote hs := by
  induction h with
  | refl => exact le_rfl
  | step h1 _ ih => exact (ih (h1.wf hs)).trans (h1.denote_le hs)

/-! ### Invariant resource bounds: linear heap/stack growth & subterm property -/

theorem DetStep.heap_le {s s' : State} (hstep : DetStep s s') :
    s'.heap.length ≤ s.heap.length + 1 := by
  cases hstep <;> simp

theorem DetStep.stack_le {s s' : State} (hstep : DetStep s s') :
    s'.stack.length ≤ s.stack.length + 1 := by
  cases hstep <;> simp <;> omega

theorem AngelicStep.heap_le {s s' : State} (hstep : AngelicStep s s') :
    s'.heap.length ≤ s.heap.length + 1 := by
  cases hstep with
  | det hd => exact hd.heap_le
  | joinLeft => simp
  | joinRight => simp

theorem AngelicStep.stack_le {s s' : State} (hstep : AngelicStep s s') :
    s'.stack.length ≤ s.stack.length + 1 := by
  cases hstep with
  | det hd => exact hd.stack_le
  | joinLeft => simp
  | joinRight => simp

/-- Linear heap growth: `k` steps allocate at most `k` heap cells. -/
theorem AngelicSteps.heap_le {k : Nat} {s s' : State} (h : AngelicSteps k s s') :
    s'.heap.length ≤ s.heap.length + k := by
  induction h with
  | refl => omega
  | step h1 _ ih =>
    have := h1.heap_le
    omega

/-- Linear stack growth: `k` steps push at most `k` stack entries. -/
theorem AngelicSteps.stack_le {k : Nat} {s s' : State} (h : AngelicSteps k s s') :
    s'.stack.length ≤ s.stack.length + k := by
  induction h with
  | refl => omega
  | step h1 _ ih =>
    have := h1.stack_le
    omega

/-- Closure of a pool of scoped terms under immediate subterms. -/
def SubtermClosed (pool : List (Sigma LambdaKappa)) : Prop :=
  (∀ {n} {f a : LambdaKappa n}, ⟨n, .app f a⟩ ∈ pool → ⟨n, f⟩ ∈ pool ∧ ⟨n, a⟩ ∈ pool) ∧
  (∀ {n} {b : LambdaKappa (n + 1)}, ⟨n, .lam b⟩ ∈ pool → ⟨n + 1, b⟩ ∈ pool) ∧
  (∀ {n} {b : LambdaKappa n}, ⟨n, .kon b⟩ ∈ pool → ⟨n, b⟩ ∈ pool) ∧
  (∀ {n} {l r : LambdaKappa n}, ⟨n, .join l r⟩ ∈ pool → ⟨n, l⟩ ∈ pool ∧ ⟨n, r⟩ ∈ pool)

theorem subtermClosed_scopedSubterms {n : Nat} (t : LambdaKappa n) :
    SubtermClosed (scopedSubterms t) := by
  induction t with
  | var _ | bot | top =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · simp only [scopedSubterms, List.mem_singleton, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, h⟩
        cases h
  | app f a ihf iha =>
    have hmem : ∀ u, u ∈ scopedSubterms (.app f a) ↔
        u = ⟨_, .app f a⟩ ∨ u ∈ scopedSubterms f ∨ u ∈ scopedSubterms a := by
      intro u; simp [scopedSubterms]
    refine ⟨fun {m} {f' a'} h => ?_, fun {m} {b'} h => ?_, fun {m} {b'} h => ?_, fun {m} {l' r'} h => ?_⟩
    · rcases (hmem _).mp h with heq | hf | ha
      · cases heq
        exact ⟨(hmem _).mpr (.inr (.inl (scopedSubterms_self f))),
               (hmem _).mpr (.inr (.inr (scopedSubterms_self a)))⟩
      · exact ⟨(hmem _).mpr (.inr (.inl (ihf.1 hf).1)), (hmem _).mpr (.inr (.inl (ihf.1 hf).2))⟩
      · exact ⟨(hmem _).mpr (.inr (.inr (iha.1 ha).1)), (hmem _).mpr (.inr (.inr (iha.1 ha).2))⟩
    · rcases (hmem _).mp h with heq | hf | ha
      · cases heq
      · exact (hmem _).mpr (.inr (.inl (ihf.2.1 hf)))
      · exact (hmem _).mpr (.inr (.inr (iha.2.1 ha)))
    · rcases (hmem _).mp h with heq | hf | ha
      · cases heq
      · exact (hmem _).mpr (.inr (.inl (ihf.2.2.1 hf)))
      · exact (hmem _).mpr (.inr (.inr (iha.2.2.1 ha)))
    · rcases (hmem _).mp h with heq | hf | ha
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (.inl (ihf.2.2.2 hf).1)), (hmem _).mpr (.inr (.inl (ihf.2.2.2 hf).2))⟩
      · exact ⟨(hmem _).mpr (.inr (.inr (iha.2.2.2 ha).1)), (hmem _).mpr (.inr (.inr (iha.2.2.2 ha).2))⟩
  | join l r ihl ihr =>
    have hmem : ∀ u, u ∈ scopedSubterms (.join l r) ↔
        u = ⟨_, .join l r⟩ ∨ u ∈ scopedSubterms l ∨ u ∈ scopedSubterms r := by
      intro u; simp [scopedSubterms]
    refine ⟨fun {m} {f' a'} h => ?_, fun {m} {b'} h => ?_, fun {m} {b'} h => ?_, fun {m} {l' r'} h => ?_⟩
    · rcases (hmem _).mp h with heq | hl | hr
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (.inl (ihl.1 hl).1)), (hmem _).mpr (.inr (.inl (ihl.1 hl).2))⟩
      · exact ⟨(hmem _).mpr (.inr (.inr (ihr.1 hr).1)), (hmem _).mpr (.inr (.inr (ihr.1 hr).2))⟩
    · rcases (hmem _).mp h with heq | hl | hr
      · cases heq
      · exact (hmem _).mpr (.inr (.inl (ihl.2.1 hl)))
      · exact (hmem _).mpr (.inr (.inr (ihr.2.1 hr)))
    · rcases (hmem _).mp h with heq | hl | hr
      · cases heq
      · exact (hmem _).mpr (.inr (.inl (ihl.2.2.1 hl)))
      · exact (hmem _).mpr (.inr (.inr (ihr.2.2.1 hr)))
    · rcases (hmem _).mp h with heq | hl | hr
      · cases heq
        exact ⟨(hmem _).mpr (.inr (.inl (scopedSubterms_self l))),
               (hmem _).mpr (.inr (.inr (scopedSubterms_self r)))⟩
      · exact ⟨(hmem _).mpr (.inr (.inl (ihl.2.2.2 hl).1)), (hmem _).mpr (.inr (.inl (ihl.2.2.2 hl).2))⟩
      · exact ⟨(hmem _).mpr (.inr (.inr (ihr.2.2.2 hr).1)), (hmem _).mpr (.inr (.inr (ihr.2.2.2 hr).2))⟩
  | lam b ih =>
    have hmem : ∀ u, u ∈ scopedSubterms (.lam b) ↔ u = ⟨_, .lam b⟩ ∨ u ∈ scopedSubterms b := by
      intro u; simp [scopedSubterms]
    refine ⟨fun {m} {f' a'} h => ?_, fun {m} {b'} h => ?_, fun {m} {b'} h => ?_, fun {m} {l' r'} h => ?_⟩
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (ih.1 hb).1), (hmem _).mpr (.inr (ih.1 hb).2)⟩
    · rcases (hmem _).mp h with heq | hb
      · cases heq; exact (hmem _).mpr (.inr (scopedSubterms_self b))
      · exact (hmem _).mpr (.inr (ih.2.1 hb))
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact (hmem _).mpr (.inr (ih.2.2.1 hb))
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (ih.2.2.2 hb).1), (hmem _).mpr (.inr (ih.2.2.2 hb).2)⟩
  | kon b ih =>
    have hmem : ∀ u, u ∈ scopedSubterms (.kon b) ↔ u = ⟨_, .kon b⟩ ∨ u ∈ scopedSubterms b := by
      intro u; simp [scopedSubterms]
    refine ⟨fun {m} {f' a'} h => ?_, fun {m} {b'} h => ?_, fun {m} {b'} h => ?_, fun {m} {l' r'} h => ?_⟩
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (ih.1 hb).1), (hmem _).mpr (.inr (ih.1 hb).2)⟩
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact (hmem _).mpr (.inr (ih.2.1 hb))
    · rcases (hmem _).mp h with heq | hb
      · cases heq; exact (hmem _).mpr (.inr (scopedSubterms_self b))
      · exact (hmem _).mpr (.inr (ih.2.2.1 hb))
    · rcases (hmem _).mp h with heq | hb
      · cases heq
      · exact ⟨(hmem _).mpr (.inr (ih.2.2.2 hb).1), (hmem _).mpr (.inr (ih.2.2.2 hb).2)⟩
where
  scopedSubterms_self {m : Nat} (u : LambdaKappa m) : ⟨m, u⟩ ∈ scopedSubterms u := by
    cases u <;> simp [scopedSubterms]

/-- Every active code term and every heap closure draws its syntax from `pool`. -/
def State.SubtermsOf (pool : List (Sigma LambdaKappa)) (s : State) : Prop :=
  ⟨s.scope, s.code⟩ ∈ pool ∧ ∀ c ∈ s.heap, ⟨c.scope, c.term⟩ ∈ pool

theorem DetStep.subtermsOf {pool : List (Sigma LambdaKappa)} (hclosed : SubtermClosed pool)
    {s s' : State} (hstep : DetStep s s') (hsub : s.SubtermsOf pool) :
    s'.SubtermsOf pool := by
  rcases hsub with ⟨hcode, hheap⟩
  cases hstep with
  | app =>
    refine ⟨(hclosed.1 hcode).1, ?_⟩
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hheap c hc
    · exact (hclosed.1 hcode).2
  | lam => exact ⟨hclosed.2.1 hcode, hheap⟩
  | kon => exact ⟨hclosed.2.2.1 hcode, hheap⟩
  | var hp => exact ⟨hheap _ (List.getElem_mem hp), hheap⟩
  | top => exact ⟨hcode, hheap⟩
  | bot => exact ⟨hcode, hheap⟩

theorem AngelicStep.subtermsOf {pool : List (Sigma LambdaKappa)} (hclosed : SubtermClosed pool)
    {s s' : State} (hstep : AngelicStep s s') (hsub : s.SubtermsOf pool) :
    s'.SubtermsOf pool := by
  cases hstep with
  | det hd => exact hd.subtermsOf hclosed hsub
  | joinLeft => exact ⟨(hclosed.2.2.2 hsub.1).1, hsub.2⟩
  | joinRight => exact ⟨(hclosed.2.2.2 hsub.1).2, hsub.2⟩

/-- Subterm property: every term ever visited or stored during `k` angelic steps
is a scoped subterm of the initial term. -/
theorem AngelicSteps.subtermsOf {pool : List (Sigma LambdaKappa)} (hclosed : SubtermClosed pool)
    {k : Nat} {s s' : State} (h : AngelicSteps k s s') (hsub : s.SubtermsOf pool) :
    s'.SubtermsOf pool := by
  induction h with
  | refl => exact hsub
  | step h1 _ ih => exact ih (h1.subtermsOf hclosed hsub)

/-- Maximum binder scope appearing in a term. -/
def maxScope {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => n
  | .app f a => max (maxScope f) (maxScope a)
  | .join l r => max (maxScope l) (maxScope r)
  | .lam b => max n (maxScope b)
  | .kon b => max n (maxScope b)

theorem scope_le_maxScope {n : Nat} (t : LambdaKappa n) :
    ∀ u ∈ scopedSubterms t, u.1 ≤ maxScope t := by
  induction t with
  | var _ | bot | top =>
    intro u hu
    simp only [scopedSubterms, List.mem_singleton] at hu
    subst hu
    exact Nat.le_refl _
  | @app m f a ihf iha =>
    intro u hu
    simp only [scopedSubterms, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hf | ha
    · have : m ≤ maxScope f := ihf ⟨m, f⟩ (by cases f <;> simp [scopedSubterms])
      exact Nat.le_trans this (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihf u hf) (Nat.le_max_left _ _)
    · exact Nat.le_trans (iha u ha) (Nat.le_max_right _ _)
  | @join m l r ihl ihr =>
    intro u hu
    simp only [scopedSubterms, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hl | hr
    · have : m ≤ maxScope l := ihl ⟨m, l⟩ (by cases l <;> simp [scopedSubterms])
      exact Nat.le_trans this (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihl u hl) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihr u hr) (Nat.le_max_right _ _)
  | lam b ih =>
    intro u hu
    simp only [scopedSubterms, List.mem_cons] at hu
    rcases hu with rfl | hb
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih u hb) (Nat.le_max_right _ _)
  | kon b ih =>
    intro u hu
    simp only [scopedSubterms, List.mem_cons] at hu
    rcases hu with rfl | hb
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih u hb) (Nat.le_max_right _ _)

theorem maxScope_le_nodes {n : Nat} (t : LambdaKappa n) : maxScope t ≤ n + nodes t := by
  induction t with
  | var _ | bot | top => simp [maxScope, nodes, complexity]
  | app f a ihf iha =>
    have hnodes : nodes (.app f a) = 1 + nodes f + nodes a := rfl
    simp only [maxScope, hnodes]
    omega
  | join l r ihl ihr =>
    have hnodes : nodes (.join l r) = 1 + nodes l + nodes r := rfl
    simp only [maxScope, hnodes]
    omega
  | lam b ih =>
    have hnodes : nodes (.lam b) = 1 + nodes b := rfl
    simp only [maxScope, hnodes]
    omega
  | kon b ih =>
    have hnodes : nodes (.kon b) = 1 + nodes b := rfl
    simp only [maxScope, hnodes]
    omega

private theorem list_sum_map_le {α : Type*} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Bilinear invariance bound: starting from a closed term `t`, after `k`
angelic (or deterministic) steps the total shared pointer-word memory is at
most `(maxScope t + 2) * (k + 1) ≤ (nodes t + 2) * (k + 1)`. -/
theorem AngelicSteps.sharedSize_le_init (t : LambdaKappa 0) {k : Nat} {s' : State}
    (h : AngelicSteps k (State.init t) s') :
    s'.sharedSize ≤ (maxScope t + 2) * (k + 1) := by
  have hsub0 : (State.init t).SubtermsOf (scopedSubterms t) := by
    refine ⟨?_, fun _ hc => (List.not_mem_nil hc).elim⟩
    cases t <;> simp [State.init, scopedSubterms]
  have hsub := h.subtermsOf (subtermClosed_scopedSubterms t) hsub0
  have hheap : s'.heap.length ≤ k := by simpa [State.init] using h.heap_le
  have hstack : s'.stack.length ≤ k := by simpa [State.init] using h.stack_le
  have hscope : s'.scope ≤ maxScope t := scope_le_maxScope t _ hsub.1
  have hsum : (s'.heap.map (fun c => c.scope + 1)).sum ≤ s'.heap.length * (maxScope t + 1) :=
    list_sum_map_le s'.heap (fun c => c.scope + 1) (maxScope t + 1)
      (fun c hc => Nat.add_le_add_right (scope_le_maxScope t _ (hsub.2 c hc)) 1)
  have hsum_k : s'.heap.length * (maxScope t + 1) ≤ k * (maxScope t + 1) :=
    Nat.mul_le_mul_right _ hheap
  unfold State.sharedSize
  calc
    s'.scope + s'.stack.length + (s'.heap.map (fun c => c.scope + 1)).sum
      ≤ maxScope t + k + k * (maxScope t + 1) := by omega
    _ ≤ (maxScope t + 2) * (k + 1) := by
      have h1 : (maxScope t + 2) * (k + 1) = maxScope t * k + maxScope t + 2 * k + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
        omega
      have h2 : k * (maxScope t + 1) = maxScope t * k + k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega

theorem AngelicSteps.sharedSize_le_nodes (t : LambdaKappa 0) {k : Nat} {s' : State}
    (h : AngelicSteps k (State.init t) s') :
    s'.sharedSize ≤ (nodes t + 2) * (k + 1) := by
  have h1 := h.sharedSize_le_init t
  have h2 : maxScope t ≤ nodes t := by simpa using maxScope_le_nodes t
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.add_le_add_right h2 2))

/-! ### Exponential separation on the `EagerCappedGrowth` benchmark family -/

def benchPair (n : Nat) : LambdaKappa (n + 2) := .app (.var 0) (.var 1)
def benchPairShift (n : Nat) : LambdaKappa (n + 3) := .app (.var 1) (.var 2)

def benchSource : (n k : Nat) → LambdaKappa (n + 2)
  | _, 0 => .app (.app (.var 0) (.var 1)) .top
  | n, k + 1 => .app (.lam (.app (.lam (benchSource (n + 2) k)) (benchPairShift n))) (benchPair n)

theorem nodes_benchSource (n k : Nat) : nodes (benchSource n k) = 10 * k + 5 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change 1 + (1 + (1 + (1 + nodes (benchSource (n + 2) k)) + 3)) + 3 = _
    rw [ih]; omega

/-- Closed benchmark term: `(λx y. benchSource 0 k) TOP TOP`. -/
def closedBench (k : Nat) : LambdaKappa 0 :=
  .app (.app (.lam (.lam (benchSource 0 k))) .top) .top

theorem nodes_closedBench (k : Nat) : nodes (closedBench k) = 10 * k + 11 := by
  change 1 + (1 + (1 + (1 + nodes (benchSource 0 k))) + 1) + 1 = _
  rw [nodes_benchSource]; omega

/-- A pointer `p` in `h` is a chain of `d` head-variable applications terminating
at a closed `TOP` closure. -/
inductive TopHeadChain (h : Heap) : Nat → Nat → Prop where
  | base {p : Nat} : h[p]? = some ⟨0, .top, Fin.elim0⟩ → TopHeadChain h p 0
  | appLeft {p d m : Nat} {v : Fin m} {a : LambdaKappa m} {env : Fin m → Nat} :
      h[p]? = some ⟨m, .app (.var v) a, env⟩ →
      TopHeadChain h (env v) d →
      TopHeadChain h p (d + 1)

private theorem TopHeadChain.append {h : Heap} {p d : Nat} (hc : TopHeadChain h p d)
    (c : HeapClos) : TopHeadChain (h ++ [c]) p d := by
  induction hc with
  | @base q hp =>
    have hlt : q < h.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp
      cases hp
    exact .base (by rwa [List.getElem?_append_left hlt])
  | @appLeft q _ _ _ _ _ hp _ ih =>
    have hlt : q < h.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp
      cases hp
    exact .appLeft (by rwa [List.getElem?_append_left hlt]) ih

private theorem detSteps_top_absorb (h : Heap) (st : List Nat) :
    DetSteps st.length ⟨h, 0, .top, Fin.elim0, st⟩ ⟨h, 0, .top, Fin.elim0, []⟩ := by
  induction st with
  | nil => exact .refl _
  | cons _ _ ih => exact .step .top ih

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

private theorem detSteps_topHeadChain {d : Nat} :
    ∀ {h : Heap} {m : Nat} {v : Fin m} {env : Fin m → Nat} {st : List Nat},
      TopHeadChain h (env v) d →
      ∃ (h' : Heap) (st' : List Nat),
        DetSteps (2 * d + 1) ⟨h, m, .var v, env, st⟩ ⟨h', 0, .top, Fin.elim0, st'⟩ ∧
        h'.length = h.length + d ∧
        st'.length = st.length + d := by
  induction d with
  | zero =>
    intro h m v env st hc
    cases hc with
    | base hp =>
      exact ⟨h, st, .step (detStep_var_of_getElem? hp) (.refl _), by simp, by simp⟩
  | succ d ih =>
    intro h m v env st hc
    cases hc with
    | appLeft hp hc' =>
      rename_i m' v' a' env'
      have hstep1 := detStep_var_of_getElem? (m := m) (v := v) (env := env) (st := st) hp
      have hstep2 : DetStep ⟨h, m', .app (.var v') a', env', st⟩
          ⟨h ++ [⟨m', a', env'⟩], m', .var v', env', h.length :: st⟩ := .app
      obtain ⟨h', st', hsteps, hlen, hstlen⟩ := ih (hc'.append ⟨m', a', env'⟩)
      refine ⟨h', st', ?_, ?_, ?_⟩
      · have htot : 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 := by omega
        rw [htot]
        exact .step hstep1 (.step hstep2 hsteps)
      · rw [hlen, List.length_append, List.length_singleton]; omega
      · rw [hstlen, List.length_cons]; omega

private theorem benchSource_eval {k : Nat} :
    ∀ {n d : Nat} {h : Heap} {env : Fin (n + 2) → Nat} {st : List Nat},
      TopHeadChain h (env 0) d →
      ∃ h' : Heap,
        DetSteps (7 * k + 3 * d + st.length + 5)
          ⟨h, n + 2, benchSource n k, env, st⟩
          ⟨h', 0, .top, Fin.elim0, []⟩ ∧
        h'.length = h.length + 3 * k + d + 2 := by
  induction k with
  | zero =>
    intro n d h env st hc
    let h1 := h ++ [⟨n + 2, .top, env⟩]
    let h2 := h1 ++ [⟨n + 2, .var 1, env⟩]
    have hs1 : DetStep ⟨h, n + 2, benchSource n 0, env, st⟩
        ⟨h1, n + 2, .app (.var 0) (.var 1), env, h.length :: st⟩ := .app
    have hs2 : DetStep ⟨h1, n + 2, .app (.var 0) (.var 1), env, h.length :: st⟩
        ⟨h2, n + 2, .var 0, env, h1.length :: h.length :: st⟩ := .app
    have hc2 : TopHeadChain h2 (env 0) d := (hc.append _).append _
    obtain ⟨h', st', hchain, hlen, hstlen⟩ :=
      detSteps_topHeadChain (st := h1.length :: h.length :: st) hc2
    have habs := detSteps_top_absorb h' st'
    have hcomb := hchain.trans habs
    have hstlen' : st'.length = st.length + 2 + d := by
      rw [hstlen, List.length_cons, List.length_cons]
    have hsteps : 7 * 0 + 3 * d + st.length + 5 = ((2 * d + 1) + st'.length) + 1 + 1 := by
      omega
    refine ⟨h', ?_, ?_⟩
    · rw [hsteps]
      exact .step hs1 (.step hs2 hcomb)
    · have hh2 : h2.length = h.length + 2 := by
        simp only [h2, h1, List.length_append, List.length_singleton]
      omega
  | succ k ih =>
    intro n d h env st hc
    let p0 := h.length
    let h1 := h ++ [⟨n + 2, benchPair n, env⟩]
    let env1 : Fin (n + 3) → Nat := Fin.cases p0 env
    let p1 := h1.length
    let h2 := h1 ++ [⟨n + 3, benchPairShift n, env1⟩]
    let env2 : Fin (n + 4) → Nat := Fin.cases p1 env1
    have hs1 : DetStep ⟨h, n + 2, benchSource n (k + 1), env, st⟩
        ⟨h1, n + 2, .lam (.app (.lam (benchSource (n + 2) k)) (benchPairShift n)),
          env, p0 :: st⟩ := .app
    have hs2 : DetStep
        ⟨h1, n + 2, .lam (.app (.lam (benchSource (n + 2) k)) (benchPairShift n)),
          env, p0 :: st⟩
        ⟨h1, n + 3, .app (.lam (benchSource (n + 2) k)) (benchPairShift n), env1, st⟩ := .lam
    have hs3 : DetStep
        ⟨h1, n + 3, .app (.lam (benchSource (n + 2) k)) (benchPairShift n), env1, st⟩
        ⟨h2, n + 3, .lam (benchSource (n + 2) k), env1, p1 :: st⟩ := .app
    have hs4 : DetStep
        ⟨h2, n + 3, .lam (benchSource (n + 2) k), env1, p1 :: st⟩
        ⟨h2, n + 4, benchSource (n + 2) k, env2, st⟩ := .lam
    have hp1_eq : h2[p1]? = some ⟨n + 3, .app (.var 1) (.var 2), env1⟩ := by
      simp [h2, p1, benchPairShift]
    have hc2 : TopHeadChain h2 (env2 0) (d + 1) := by
      have henv1_1 : env1 1 = env 0 := rfl
      have hsub : TopHeadChain h2 (env1 1) d := by
        rw [henv1_1]
        exact (hc.append _).append _
      exact .appLeft hp1_eq hsub
    obtain ⟨h', hrest, hlen⟩ := ih (n := n + 2) (d := d + 1) (h := h2) (env := env2) (st := st) hc2
    have hsteps : 7 * (k + 1) + 3 * d + st.length + 5 =
        (7 * k + 3 * (d + 1) + st.length + 5) + 1 + 1 + 1 + 1 := by omega
    refine ⟨h', ?_, ?_⟩
    · rw [hsteps]
      exact .step hs1 (.step hs2 (.step hs3 (.step hs4 hrest)))
    · have hh2 : h2.length = h.length + 2 := by
        simp only [h2, h1, List.length_append, List.length_singleton]
      omega

/-- Exponential separation on the `EagerCappedGrowth` benchmark family:
`closedBench k` has `10 * k + 11` input nodes (whose inner `source 0 k` expands
to `4 * 2^k + 1` nodes under raw eager substitution), yet the shared-heap
Krivine machine evaluates it to `TOP` in `7 * k + 9` deterministic steps and
`3 * k + 4` heap cells. -/
theorem closedBench_linear_shared_eval (k : Nat) :
    ∃ h' : Heap,
      DetSteps (7 * k + 9) (State.init (closedBench k)) ⟨h', 0, .top, Fin.elim0, []⟩ ∧
      h'.length = 3 * k + 4 := by
  let h1 : Heap := [] ++ [⟨0, .top, Fin.elim0⟩]
  let h2 : Heap := h1 ++ [⟨0, .top, Fin.elim0⟩]
  have hs1 : DetStep (State.init (closedBench k))
      ⟨h1, 0, .app (.lam (.lam (benchSource 0 k))) .top, Fin.elim0, [0]⟩ := .app
  have hs2 : DetStep
      ⟨h1, 0, .app (.lam (.lam (benchSource 0 k))) .top, Fin.elim0, [0]⟩
      ⟨h2, 0, .lam (.lam (benchSource 0 k)), Fin.elim0, [1, 0]⟩ := .app
  have hs3 : DetStep
      ⟨h2, 0, .lam (.lam (benchSource 0 k)), Fin.elim0, [1, 0]⟩
      ⟨h2, 1, .lam (benchSource 0 k), Fin.cases 1 Fin.elim0, [0]⟩ := .lam
  have hs4 : DetStep
      ⟨h2, 1, .lam (benchSource 0 k), Fin.cases 1 Fin.elim0, [0]⟩
      ⟨h2, 2, benchSource 0 k, Fin.cases 0 (Fin.cases 1 Fin.elim0), []⟩ := .lam
  have hc : TopHeadChain h2 (Fin.cases 0 (Fin.cases 1 Fin.elim0) 0) 0 :=
    .base (by simp [h2, h1])
  obtain ⟨h', hrest, hlen⟩ :=
    benchSource_eval (k := k) (n := 0) (d := 0) (h := h2)
      (env := Fin.cases 0 (Fin.cases 1 Fin.elim0)) (st := []) hc
  have hsteps : 7 * k + 9 = (7 * k + 3 * 0 + ([] : List Nat).length + 5) + 1 + 1 + 1 + 1 := by
    simp
  refine ⟨h', ?_, ?_⟩
  · rw [hsteps]
    exact .step hs1 (.step hs2 (.step hs3 (.step hs4 hrest)))
  · rw [hlen]; simp [h2, h1]; omega

end Hstar.LambdaKappa.SharedMachine
