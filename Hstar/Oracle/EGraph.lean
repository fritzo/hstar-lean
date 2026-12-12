module

public import Hstar.Oracle.CodeIndex
import Hstar.Oracle.QLessArithmetic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finset.Prod

/-! # Unary code handles from an E-graph

In a finite E-graph each handle names a regular tree language. Lookup is structural even
for cyclic E-graphs. Syntax depth measures bounded forward generation.
-/

@[expose] public section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat ClosedLambda

/-- Read-only lookup in an E-graph. Keys of type `α` identify E-classes.
The interface exposes three leaves and a partial application table. -/
structure EGraph (α : Type) where
  sKey : α
  kKey : α
  jKey : α
  applyKey : α → α → Option α

namespace EGraph

variable {α : Type} (g : EGraph α)

/-- The same E-class identifier can be used at each statically known quotation
level. A distinct type prevents confusing code handles with object keys. -/
structure Handle (α : Type) where
  key : α

def quotedApp (f x : Handle α) : Option (Handle α) :=
  (g.applyKey f.key x.key).map Handle.mk

def lookup : Term → Option α
  | .s => some g.sKey
  | .k => some g.kKey
  | .j => some g.jKey
  | .app t u => do
    let i ← lookup t
    let j ← lookup u
    g.applyKey i j

theorem lookup_app {t u : Term} {i j : α} (ht : g.lookup t = some i) (hu : g.lookup u = some j) :
    g.lookup (.app t u) = g.applyKey i j := by
  rw [lookup, ht, hu]
  rfl

theorem quotedApp_spec {t u : Term} {i j : α} (ht : g.lookup t = some i) (hu : g.lookup u = some j) :
    g.quotedApp ⟨i⟩ ⟨j⟩ = (g.lookup (.app t u)).map Handle.mk := by
  rw [g.lookup_app ht hu]
  rfl

/-- One forward step joins the three atoms and all known application
entries. Each pair of subtrees must come from the indicated input E-classes. -/
def step (v : α → Set Term) (k : α) : Set Term :=
  {t | (t = .s ∧ g.sKey = k) ∨ (t = .k ∧ g.kKey = k) ∨ (t = .j ∧ g.jKey = k) ∨
    ∃ i j, g.applyKey i j = some k ∧ ∃ f ∈ v i, ∃ x ∈ v j, t = .app f x}

def stage : Nat → α → Set Term
  | 0 => fun _ => ∅
  | n + 1 => g.step (stage n)

theorem stage_iff (n : Nat) (i : α) (t : Term) :
    t ∈ g.stage n i ↔ g.lookup t = some i ∧ depth t < n := by
  induction n generalizing i t with
  | zero => simp [stage]
  | succ n ih =>
    cases t with
    | s | k | j => simp [stage, step, lookup, depth]
    | app f x =>
      simp only [stage, step, Set.mem_ofPred_eq, Term.app.injEq, reduceCtorEq,
        false_and, false_or, ih, depth, Nat.succ_lt_succ_iff, max_lt_iff]
      constructor
      · rintro ⟨u, v, huv, _, ⟨hf, hfd⟩, _, ⟨hx, hxd⟩, rfl, rfl⟩
        exact ⟨(g.lookup_app hf hx).trans huv, hfd, hxd⟩
      · rintro ⟨h, hf, hx⟩
        rw [lookup] at h
        obtain ⟨u, hu, hu1⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, huv⟩ := Option.bind_eq_some_iff.mp hu1
        exact ⟨u, v, huv, f, ⟨hu, hf⟩, x, ⟨hv, hx⟩, rfl, rfl⟩

theorem stage_finite (n : Nat) (i : α) : (g.stage n i).Finite :=
  (termsBelow n).finite_toSet.subset fun t ht => mem_termsBelow.mpr ((g.stage_iff n i t).mp ht).2

/-- The semantic map is only used to verify the E-graph. -/
structure Sound (value : α → Behavior) : Prop where
  s : value g.sKey = Algebra.denote .s
  k : value g.kKey = Algebra.denote .k
  j : value g.jKey = Algebra.denote .j
  app : ∀ {i j k}, g.applyKey i j = some k → value k = Behavior.app (value i) (value j)

variable {value : α → Behavior}

theorem lookup_sound (h : g.Sound value) {t : Term} {i : α} (ht : g.lookup t = some i) :
    Algebra.denote t = value i := by
  induction t generalizing i with
  | s => simp only [lookup, Option.some.injEq] at ht; exact ht ▸ h.s.symm
  | k => simp only [lookup, Option.some.injEq] at ht; exact ht ▸ h.k.symm
  | j => simp only [lookup, Option.some.injEq] at ht; exact ht ▸ h.j.symm
  | app f x ihf ihx =>
    rw [lookup] at ht
    obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨v, hv, huv⟩ := Option.bind_eq_some_iff.mp h'
    rw [h.app huv, ← ihf hu, ← ihx hv]
    rfl

def index (h : g.Sound value) : Index α := ⟨g.lookup, value, g.lookup_sound h⟩

theorem stage_limit (h : g.Sound value) (i : α) :
    (⨆ n, pack (g.stage n i)) = (g.index h).view i := by
  refine le_antisymm (iSup_le fun n => pack_mono fun t ht => ((g.stage_iff n i t).mp ht).1) ?_
  refine iSup_le fun t => iSup_le fun ht => le_iSup_of_le (depth t + 1) ?_
  exact member_le ((g.stage_iff _ _ _).mpr ⟨ht, Nat.lt_succ_self _⟩)

/-- If the identity application loops back to a live E-class, no finite
depth exhausts its spellings. -/
theorem loop_unbounded {e i : α} {t : Term} (hid : g.lookup .identity = some e)
    (ht : g.lookup t = some i) (loop : g.applyKey e i = some i) (n : Nat) :
    ∃ u, g.lookup u = some i ∧ n ≤ depth u := by
  induction n with
  | zero => exact ⟨t, ht, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u, hu, hn⟩ := ih
    exact ⟨.app .identity u, (g.lookup_app hid hu).trans loop,
      Nat.succ_le_succ (hn.trans (le_max_right _ _))⟩

/-- Every finite sound E-graph misses a spelling of every behavior, even
if the E-graph has cycles. Hide an unrepresented argument behind K. -/
theorem missing_spelling [Finite α] (h : g.Sound value) (x : Behavior) :
    ∃ t : Term, Algebra.denote t = x ∧ g.lookup t = none := by
  have hi : Function.Injective QLess.decodeSyntax :=
    Function.LeftInverse.injective QLess.encode_decodeSyntax
  let _ : Infinite Behavior := Infinite.of_injective _ (Quoting.quote_injective.comp hi)
  obtain ⟨y, hy⟩ := (Set.finite_range value).exists_notMem
  have hn : g.lookup (termOf y) = none := by
    cases he : g.lookup (termOf y) with
    | none => rfl
    | some i => exact (hy ⟨i, (g.lookup_sound h he).symm.trans (denote_termOf _)⟩).elim
  refine ⟨.app (.app .k (termOf x)) (termOf y), ?_, ?_⟩
  · change app (app (Algebra.denote .k) (Algebra.denote (termOf x))) _ = _
    rw [k_apply, denote_termOf]
  · rw [lookup, hn]
    cases g.lookup (.app .k (termOf x)) <;> rfl

/-- The three leaf facts and preservation of known application entries
suffice to transport the entire (possibly infinite) language of an E-class. -/
theorem extends_of_entries {β : Type} {g' : EGraph β} {value' : β → Behavior}
    (h : g.Sound value) (h' : g'.Sound value') (m : α → β)
    (hs : g'.sKey = m g.sKey) (hk : g'.kKey = m g.kKey) (hj : g'.jKey = m g.jKey)
    (ha : ∀ i j k, g.applyKey i j = some k → g'.applyKey (m i) (m j) = some (m k)) :
    (g.index h).Extends (g'.index h') m := by
  intro t i ht
  change g.lookup t = some i at ht
  change g'.lookup t = some (m i)
  induction t generalizing i with
  | s => rw [lookup, hs, Option.some.inj ht]
  | k => rw [lookup, hk, Option.some.inj ht]
  | j => rw [lookup, hj, Option.some.inj ht]
  | app f x ihf ihx =>
    rw [lookup] at ht
    obtain ⟨u, hu, h1⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨v, hv, huv⟩ := Option.bind_eq_some_iff.mp h1
    exact (g'.lookup_app (ihf hu) (ihx hv)).trans (ha _ _ _ huv)

namespace Example

/-- Five E-classes. The identity is spelled by applying S K to K. -/
inductive EClassId where
  | sub | konst | join | sk | identity

open EClassId

def eGraph : EGraph EClassId where
  sKey := sub
  kKey := konst
  jKey := join
  applyKey
    | sub, konst => some sk
    | sk, konst => some identity
    | identity, x => some x
    | _, _ => none

noncomputable def denote : EClassId → Behavior
  | sub => Algebra.denote .s
  | konst => Algebra.denote .k
  | join => Algebra.denote .j
  | sk => Algebra.denote (.app .s .k)
  | identity => Algebra.denote .identity

theorem sound : eGraph.Sound denote where
  s := rfl
  k := rfl
  j := rfl
  app := by
    intro i j k h
    cases i <;> cases j <;> simp only [eGraph, reduceCtorEq, Option.some.injEq] at h <;>
      subst k <;> first | rfl | exact (Plotkin.id_app _).symm

theorem unbounded_identity (n : Nat) :
    ∃ t, eGraph.lookup t = some identity ∧ n ≤ depth t :=
  eGraph.loop_unbounded (e := identity) (t := .identity) rfl rfl rfl n

private def node : Term × Term ↪ Term where
  toFun p := .app p.1 p.2
  inj' := fun _ _ h => Prod.ext (Term.app.inj h).1 (Term.app.inj h).2

private def family : Nat → Finset Term
  | 0 => {.identity, .app .identity .identity}
  | n + 1 => (family n ×ˢ family n).map node

private theorem family_size (n : Nat) : (family n).card = 2 ^ (2 ^ n) := by
  induction n with
  | zero => decide
  | succ n ih => rw [family, Finset.card_map, Finset.card_product, ih, pow_succ 2 n, pow_mul, sq]

private theorem family_mem {n : Nat} {t : Term} (ht : t ∈ family n) :
    eGraph.lookup t = some identity ∧ depth t < n + 4 := by
  induction n generalizing t with
  | zero =>
    simp only [family, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact ⟨rfl, by decide⟩
  | succ n ih =>
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨h1, d1⟩ := ih hx
    obtain ⟨h2, d2⟩ := ih hy
    exact ⟨(eGraph.lookup_app h1 h2).trans rfl, Nat.succ_lt_succ (max_lt d1 d2)⟩

/-- The example E-graph represents a doubly exponential family of spellings
in one E-class. The bound counts represented trees. -/
theorem many_spellings (n : Nat) :
    ∃ s : Finset Term, s.card = 2 ^ (2 ^ n) ∧ ∀ t ∈ s, t ∈ eGraph.stage (n + 4) identity :=
  ⟨family n, family_size n, fun _ ht => (eGraph.stage_iff _ _ _).mpr (family_mem ht)⟩

end Example

end EGraph

end Hstar.Semiset
