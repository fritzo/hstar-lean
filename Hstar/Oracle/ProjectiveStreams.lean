module

public import Hstar.Oracle.ReflectionLevels
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamNames
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Hstar.Oracle.StreamReflection

/-! # Iterated exclusion classifies projective stream properties

Start at the coanalytic sets. Each new level takes the complement of a
projection over Baire space. The corresponding judgment quantifies over
unrestricted completed values, without a sort predicate in its definition.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open MeasureTheory Reflection
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open PartrecCompiler (num)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "G" => embed natGuard
local notation "S" => embed (Algebra.denote Term.s)
local notation "B" => embed (Algebra.denote Term.b)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

/-- Index zero denotes the first universal projective class. -/
def Universal : ℕ → {α : Type} → [TopologicalSpace α] → Set (ℕ → α) → Prop
  | 0, _, _, P => AnalyticSet Pᶜ
  | n + 1, α, _, P => ∃ Q : Set (ℕ → α × ℕ), Universal n Q ∧
      ∀ s, s ∈ P ↔ ∀ t : ℕ → ℕ, (fun i => (s i,t i)) ∉ Q

variable {α : Type} {a : α → Completion} {P : Set (ℕ → α)} {n : ℕ}

def AtLevel (a : α → Completion) (n : ℕ) (P : Set (ℕ → α)) :=
  ∃ e, ∀ s x, Names a s x → (s ∈ P ↔ Holds (n + 1) (app e x))

def withNat (a : α → Completion) (z : α × ℕ) := pair (a z.1) (embed (num z.2))

theorem Separated.withNat (ha : Separated a) : Separated (StreamOrder.withNat a) := by
  rintro ⟨i,m⟩
  obtain ⟨p,hp,off⟩ := ha i
  obtain ⟨q,hq,miss⟩ := num_separated m
  refine ⟨app (app S (comp p hd)) (comp q tl), ?_, ?_⟩
  · simp only [StreamOrder.withNat, subs_apply, comp_apply, hd_pair, tl_pair, hp, hq,
      identity_apply]
  rintro ⟨j,k⟩ ne
  simp only [StreamOrder.withNat, subs_apply, comp_apply, hd_pair, tl_pair]
  by_cases he : j = i
  · rw [he, hp, identity_apply]
    exact miss k (fun e => ne (Prod.ext he e))
  rw [off j he, bot_apply]

/-- Pair two streams pointwise without changing either input. -/
def zipProgram := app (app S (comp S (comp (app B concrete.pr) hd))) tl

theorem zip_at {s : ℕ → α} {t : ℕ → ℕ} {x y : Completion}
    (hx : Names a s x) (hy : Names (fun i => embed (num i)) t y) :
    Names (withNat a) (fun i => (s i,t i)) (app zipProgram (pair x y)) := by
  intro n
  rw [zipProgram, subs_apply, comp_apply, comp_apply, hd_pair, tl_pair]
  change app (concrete.push x y) _ = _
  rw [push_at, hx n, hy n]
  rfl

/-- A typed witness can be requested by conjoining its two validation
equations inside the preceding judgment. -/
theorem AtLevel.of_projection {Q : Set (ℕ → α × ℕ)} (hQ : AtLevel (withNat a) n Q)
    (h : ∀ s, s ∈ P ↔ ∀ t : ℕ → ℕ, (fun i => (s i,t i)) ∉ Q) :
    AtLevel a (n + 1) P := by
  obtain ⟨e,he⟩ := hQ
  have test : Defines (n + 1) (fun z => Holds (n + 1) (app (comp e zipProgram) z)) :=
    ⟨_, fun _ => Iff.rfl⟩
  have valid := ((Defines.of_eq checkLeft checkRight).precomp tl).weaken
    (Nat.zero_le (n + 1))
  obtain ⟨f,hf⟩ := (valid.and test).exclude
  refine ⟨f,fun s x hx => ?_⟩
  rw [h, ← hf]
  simp only [tl_pair, check_iff, comp_apply]
  constructor
  · rintro no y ⟨⟨t,hy⟩, hit⟩
    exact no t ((he _ _ (zip_at hx hy)).mpr hit)
  intro no t hit
  have hy := names_table (fun i => embed (num i)) t
  exact no _ ⟨⟨t,hy⟩, (he _ _ (zip_at hx hy)).mp hit⟩

/-- Normalize the first coordinate before the quantifier. The second
coordinate names a sequence of finite behaviors with arbitrary join. -/
theorem AtLevel.projection (h : AtLevel a (n + 1) P) :
    ∃ Q : Set (ℕ → α × ℕ), AtLevel (withNat a) n Q ∧
      ∀ s, s ∈ P ↔ ∀ t : ℕ → ℕ, (fun i => (s i,t i)) ∉ Q := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,read,onto,decode⟩ := witness_decoder
  let norm := fun s => app G (table a s)
  let Q := {u : ℕ → α × ℕ | Holds (n + 1)
    (app (app e (norm fun i => (u i).1)) (read fun i => (u i).2))}
  let l := comp G (app B hd)
  let r := comp d (app B tl)
  refine ⟨Q, ⟨app (app S (comp e l)) r, fun u z hz => ?_⟩, fun s => ?_⟩
  · have eql : app l z = norm (fun i => (u i).1) := by
      unfold l norm
      rw [comp_apply, guard_eq]
      intro i
      change app (comp hd z) _ = _
      rw [comp_apply, hz i, withNat, hd_pair, names_table a _ i]
    have eqr : app r z = read (fun i => (u i).2) := by
      unfold r
      rw [comp_apply]
      apply decode
      intro i
      change app (comp tl z) _ = _
      rw [comp_apply, hz i, withNat, tl_pair]
    rw [subs_apply, comp_apply, eql, eqr]
    rfl
  have hs : Names a s (norm s) := fun i => (natGuard_num _ i).trans (names_table a s i)
  rw [he s _ hs, Holds]
  exact ⟨fun h t => h (read t), fun h y => by obtain ⟨t,rfl⟩ := onto y; exact h t⟩

theorem atLevel_iff [TopologicalSpace α] [DiscreteTopology α] [PolishSpace α]
    (ha : Separated a) (n : ℕ) (P : Set (ℕ → α)) : AtLevel a n P ↔ Universal n P := by
  induction n generalizing α with
  | zero => exact reflected_iff ha P
  | succ n ih =>
    rw [Universal]
    constructor
    · intro h
      obtain ⟨Q,hQ,h⟩ := h.projection
      exact ⟨Q,(ih ha.withNat Q).mp hQ,h⟩
    rintro ⟨Q,hQ,h⟩
    exact AtLevel.of_projection ((ih ha.withNat Q).mpr hQ) h

end Hstar.Observation.Completion.StreamOrder
