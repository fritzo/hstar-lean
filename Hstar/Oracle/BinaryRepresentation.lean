module

public import Hstar.Oracle.BinaryRead
import Hstar.Oracle.BinaryConcat
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Languages acting on arbitrary continuations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
open scoped Algebra
open Work
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "P" => Term.pair
local notation "Z" => Term.bottom
local notation "T" => Term.top
variable {A : Type} [CombinatoryAlgebra A] {u v : List Bool}
local notation "V(" t ")" => (Algebra.denote t : A)
open DataTerms (value value_app value_comp)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {L M : Set (List Bool)}
variable {x y : Completion}

def Realizes (x : Completion) (L : Set (List Bool)) :=
  ∀ t v, Accept (comp x t) v ↔ ∃ u ∈ L, ∃ w, v = u ++ w ∧ Accept t w

def times (L M : Set (List Bool)) := {v | ∃ u ∈ L, ∃ w, v = u ++ w ∧ w ∈ M}

theorem canonical (L : Set (List Bool)) : Realizes (language L) L := action L

theorem Realizes.word (u : List Bool) : Realizes (value (code u)) {u} := by
  intro t v
  simp [word_before]

theorem Realizes.times_closed (i : Realizes x L) (j : Realizes y M) :
    Realizes (comp x y) (times L M) := by
  intro t v
  have e : comp (comp x y) t = comp x (comp y t) := by
    apply ext_app; intro a
    simp only [comp_apply]
  rw [e,i]
  constructor
  · rintro ⟨u,h,w,rfl,k⟩
    obtain ⟨p,l,q,rfl,a⟩ := (j _ _).mp k
    exact ⟨u ++ p,⟨u,h,p,rfl,l⟩,q,(List.append_assoc ..).symm,a⟩
  rintro ⟨_,⟨u,h,p,rfl,l⟩,q,rfl,a⟩
  exact ⟨u,h,p ++ q,List.append_assoc ..,(j _ _).mpr ⟨p,l,q,rfl,a⟩⟩

theorem Realizes.sup {ι : Type} {f : ι → Completion} {D : ι → Set (List Bool)}
    (h : ∀ i, Realizes (f i) (D i)) :
    Realizes (⨆ i, f i) (⋃ i, D i) := by
  intro t v
  rw [compose_sup,accepts_sup]
  constructor
  · rintro ⟨i,k⟩
    obtain ⟨u,l,a⟩ := (h i _ _).mp k
    exact ⟨u,Set.mem_iUnion.mpr ⟨i,l⟩,a⟩
  rintro ⟨u,l,a⟩
  obtain ⟨i,b⟩ := Set.mem_iUnion.mp l
  exact ⟨i,(h i _ _).mpr ⟨u,b,a⟩⟩

theorem Realizes.read (i : Realizes x L) : Accept x u ↔ u ∈ L := by
  have e : comp x (value (code [])) = x := by
    apply ext_app; intro a
    rw [comp_apply]
    exact congrArg (app x) (identity_apply _)
  have m (w : List Bool) : Accept (value (code [])) w ↔ w = [] := by
    unfold Accept
    rw [test_one]
    split
    · rename_i h
      exact iff_of_true (fun e => Behavior.bot_ne_top (embedding.injective e.symm)) h.symm
    rename_i h
    exact iff_of_false (fun e => e rfl) (Ne.symm h)
  simpa [e,m] using i (value (code [])) u

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
