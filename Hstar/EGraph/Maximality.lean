module

public import Hstar.Constants
public import Hstar.EGraph.Atlas
import Hstar.Div

/-!
# Maximality of the full contextual order theory

A separating observation, followed by the closed divergence test, sends the
two sides of any false ordering to the greatest and least behaviors.
Consequently a theory extending the full contextual order cannot add a false
ordering without deriving every equation.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation

private theorem erase_ofTerm (t : Term) : (Code.ofTerm t).erase = t := by
  induction t <;> simp only [Code.ofTerm, Code.erase, *]

private theorem derives_erase_fill {F : Set (Term × Term)} {a b : Code}
    (c : Context) (h : Derives F a.erase b.erase) :
    Derives F (c.fill a).erase (c.fill b).erase := by
  induction c with
  | hole => exact h
  | appLeft _ x ih => exact .appMono ih (.refl x.erase)
  | appRight f _ ih => exact .appMono (.refl f.erase) ih

private theorem denote_div_erase (c : Code) :
    denoteTerm (.app .div c.erase) = Behavior.ofCode (.divApply c) := by
  rw [Behavior.divApply_eq]
  change Behavior.app (denoteTerm .div) (denoteTerm c.erase) = _
  have he : denoteTerm c.erase = Behavior.ofCode c :=
    (Behavior.denote_eq _).trans (Behavior.sound c.erase_equiv)
  rw [he]
  rfl

/-- With all true closed orderings available, deriving any false ordering
forces the specific collapse witness `J ≤ K`. -/
theorem Derives.j_le_k_of_false_order {F : Set (Term × Term)}
    (hbase : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives F a b)
    {u v : Term} (h : Derives F u v) (hfalse : ¬ denoteTerm u ≤ denoteTerm v) :
    Derives F .j .k := by
  classical
  have hless : ¬ Less (.ofTerm u) (.ofTerm v) := by
    change ¬ (Algebra.denote u : Behavior) ≤ Algebra.denote v at hfalse
    simpa only [Behavior.denote_eq, Behavior.ofCode_le] using hfalse
  simp only [Less, not_forall] at hless
  obtain ⟨c, hu, hv⟩ := hless
  let a := c.fill (.ofTerm u)
  let b := c.fill (.ofTerm v)
  have hcontext : Derives F a.erase b.erase :=
    derives_erase_fill c (by simpa only [erase_ofTerm] using h)
  have htop : denoteTerm (.app .div a.erase) = Top.top :=
    (denote_div_erase a).trans (Behavior.sound (div_equiv_top hu))
  have hbot : denoteTerm (.app .div b.erase) = Bot.bot :=
    (denote_div_erase b).trans (Behavior.sound (div_equiv_bot hv))
  have hleft : Derives F .j (.app .div a.erase) := hbase (by rw [htop]; exact le_top)
  have hright : Derives F (.app .div b.erase) .k := hbase (by rw [hbot]; exact bot_le)
  exact hleft.trans ((Derives.appMono (.refl .div) hcontext).trans hright)

/-- Every false closed equation added to the full contextual order theory
makes all closed terms derivably equal. -/
theorem DerivesEq.trivializes_of_false_equation {F : Set (Term × Term)}
    (hbase : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives F a b)
    {u v : Term} (h : DerivesEq F u v) (hfalse : denoteTerm u ≠ denoteTerm v)
    (a b : Term) : DerivesEq F a b := by
  by_cases huv : denoteTerm u ≤ denoteTerm v
  · exact (h.2.j_le_k_of_false_order hbase
      (fun hvu => hfalse (le_antisymm huv hvu))).trivializes_of_j_le_k a b
  · exact (h.1.j_le_k_of_false_order hbase huv).trivializes_of_j_le_k a b

/-- The full contextual order is maximal among consistent closed
order theories. Consistency means that the least and greatest terms
remain distinct in the deductive closure. -/
theorem Derives.consistent_extension_iff {F : Set (Term × Term)}
    (hbase : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives F a b) :
    (¬ DerivesEq F .bottom .top) ↔ ∀ u v, Derives F u v ↔ denoteTerm u ≤ denoteTerm v := by
  constructor
  · intro hconsistent u v
    refine ⟨fun h => ?_, fun h => hbase h⟩
    by_contra hfalse
    exact hconsistent ((h.j_le_k_of_false_order hbase hfalse).trivializes_of_j_le_k _ _)
  · intro hsound hcollapse
    have hle := (hsound _ _).mp hcollapse.2
    have hnot : ¬ denoteTerm .top ≤ denoteTerm .bottom := by
      change ¬ (Algebra.denote .top : Behavior) ≤ Algebra.denote .bottom
      rw [Behavior.denote_top, Behavior.denote_bottom]
      exact fun h => Behavior.bot_ne_top (le_antisymm bot_le h)
    exact hnot hle

/-- Any two consistent extensions of the full closed contextual order
have a consistent union of their imported facts. -/
theorem Derives.consistent_union_of_extensions {F G : Set (Term × Term)}
    (hF : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives F a b)
    (hG : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives G a b)
    (hcF : ¬ DerivesEq F .bottom .top) (hcG : ¬ DerivesEq G .bottom .top) :
    ¬ DerivesEq (F ∪ G) .bottom .top := by
  have hfull : ∀ {a b : Term}, denoteTerm a ≤ denoteTerm b → Derives (F ∪ G) a b :=
    fun h => (hF h).mono fun _ hp => Or.inl hp
  apply (Derives.consistent_extension_iff hfull).mpr
  intro a b
  refine ⟨fun h => h.sound ?_, fun h => hfull h⟩
  rintro ⟨u, v⟩ (hp | hp)
  · exact ((Derives.consistent_extension_iff hF).mp hcF u v).mp (.base hp)
  · exact ((Derives.consistent_extension_iff hG).mp hcG u v).mp (.base hp)

end Hstar.EGraph
