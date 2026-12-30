module

public import Hstar.Oracle.FoldPairTransfer
import Hstar.Oracle.LocalJoinClosed
import Hstar.Oracle.AnnihilatorClosed
import Hstar.Oracle.ShortExchange

/-! # Both readings are sound and support equality feedback
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace FoldPair
open Flat UnaryHorn Mixed
open Shallow.Basis (concrete)
open LocalData (evaluate evaluateDot)
open Flat.Exchange (reflect reflect_sound validOrbit meaning)
open Loop.Ground (conversion scott_decoder scott)
open Delta (alphabet Program)
open Power (Ctx Env)
local notation "ev" => evaluate validOrbit
local notation "pred" => fun (_ : Unit) z => meaning (ev z)
variable {Γ : Ctx} {b : Bool}

theorem project : unpair (pred) := by
  intro z i
  obtain ⟨x,y,e,j⟩ := i
  erw [Exchange.reads]
  unfold Flat.valid
  erw [evaluateDot,evaluateDot,eval_hd,eval_tl,e]
  change Flat.Seq (concrete.dot concrete.hd (concrete.push x y))
    (concrete.dot concrete.tl (concrete.push x y))
  rwa [concrete.hd_push,concrete.tl_push]

theorem restore_list {a : Clause Unit} {xs : Presentation}
    (i : Closed (xs ++ Leibniz.original a) (pred)) : Closed (xs ++ core b a) (pred) := by
  intro c k
  rcases List.mem_append.mp k with k | k
  · exact i _ (List.mem_append_left _ k)
  exact restore (fun _ j => i _ (List.mem_append_right _ j)) (fun _ => project) _ k

theorem write (xs : Presentation) (p : Mixed.Fact) :
    Derives (Leibniz.extend xs) p ↔ Derives (reflect :: lift (library xs)) p := by
  have e : Derives (Leibniz.extend xs) p ↔ Derives (present xs [reflect]) p := by
    apply permute
    intro c
    simp only [Leibniz.extend,present,List.mem_append,List.mem_cons,List.not_mem_nil]
    tauto
  refine e.trans ((write_as _ _ _).trans (permute ?_ p))
  intro c
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
  tauto

theorem sound {w : Completion → Prop} (v : Sound w reflect) {xs : Presentation}
    (u : xs.all small = true) (j : Closed xs (fun _ z => w (ev z)))
    {p : Mixed.Fact} (i : Derives (Leibniz.extend xs) p) : TrueIn w p := by
  apply ((write xs p).mp i).sound
  apply Models.cons _ v
  apply model_lift (a := LocalData.tags alphabet) ev (fun _ => rfl)
  · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
  · intro c k
    have d := List.all_eq_true.mp u c k
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at d
    exact d.1.2
  exact j

theorem localJoin_sound {p : Mixed.Fact} (i : Derives (localJoin b) p) : TrueIn meaning p := by
  apply sound reflect_sound (shape b).1 _ i
  exact restore_list (xs := []) (a := LocalJoin.collectRule) LocalJoin.closed

def zero (b : Bool) := Double.separation :: core b Annihilator.collectRule

theorem order (b : Bool) (p : Mixed.Fact) :
    Derives (vanish b) p ↔ Derives (Leibniz.extend (zero b)) p := by
  apply permute
  intro c
  simp only [vanish,zero,Leibniz.extend,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil]
  tauto

theorem vanish_sound {p : Mixed.Fact} (i : Derives (vanish b) p) : TrueIn meaning p := by
  apply sound reflect_sound (shape b).2.2.1 _ ((order b p).mp i)
  exact restore_list (xs := [Double.separation]) (a := Annihilator.collectRule) Annihilator.closed

theorem include_proof {xs : Presentation} {x : Term} (i : (library xs).Derives () x) :
    Derives (Leibniz.extend xs) (.holds x) :=
  (write _ _).mpr ((of_unary (l := library xs) i).weaken
    (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem localJoin_arithmetic (b : Bool) (p : Power.Source.Formula Γ) :
    let goal := Derives (localJoin b) (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun i => include_proof (xs := core b LocalJoin.collectRule)
      (transfer (b := b) LocalJoin.collectRule [] (LocalJoin.source i)),
    fun i => (Exchange.exactly p).mp (localJoin_sound i)⟩

theorem vanish_arithmetic (b : Bool) (p : Power.Source.Formula Γ) :
    let goal := Derives (vanish b) (.holds (Annihilator.Literal.target alphabet p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun i => (order b _).mpr (include_proof (xs := zero b)
      (transfer (b := b) Annihilator.collectRule [Double.separation] (Annihilator.source i))),
    fun i => (Annihilator.Feedback.exactly p).mp (vanish_sound i)⟩

end FoldPair

end Hstar.Observation.Completion.Reflection
