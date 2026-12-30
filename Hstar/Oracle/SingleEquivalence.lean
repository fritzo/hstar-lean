module

public import Hstar.Oracle.SingleSeed
public import Hstar.Oracle.ClassicalExchange
import Hstar.Oracle.ClassicalLogic
import Hstar.Oracle.ClassicalSwap

/-! # The new congruence seed preserves all closed unary interpretations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Sequent Shallow
open Delta (alphabet code Program red)
open Hstar.Algebra
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atom" => Shallow.Basis.atom B
local notation "sub" => Shallow.Basis.sub B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "L" => fst Program
local notation "D" => Sequent.snd Program
local notation "Y" => code Term.leastFixedPoint
local notation "G" => code seed

open Flat UnaryHorn
open Flat.Raw (Label assign relation)
variable {h : Unit → Program → Prop}
local notation "r" => relation h
local notation "deny" => Shallow.Basis.all B
local notation "F" => Flat.failure Program
local notation "pack" => Sequent.repack Program

def previous := Pairs.fixed :: Leibniz.compact

theorem forward (i : Closed rules h) : Closed previous h := by
  have d : Closed logic h := fun k m => i k (.tail _ m)
  intro c m ρ
  rcases List.mem_cons.mp m with rfl | m
  · exact fixed d (ρ 0) (ρ 1)
  rcases List.mem_cons.mp m with rfl | m
  · exact i _ (.head _) ρ
  exact base d c m ρ

variable (u : Closed previous h)
include u

theorem previous_base : Closed Leibniz.base h := fun c i => u c (.tail _ (.tail _ i))

theorem previous_pull (w z : Program) (j : h () z) : h () (comp z w) := by
  have b := previous_base u
  have known := Universal.Bound.known red.computes (Leibniz.seeds b)
  apply PointBasis.generate red.computes (R := fun x => h () (comp z x)) _ _ w
  · change h () (comp z I)
    rwa [(B).right]
  intro x y _ _
  exact Leibniz.fire b .pull (by decide) [z,x,y] ⟨j,
    Leibniz.fire b .meet (by decide) [deny F,atom x x,atom y y] ⟨known x,known y⟩⟩

theorem previous_congruent : Congruent r := by
  have m := Leibniz.logic (previous_base u)
  have t : Leibniz.Transport r := fun p => u _ (.tail _ (.head _)) (assign [p])
  let p := atom (sub (comp tl tl) hd) (comp (sub tl D) tl)
  have i := m.replace t p (m.test _ _)
  have j := m.pull i (conj (conj L D) I)
  unfold p at j
  simp only [keep,fst,Sequent.snd,(B).push_dot,(B).atom_dot,(B).distribute,
    (B).assoc,(B).hd_push,(B).tl_push,(B).right] at j
  exact m.trans (m.meet (m.test L D) (m.reflexive (m.test L D) (sub tl D))) j

theorem reverse : Closed rules h := by
  intro c m ρ
  rcases List.mem_cons.mp m with rfl | m
  · exact u _ (.tail _ (.head _)) ρ
  rcases List.mem_cons.mp m with rfl | m
  · exact fun _ => previous_congruent u
  rcases List.mem_cons.mp m with rfl | m
  · exact fun i => previous_pull u (ap (ρ 1) G) (ρ 0) i.1
  obtain ⟨l,j,rfl⟩ := List.mem_map.mp m
  by_cases e : l = .fixed
  · subst l
    exact u _ (.head _) ρ
  have k : l ∈ Leibniz.shared := by
    cases l <;> first | decide | exact (e rfl).elim | exact (show False from (by revert j; decide)).elim
  exact previous_base u _ (List.mem_map_of_mem k) ρ

omit u
theorem equivalence : Closed rules h ↔ Closed previous h := ⟨forward,reverse⟩

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    Raw.restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : rules.all (fun x => Raw.restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

theorem exchange (s : List Mixed.Rule) (p : Mixed.Fact) :
    Mixed.Derives (Mixed.present rules s) p ↔ Mixed.Derives (Mixed.present previous s) p := by
  apply Mixed.replace_core (fun _ i => (bounds i).2.2.1) _ (fun _ => equivalence)
  intro c i
  rcases List.mem_cons.mp i with rfl | i
  · rfl
  exact (Leibniz.bounds i).2.2.1

end Single

end Hstar.Observation.Completion.Reflection
