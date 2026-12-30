module

import Hstar.Oracle.AnnihilatorReplay
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ShortExchange
import Hstar.Oracle.FlatExact
public import Hstar.Oracle.AnnihilatorClauses
public import Hstar.Oracle.MixedExchange
public import Hstar.Oracle.ShortBasis
public import Hstar.Oracle.ShortQuotient
public import Hstar.Oracle.TwinValidity
import Hstar.Oracle.TwinWitness

/-! # A model for all the literal rules except separation, including equality export
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Sequent Shallow
open Flat (evaluate_push evaluate_atom Raw.relation)
open Delta (alphabet code)
open Flat.Exchange (validOrbit)
open LocalData (evaluate evaluateDot)
open Shallow.Basis (concrete)
open Loop.Ground (scott_decoder conversion equations)
open Mixed UnaryHorn
local notation "ev" => evaluate validOrbit
local notation "B" => Sequent.basis (LocalData.Syntax alphabet)
local notation "conj" => Shallow.Basis.push B
local notation "eqn" => Shallow.Basis.atom B
local notation "comp" => Shallow.Basis.dot B

def meaning (z : Completion) :=
  ∃ p q, z = concrete.push p q ∧ Seq p q

theorem push_iff (p q : Completion) : meaning (concrete.push p q) ↔ Seq p q := by
  refine ⟨?_,fun i => ⟨_,_,rfl,i⟩⟩
  rintro ⟨x,y,e,i⟩
  have a := congrArg (concrete.dot concrete.hd) e
  have b := congrArg (concrete.dot concrete.tl) e
  rw [concrete.hd_push,concrete.hd_push] at a
  rw [concrete.tl_push,concrete.tl_push] at b
  rwa [a,b]

theorem reads : Flat.Raw.relation (a := alphabet) (fun _ z => meaning (ev z)) =
    Twin.valid validOrbit := by
  funext p q
  apply propext
  change meaning (ev (conj p q)) ↔ Seq (ev p) (ev q)
  rw [evaluate_push,push_iff]


local notation "h" => fun (_ : Unit) z => meaning (ev z)

theorem pull_sound (x y : Delta.Program) (i : meaning (ev x)) :
    meaning (ev (comp x y)) := by
  obtain ⟨p,q,e,j⟩ := i
  rw [evaluateDot,e]
  change meaning (concrete.dot (concrete.push p q) (ev y))
  rw [concrete.push_dot]
  exact ⟨_,_,rfl,j.pull _⟩

def core := Flat.Rejection.labels.map Flat.Annihilator.rule
def theory : Library Unit := ⟨equations [],core⟩
def rules := Flat.Exchange.reflect :: lift theory
def shared := Flat.Exchange.reflect :: (Mixed.base ++ core.map plain)
def short := given Audit.Short.law ++ shared

theorem closed : Closed core (a := LocalData.tags alphabet) (h) := by
  have m : Flat.Rules (Flat.Raw.relation (a := alphabet) (h)) := by
    rw [reads]
    exact sound_rules validOrbit
  have p : FixRespect.Plain B (Flat.Raw.relation (a := alphabet) (h))
      (code .leastFixedPoint) := by
    rw [reads]
    exact sound_fixed validOrbit
  intro c i ρ
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp i
  by_cases b : l = .collect
  · subst l
    change Flat.Annihilator.collectRule.Step (h) ρ
    rw [Flat.Annihilator.step,reads]
    exact sets validOrbit (ρ 0)
  rw [Flat.Annihilator.same b]
  by_cases e : l = .elim
  · subst l
    exact fun j => (m.fresh _ (ρ 0)).mp (m.form j)
  rw [Flat.Rejection.same e]
  by_cases a : l = .pull
  · subst l
    exact fun j => pull_sound (ρ 0) (PointBasis.fork (ρ 1) (ρ 2)) j.1
  by_cases f : l = .fixed
  · subst l
    exact Flat.Pairs.of_plain p (ρ 0) (ρ 1)
  rw [Flat.Pairs.same a f,Flat.Uniform.same b]
  exact (Flat.Raw.shared_iff _ _).mpr ⟨m,p⟩ l b ρ

theorem reflect_sound : Sound meaning Flat.Exchange.reflect := by
  intro σ hs
  have j := hs _ (List.Mem.head _)
  let t := code (Term.app .k .bottom)
  change meaning (ev (conj (eqn t t) (eqn (code (σ 0)) (code (σ 1))))) at j
  rw [evaluate_push,push_iff,evaluate_atom,evaluate_atom] at j
  change ev (code (σ 0)) = ev (code (σ 1))
  apply ext_app
  intro e
  exact congrFun ((holds_atom _ _ _).mp
    (j.apply ((holds_atom _ _ (fun _ => e)).mpr rfl))) false

theorem model : Models meaning rules := by
  refine Models.cons ?_ reflect_sound
  apply model_lift (a := LocalData.tags alphabet) ev (fun _ => rfl)
  · exact fun _ _ t => (conversion scott_decoder _ _).mpr t
  · exact fun _ t => (Flat.Annihilator.bounds (.tail _ t)).2.2.1
  exact closed

theorem rearrange (p : Fact) :
    Derives (given Audit.Basis.law ++ shared) p ↔ Derives rules p := by
  apply permute
  intro c
  change c ∈ given Audit.Basis.law ++ shared ↔
    c ∈ Flat.Exchange.reflect :: ((Mixed.base ++ given Audit.Basis.law) ++ core.map plain)
  simp only [shared,List.mem_append,List.mem_cons]
  tauto

theorem sound {p : Fact} (i : Derives short p) : TrueIn meaning p := by
  have j : Mixed.base ⊆ shared := fun _ a => .tail _ (List.mem_append_left _ a)
  exact ((rearrange p).mp ((Mixed.swap j p).mp i)).sound model

end Twin

end Hstar.Observation.Completion.Reflection
