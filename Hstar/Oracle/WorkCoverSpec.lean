module

public import Hstar.Oracle.WorkCover
import Hstar.Oracle.WorkAvailable
public import Hstar.Oracle.WorkNames

/-! # The request for an annihilator is an instance of general existential reasoning
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Cover
open Shallow.Basis (hd_pair tl_pair push_at)

open Seeded.Clauses (dot sub put)
open Delta (code)
local notation "E" => Expr ℕ

def law : E :=
  let h := Expr.const Formal.first
  let t := Expr.const Formal.second
  let x := dot h t
  let y := dot (.var 0) (put h (dot (dot t t) t))
  let all (p : E) := Raw.deny (Raw.neg p)
  let z := Raw.atom (sub x h) (.app (.const .k) (.const .bottom))
  let p := all (Raw.imp y z)
  all (put (Raw.imp z p) (Raw.imp p z))

def spec := Alias.name1 law

theorem split (q : Term) :
    code (Alias.request ▹ q) = code (key ▹ (spec ▹ q)) := by
  have e : code (spec ▹ q) = code (law.eval fun _ => q) :=
    Alias.convert false law (fun _ => q)
  have t : code (Alias.request ▹ q) = code (push (deny (law.eval fun _ => q)) absurd) :=
    Alias.convert false Annihilator.collectRule.output (fun _ => q)
  refine t.trans ?_
  refine Eq.trans (expand _).symm ?_
  exact congrArg (Reflection.Finite.ap (code key)) e.symm

def factor : Bundle :=
  [one fun q => ⟨[],.eq (Alias.request ▹ q) (key ▹ (spec ▹ q))⟩]

theorem factor_admissible : Admits factor := by
  intro s b d c m σ _
  obtain rfl := List.mem_singleton.mp m
  exact equations d (split (σ 0))

theorem request (q : Term) (i : (formed q).True) : (hit (spec ▹ q)).True := by
  have e : v(Alias.request ▹ q) = v(key ▹ (spec ▹ q)) :=
    (equations (List.Subset.refl (core false)) (split q)).sound (core_certified false)
  change meaning v(key ▹ (spec ▹ q))
  rw [← e]
  exact Alias.requests_ok _ (.head _) (fun _ => q) i

def collect : Bundle := [one fun q => ⟨[formed q],hit (spec ▹ q)⟩]

theorem collect_ok : Certified collect :=
  certified_cons (fun σ => request (σ 0)) nil

end Cover

end Hstar.Observation.Completion.Reflection.Work
