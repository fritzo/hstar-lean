module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteMeaning
public import Hstar.Oracle.LocalSyntax
import Hstar.Oracle.LocalModel

/-! # Observations of finite expressions on a guarded orbit
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow DataTerms Reflection.Finite Sequent
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)

variable {a : Alphabet} (h : a.OrbitValid)
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "Q" => Cell (Syntax a)
local notation "D" => domain a
local notation "Z" => value a.z
local notation "N" => value a.s
local notation "ev" => Finite.run (tags_valid h)
local notation "sat" => Finite.Sat (tags_valid h)

local notation "G" => Enumerated.language Z N (Splits.fold (value a.k))
local notation "L" => language D

def evaluate (x : U) := ev x
def Truth (p : Q) (e : Completion) := sat p e

theorem evaluateDot (x y : U) :
    evaluate h ((B).dot x y) = comp (evaluate h x) (evaluate h y) := run_dot (tags_valid h) x y

theorem evaluateBin (f x y : U) :
    evaluate h ((B).bin f x y) = concrete.bin (evaluate h f) (evaluate h x) (evaluate h y) :=
  run_bin (tags_valid h) f x y

theorem evaluateAdd : evaluate h (B).add = (G).add := by
  change ev (code (tags a) (a.fold ▹ Term.identity ▹ (Term.k ◆ a.s))) = _
  simp only [run_code,value_app,value_comp,value_fold]
  rfl

theorem evaluateMul : evaluate h (B).mul = (G).mul := by
  let t := a.fold ▹ Term.identity ▹ (Term.k ◆ a.s)
  change ev (code (tags a) (a.fold ▹ (Term.k ▹ a.z) ▹ t)) = _
  simp only [run_code,t,value_app,value_comp,value_fold]
  rfl

open Power (Ctx Base Pred)
variable {Γ : Ctx}

theorem evaluateProj {s : Base} (j : Power.Var Γ s) : evaluate h (proj B j) = proj G j := by
  induction j with
  | here => exact run_hd (tags_valid h)
  | there _ ih =>
    rw [proj,proj,evaluateDot,ih,show evaluate h (B).tl = tl from run_tl (tags_valid h)]
    rfl

theorem evaluateTerm : (x : Power.Term Γ .num) → evaluate h (transNum B x) = transNum G x
  | .var _ => by rw [transNum,transNum,evaluateProj]
  | .zero => by
    rw [transNum,transNum]
    exact value_app .k a.z
  | .succ x => by rw [transNum,transNum,Basis.succT,evaluateDot,evaluateTerm x]; rfl
  | .add x y => by
    rw [transNum,transNum,Basis.addT,evaluateBin,evaluateAdd,evaluateTerm x,evaluateTerm y]
    rfl
  | .mul x y => by
    rw [transNum,transNum,Basis.mulT,evaluateBin,evaluateMul,evaluateTerm x,evaluateTerm y]
    rfl

theorem eqTruth (x y : U) (e : Completion) :
    Truth h (Cell.eq x y) e ↔ app (evaluate h x) e = app (evaluate h y) e :=
  eq_at (tags_valid h) x y e

theorem memTruth (x p : U) (e : Completion) :
    Truth h ((L).mem x p) e ↔ app (app (evaluate h p) e) (app (evaluate h x) e) = BOT :=
  zeros_at (tags_valid h) x p e

theorem plugTruth (p : Q) (x : U) (e : Completion) :
    Truth h (p.pull ((B).plug x)) e ↔ Truth h p (pair (app (evaluate h x) e) e) := by
  let x' : Program (tags a) := x
  have t := pull_at (tags_valid h) p ((Sequent.basis (Program (tags a))).push x'
    (Sequent.basis (Program (tags a))).i) e
  rw [run_push,run_i,push_at,identity_apply] at t
  exact t

theorem meetTruth (p q : Q) (e : Completion) :
    Truth h (p.meet q) e ↔ Truth h p e ∧ Truth h q e := meet_at (tags_valid h) p q e

theorem arrowTruth (p q : Q) (e : Completion) :
    Truth h (arrow p q) e ↔ (Truth h p e → Truth h q e) := arrow_at (tags_valid h) p q e

theorem dataTruth (p : Q) (e : Completion) :
    Truth h (bound D p) e ↔ ∀ n, Truth h p (pair (Generation.run Z N n) e) := by
  have b := bound_at (tags_valid h) (guardQ a) p e
  simp only [domain_at h] at b
  refine ⟨fun u n => b.mp u _ ⟨n,rfl⟩,fun u => b.mpr ?_⟩
  rintro _ ⟨n,rfl⟩
  exact u n

theorem setTruth (p : Q) (e : Completion) :
    Truth h (bound (trivialQ U) p) e ↔ ∀ x, Truth h p (pair x e) := by
  have b := bound_at (tags_valid h) (trivialQ (Program (tags a))) p e
  simp only [unit_at,true_implies] at b
  exact b

end Hstar.Observation.Completion.Reflection.LocalData
