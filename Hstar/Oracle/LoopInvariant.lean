module

public import Hstar.Oracle.FiniteSemantics
public import Hstar.Oracle.LoopStream
import Hstar.Oracle.LoopAgreement
import Hstar.Oracle.LoopDomain

/-! # Validity of orbit invariants for arbitrary seed and step programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite LocalData Sequent DataTerms
open Shallow.Basis (concrete push_at hd_pair tl_pair)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "ev" => Finite.run (tags_valid h)
local notation "sat" => Finite.Sat (tags_valid h)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

theorem guard_at (x : Completion) :
    sat ((stream a).guard a) x ↔ ∃ i, Generation.run (value a.z) (value a.s) i = x := by
  change sat (Cell.eq (code (tags a) (stream a).observer) (code (tags a) (.app .c .identity))) x ↔ _
  rw [eq_at,run_code,run_code,value_app]
  exact observe_iff h x

theorem reader_at (z s : U) :
    ev ((stream a).reader a z s) = app (app (value (scan a.k)) (ev z)) (ev s) := by
  change ev ((B).ap ((B).ap (code (tags a) (scan a.k)) z) s) = _
  rw [run_ap,run_ap,run_code]

theorem call_at (u : U) (x e : Completion) :
    app (ev (call a u)) (pair x e) = app (app (ev u) e) x := by
  rw [call,run_sub,run_dot,run_tl,run_hd]
  change app (app (app S _) _) _ = _
  rw [subs_apply,comp_apply,hd_pair,tl_pair]

theorem invariant_valid : Invariant (stream a) a (Implies (tags_valid h)) := by
  intro p q z s u v t start next out e hp
  have visits (n : ℕ) : sat t (pair (Generation.run (ev z) (ev s) n) e) := by
    induction n with
    | zero =>
      have b := start e hp
      rw [pull_at,beginAt,Shallow.Basis.plug,run_push,run_ap,run_k,run_i,
        push_at,k_apply,identity_apply] at b
      rw [Generation.run,show t = (p.pull (B).tl).meet q from rfl,meet_at,pull_at,run_tl,tl_pair]
      exact ⟨hp,b⟩
    | succ n ih =>
      have b := next _ ih
      rw [pull_at,forward,run_push,run_dot,run_hd,run_tl,push_at,comp_apply,hd_pair,tl_pair] at b
      rw [Generation.run,show t = (p.pull (B).tl).meet q from rfl,meet_at,pull_at,run_tl,tl_pair]
      exact ⟨hp,b⟩
  have eqv : Agree (ev z) (ev s) (app (ev u) e) (app (ev v) e) := by
    intro n
    have j := out _ (visits n)
    rwa [eq_at,call_at,call_at] at j
  rw [eq_at]
  change app (ev ((B).dot ((stream a).reader a z s) u)) e =
    app (ev ((B).dot ((stream a).reader a z s) v)) e
  rw [run_dot,run_dot,reader_at h,comp_apply,comp_apply]
  exact eqv.stream _

end Loop

end Hstar.Observation.Completion.Reflection
