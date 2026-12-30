module

public import Hstar.Oracle.LoopConversion
public import Hstar.Oracle.LoopProof
public import Hstar.Oracle.RankFoldSound
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.LoopInvariant

/-! # Certifying all finite ranks with the stream observer
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra RankFold
open Audit (act compose)
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
open Feedback (boxTerm)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}

namespace Reduction
variable (e : Reduction a)
local notation "Z" => Program (tags a)
local notation "v(" t ")" => (@Algebra.denote Z e.computes.model t)

theorem certifies (n : ℕ) :
    v((stream a).observer ▹ datum a n) = v(boxTerm ▹ datum a n) ∧
    v(reader a ▹ datum a n) = v(number n) := by
  let _ := e.computes.model
  have hd : v(a.k ▹ a.z) = v(.k) := by
    rw [e.computes.run,e.computes.run]
    exact e.seed
  have obs : v((stream a).observer) = v(branch a ◆ a.k) := by
    rw [e.computes.run,e.computes.run]
    exact e.beta (observer a)
  induction n with
  | zero =>
    have f : v(branch a ▹ .k) = v(boxTerm ▹ a.z) := by
      rw [e.computes.run,e.computes.run]
      exact e.beta (first a)
    rw [datum,act,obs,compose,← act,hd,← act,f,act (reader a),RankFold.unfold,hd,Algebra.k_apply]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    let x := datum a n
    have eval (f : Term) : v(tape a ▹ f) ⬝ v(x) = v(f) ⬝ v(x) := by
      have d := congrArg (fun m => m ⬝ v(f)) ih.1
      rw [stream,boxTerm,act,act,act,act,Algebra.c_apply,Algebra.c_apply,Algebra.identity_apply] at d
      exact d
    have tail : v(tape a ▹ (a.k ◆ a.s)) = v(tape a ▹ Term.inr) := by
      rw [e.computes.run,e.computes.run]
      exact e.decode
    have nextEq : v(a.k ▹ datum a (n+1)) = v(Term.inr ▹ datum a n) := by
      have j := (eval (a.k ◆ a.s)).symm.trans ((congrArg (· ⬝ v(x)) tail).trans (eval Term.inr))
      rw [compose] at j
      exact j
    have l : v(branch a ◆ Term.inr) = v(post a ◆ (stream a).observer) := by
      rw [e.computes.run,e.computes.run]
      exact e.beta (later a)
    have u : v(post a ◆ boxTerm) = v(boxTerm ◆ a.s) := by
      rw [e.computes.run,e.computes.run]
      exact e.beta (advance a)
    constructor
    · rw [act,obs,compose,← act,nextEq,act,← compose,l,compose,← act,ih.1,act boxTerm,
        ← compose,u,compose]
      rfl
    · rw [act,RankFold.unfold,nextEq,act,Audit.inj,Algebra.b_apply,Algebra.c_apply,
        compose,Algebra.k_apply]
      exact congrArg (fun w => v(next) ⬝ w) ih.2

include e in
theorem accepts {m : Program (tags a)} (u : Count m) : (stream a).accept a m := by
  obtain ⟨i,rfl⟩ := u.read
  have ⟨l,t⟩ := e.certifies i
  rw [e.computes.run,e.computes.run] at l t
  exact ⟨term a (datum a i),l,t.symm⟩

end Reduction

theorem count_member (h : a.OrbitValid) {m : Program (tags a)} (u : (stream a).accept a m) :
    Count ((identify h).run m) := by
  obtain ⟨x,e,rfl⟩ := u
  let v := LocalData.tags_valid h
  let y := Finite.run v x
  obtain ⟨i,k⟩ := (guard_at h y).mp (by
    apply (Finite.eq_at v (Finite.code (tags a) (stream a).observer)
      (Finite.code (tags a) boxTerm) y).mpr
    have l := congrArg (Finite.run v) e
    exact (Finite.run_ap v (Finite.code (tags a) (stream a).observer) x).symm.trans
      (l.trans (Finite.run_ap v (Finite.code (tags a) boxTerm) x)))
  have j := identifies h (k.symm.trans (datum_value a i).symm)
  change Count ((identify h).run (Finite.ap (Finite.code (tags a) (reader a)) x))
  rw [(identify h).ap,(identify h).code,j]
  have w : Finite.code (tags (semantic a)) (reader a ▹ datum a i) = numeral (tags (semantic a)) i :=
    LocalData.convert _ (.extra (congrArg (Finite.run (LocalData.tags_valid (Seeded.Ground.valid h))) (reads a i)))
  change Count (Finite.code (tags (semantic a)) (reader a ▹ datum a i))
  rw [w]
  exact count _ _

end Loop

end Hstar.Observation.Completion.Reflection
