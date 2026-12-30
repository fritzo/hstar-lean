module

public import Hstar.Oracle.LoopDirectReplay
import Hstar.Oracle.LoopGround
public import Hstar.Oracle.LoopConversion
public import Hstar.Oracle.RankFoldSound
import Hstar.Oracle.LoopRanks

/-! # Direct clause proofs in the quotient by denotation

Substitution and positive facts commute with identification. In the
semantic quotient every accepted iterator is a Church numeral, so each
proof maps to one with canonical ranks.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Reflection.Finite (Alphabet Program)
namespace UnaryHorn
variable {a b : Alphabet} (f : Board.Unary.Hom a b)

private theorem read_map (σ : ℕ → Program a) (x : Expr ℕ) :
    f.run (read σ x) = read (f.run ∘ σ) x := by
  induction x with
  | var => rfl
  | const x => exact f.code x
  | app x y i j => rw [read,read,f.ap,i,j]

theorem Least.map {P : Type} {rules : List (Clause P)} {k : P} {x : Program a}
    (d : Least rules k x) : Least rules k (f.run x) := by
  intro holds c
  refine d (fun i y => holds i (f.run y)) ?_
  intro t mem σ h
  rw [read_map]
  refine c t mem (f.run ∘ σ) (List.Forall.imp ?_ h)
  rintro (⟨i,y⟩|⟨y,z⟩) u
  · rw [Premise.Holds,← read_map]
    exact u
  rw [Premise.Holds,← read_map,← read_map]
  exact congrArg f.run u

end UnaryHorn

namespace Loop.Direct
open RankFold (Count semantic semantic_valid identify semantic_computes)
open LocalData (tags tags_valid)
variable {a : Alphabet} (h : a.OrbitValid)

include h in
theorem reads_count {m : Program (tags (semantic a))}
    (u : (stream (semantic a)).accept (semantic a) m) : Count m := by
  have e : (identify (semantic_valid h)).run m = m := Quotient.inductionOn m fun _ => rfl
  exact e ▸ count_member (semantic_valid h) u

include h in
theorem semantic_reduction : Reduction (semantic a) := by
  let d := Ground.decoded h
  let e := Ground.reduction d
  let f := Finite.run (tags_valid (Ground.valid h d))
  exact {
    beta := fun p => LocalData.convert _ (.extra (congrArg f (e.beta p)))
    decode := LocalData.convert _ (.extra (congrArg f e.decode)) }

include h in
theorem semantic_iff (w : Term) (x : Program (tags (semantic a))) :
    let t := semantic a
    Has (stream t) t w x ↔ Proof (stream t) t w Count x :=
  exact_iff (semantic_reduction h).accepts (semantic_computes h) (tags_valid (semantic_valid h))
    (reads_count h) x

theorem image {w : Term} {x : Program (tags a)}
    (d : Has (stream a) a w x) :
    Proof (stream (semantic a)) (semantic a) w Count ((identify h).run x) :=
  (semantic_iff h w _).mp (UnaryHorn.Least.map (identify h) d)

theorem image_accept {w : Term} {x : Program (tags a)}
    (d : Has (stream a) a w x) :
    let t := semantic a
    Proof (stream t) t w ((stream t).accept t) ((identify h).run x) :=
  UnaryHorn.Least.map (identify h) d _ (closed (semantic_reduction h).accepts
    (semantic_computes h) (reads_count h) w)

end Loop.Direct
end Hstar.Observation.Completion.Reflection
