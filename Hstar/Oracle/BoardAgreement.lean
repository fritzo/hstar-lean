module

public import Hstar.Oracle.AgreementTests

/-! # Building exact agreement with one rise and two blends
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)
open Formal (first second pointwise push)
open Spelling (Raw)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

def liveTest (a : Alphabet) :=
  let u := first ◆ second
  ((Raw.dataAt a .fold).pull first).meet (Agreement.nonzero first u)

def deadTest (a : Alphabet) :=
  let u := first ◆ second
  let x := first ◆ first
  ((Raw.dataAt a .fold).pull x).meet (Raw.zeros x u)

/-- The three operation variables are promotion, conjunction with
an equation, and conjunction at the next level. -/
def assemble (q f g k : U) :=
  let x := first ◆ first
  let e := second ◆ second
  let y := second ◆ first
  let u := dot q (code a (push first e))
  let v := sub (dot f (dot q (code a (push x e)))) (code a y)
  (B).bin k (ap (code a unc) ((B).bin g (code a (liveTest a).body) u))
    (ap (code a unc) ((B).bin g (code a (deadTest a).body) v))

def Tight (q t : Entry a) :=
  let m := q.index
  let n := mark m
  ∃ f g k, Rise m f ∧ Blend (tuple (origin a) m) (tuple m g) ∧
    Blend (tuple n n) (tuple n k) ∧ t = ⟨n,assemble q.body f g k⟩

def small (a : Alphabet) (q : Raw) := Agreement.tight (Raw.dataAt a .fold) q

theorem assembled (a : Alphabet) (q : Raw) :
    send (Raw.cell a (small a q)) =
      ⟨stage a (q.rank+1),assemble (code a q.body) (code a (Merge.promoteOne q.rank))
        (code a (Merge.merge 0 q.rank)) (code a (Merge.merge (q.rank+1) (q.rank+1)))⟩ := by
  simp only [small,Agreement.tight,Agreement.live,Agreement.dead,Agreement.response,
    Agreement.reject,Raw.cell,Raw.meet,Raw.pull,Raw.zeros,Agreement.nonzero,
    Raw.eq,Raw.dataAt,Nat.zero_max,max_self]
  rfl

theorem tight (a : Alphabet) (q : Raw) :
    Tight (send (Raw.cell a q)) (send (Raw.cell a (small a q))) := by
  rw [assembled]
  refine ⟨_,_,_,rise a q.rank,?_,?_,rfl⟩
  · have b := blend a 0 q.rank
    rw [result,Nat.zero_max] at b
    exact b
  have b := blend a (q.rank+1) (q.rank+1)
  rw [result,max_self] at b
  exact b

theorem tight_iff (h : a.Valid) (q : Raw) (t : Entry a) :
    Tight (send (Raw.cell a q)) t ↔ t = send (Raw.cell a (small a q)) := by
  refine ⟨?_,fun b => b.symm ▸ tight a q⟩
  rintro ⟨f,g,k,b,c,d,rfl⟩
  obtain ⟨n,hn,rfl⟩ := b.read
  obtain rfl : q.rank = n := stage_injective h hn
  have u := (blend_iff h 0 q.rank _).mp c
  have v := (blend_iff h (q.rank+1) (q.rank+1) _).mp d
  rw [result,Nat.zero_max,tuple_eq] at u
  rw [result,max_self,tuple_eq] at v
  rw [assembled,u.2,v.2]
  rfl

theorem spelling (q : Q) : ∃ t : Raw, Raw.cell a t = q := by
  obtain ⟨n,f⟩ := q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep f
  exact ⟨⟨n,x⟩,rfl⟩

end Hstar.Observation.Completion.Reflection.Board
