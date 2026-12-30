module

public import Hstar.Oracle.SequentTerms
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteMeaning
import Hstar.Oracle.FiniteSemantics

/-! # Exact agreement one level above a ranked query
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Agreement
open Generation DataTerms Shallow
open Shallow.Basis (concrete hd_pair tl_pair)
open Reflection.Finite Spelling
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
variable {a : Alphabet}
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

/-- Universal rejection adds one level. -/
def reject (p : Raw) : Raw := ⟨p.rank + 1,unc ▹ p.body⟩

def nonzero (x m : Term) :=
  Raw.eq (Term.div ◆ pointwise m x) (Term.k ▹ Term.top)

def live (d q : Raw) :=
  let u := first ◆ second
  let e := second ◆ second
  reject (((d.pull first).meet (nonzero first u)).meet (q.pull (push first e)))

/-- Use the second component of the new challenge to attack a
promoted query. Its response has the original rank, even at zero. -/
def response (q : Raw) (t y : Term) : Raw :=
  ⟨q.rank,pointwise (Merge.promoteOne q.rank ◆ q.body ◆ t) y⟩

def dead (d q : Raw) :=
  let u := first ◆ second
  let e := second ◆ second
  let x := first ◆ first
  let y := second ◆ first
  reject (((d.pull x).meet (Raw.zeros x u)).meet (response q (push x e) y))

def tight (d q : Raw) := (live d q).meet (dead d q)

theorem rank (d q : Raw) : (tight d q).rank = max d.rank q.rank + 1 := by
  simp [tight,dead,live,Raw.meet,reject,Raw.pull,nonzero,Raw.eq,Raw.zeros,response]

variable (h : a.Valid)
local notation "A(" p ")" => Sat h (Raw.cell a p)

theorem reject_at (p : Raw) (e : Completion) :
    A(reject p) e ↔ ∀ t, ¬ A(p) (pair t e) := by
  simp only [Sat,Raw.cell,reject,run_code,holds_step,value_app,unc_at]

theorem nonzero_at (x m : Term) (e : Completion) :
    A(nonzero x m) e ↔ app (app (value m) e) (app (value x) e) ≠ BOT := by
  rw [nonzero,Raw.eq_eq,eq_at,run_code,run_code,value_comp,comp_apply,Merge.point_at,
    Merge.value_div,value_app,Merge.value_top,show value .k = K from rfl,k_apply,Complement.div_top]

theorem live_at (d q : Raw) (e : Completion) :
    A(live d q) e ↔ ∀ x, A(d) x →
      A(q) (pair x (app tl e)) → app (app hd e) x = BOT := by
  rw [live,reject_at]
  simp only [Raw.meet_eq,meet_at,Raw.pull_eq,pull_at,nonzero_at,run_code,
    Merge.pair_at,value_comp,comp_apply,Merge.value_first,Merge.value_second,hd_pair,tl_pair]
  grind

theorem response_at (q : Raw) (e : Completion) :
    (∀ y, ¬ Holds q.rank
      (app (app (value (Merge.promoteOne q.rank)) (app (value q.body) e)) y)) ↔
      A(q) e := by
  rw [← holds_step,Merge.promoteOne_at]
  rfl

theorem dead_at (d q : Raw) (e : Completion) :
    A(dead d q) e ↔ ∀ x, A(d) x →
      app (app hd e) x = BOT → A(q) (pair x (app tl e)) := by
  rw [dead,reject_at]
  simp only [Raw.meet_eq,meet_at,Raw.pull_eq,pull_at,Raw.zeros_eq,zeros_at,run_code,
    value_comp,comp_apply,Merge.value_first,Merge.value_second,hd_pair,tl_pair]
  have r (t : Completion) : A(response q (push (first ◆ first) (second ◆ second))
      (second ◆ first)) (pair t e) ↔ Holds q.rank (app (app (value (Merge.promoteOne q.rank))
        (app (value q.body) (pair (app hd t) (app tl e)))) (app tl t)) := by
    simp only [response,Sat,Raw.cell,run_code,Merge.point_at,value_comp,comp_apply,Merge.pair_at,
      Merge.value_first,Merge.value_second,hd_pair,tl_pair]
  simp only [r]
  constructor
  · intro b x dx z
    apply (response_at h q _).mp
    intro y
    have l := b (pair x y)
    rw [hd_pair,tl_pair] at l
    exact fun a => l ⟨⟨dx,z⟩,a⟩
  rintro b t ⟨⟨dx,z⟩,m⟩
  exact (response_at h q _).mpr (b _ dx z) _ m

theorem tight_at (d q : Raw) (e : Completion) :
    A(tight d q) e ↔ ∀ x, A(d) x →
      (app (app hd e) x = BOT ↔ A(q) (pair x (app tl e))) := by
  rw [tight,Raw.meet_eq,meet_at,live_at,dead_at]
  exact ⟨fun ⟨l,r⟩ x b => ⟨r x b,l x b⟩,
    fun k => ⟨fun x b => (k x b).mpr,fun x b => (k x b).mp⟩⟩

end Hstar.Observation.Completion.Reflection.Agreement
