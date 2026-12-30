module

public import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteSemantics
public import Hstar.Oracle.SequentTerms
import Hstar.Oracle.CompactTerms

/-! # Executable rank-zero keys for strict complementation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Complement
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

/-- Both w and f take the same environment as argument. -/
def condition (e w f : Term) : Raw :=
  let g := selectorTerm ▹ e
  let t := Term.div ◆ e ◆ bin .s w (Term.b ▹ Term.div ◆ f)
  let u := g ◆ (Term.b ▹ Term.div) ◆ Term.join w f
  Raw.eq (Term.join t u) (Term.k ▹ (g ▹ Term.top))

theorem condition_at (h : a.Valid) (e w f : Term) (p : Completion) :
    Sat h (Raw.cell a (condition e w f)) p ↔
      check (value e) (app (value w) p) (app (value f) p) =
        app (guard (value e)) TOP := by
  have d (x : Completion) : app (value (Term.b ▹ Term.div)) x = comp DIV x := by
    rw [value_app]; rfl
  have sub (x y : Term) :
      app (value (bin .s x y)) p = app (app S (app (value x) p)) (app (value y) p) := by
    rw [bin,Merge.point_at,value_comp,comp_apply]; rfl
  simp only [condition,Raw.eq_eq,eq_at,run_code,join_at,value_comp,comp_apply,
    sub,d,Merge.value_div,check,bad]
  simp only [value_app,show value .k = K from rfl,k_apply,Merge.value_top]
  rfl

def request (e f : Term) := condition e first (f ◆ second)

theorem request_at (h : a.Valid) (e f : Term) (w p : Completion) :
    Sat h (Raw.cell a (request e f)) (pair w p) ↔
      check (value e) w (app (value f) p) = app (guard (value e)) TOP := by
  rw [request,condition_at,Merge.value_first,value_comp,comp_apply,Merge.value_second,
    hd_pair,tl_pair]

theorem witness (h : a.Valid) {D : Completion → Prop} {e : Term}
    (he : Enumerates D (value e)) (hs : Selectable D) (f : Term) (p : Completion) :
    ∃ w, Sat h (Raw.cell a (request e f)) (pair w p) := by
  obtain ⟨w,hw⟩ := exists_check he hs (app (value f) p)
  exact ⟨w,(request_at h _ _ _ _).mpr hw⟩

theorem discard (h : a.Valid) {D : Completion → Prop} {e : Term}
    (he : Enumerates D (value e)) (hs : Selectable D) (f : Term) (q : Raw)
    (d : Implies h (Raw.cell a (request e f)) (Raw.cell a (q.pull second))) :
    Implies h (Raw.cell a Raw.unit) (Raw.cell a q) := by
  intro p _
  obtain ⟨w,hw⟩ := witness h he hs f p
  have k := d _ hw
  rwa [Raw.pull_eq,pull_at,run_code,Merge.value_second,tl_pair] at k

end Hstar.Observation.Completion.Reflection.Complement
