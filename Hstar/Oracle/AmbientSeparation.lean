module

public import Hstar.Oracle.ProfileInjection
public import Hstar.Oracle.WorkCover
public import Hstar.Oracle.FlatWitness
import Hstar.Oracle.CompletedOrder

/-! # Separation by ambient formulas fails on the first power set

Given any finite membership formula for families of reals, a single
finite query on canonical real names defeats every possible family name.
The obstruction concerns ambient quantification over programs, even
when comprehension asks only about formulas in the unranked language.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Ambient

open DataTerms (value value_app value_comp)
open Flat
open Flat.Spell (atom deny neg imp)
open Formal (push first second)
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local infixr:60 " ◆ " => Term.comp

/-- Read a membership formula on the argument and the prospective name,
in that order. The parameter environment is left unchanged. -/
def swap := push (first ◆ second) (push first (second ◆ second))

theorem swap_at (y x e : Completion) :
    app (value swap) (pair y (pair x e)) = pair x (pair y e) := by
  simp only [swap,Finite.value_push,value_comp,first_value,second_value,
    push_at,comp_apply,hd_pair,tl_pair]

/-- Reject a member whose name has exactly this code. -/
def diagonal (c m : Term) :=
  deny (push (atom (c ◆ first) (first ◆ second)) (m ◆ swap))

variable {c d m : Term}

theorem form_diagonal (c : Term) (hm : Form (value m)) :
    Form (value (diagonal c m)) := by
  rw [diagonal,deny_value,Finite.value_push,atom_value,dot_value m]
  exact ((Form.atom _ _).push (hm.pull _)).all

theorem diagonal_at (hc : Function.Injective (app (value c))) (hm : Form (value m))
    (y e : Completion) :
    Flat.Holds (value (diagonal c m)) (pair (app (value c) y) e) ↔
      ¬ Flat.Holds (value m) (pair (app (value c) y) (pair y e)) := by
  have i := form_diagonal c hm
  rw [diagonal,deny_value] at i ⊢
  rw [holds_all i]
  simp only [Finite.value_push,holds_push,atom_value,holds_atom,value_comp c,first_value,
    second_value,value_comp first,comp_apply,hd_pair,tl_pair,dot_value m,holds_dot,swap_at,
    hc.eq_iff]
  exact ⟨fun h t => h y ⟨rfl,t⟩,fun h u ⟨e,t⟩ => h (e ▸ t)⟩

/-- Agreement between one decoded family and one query with shared parameters. -/
def Named (d m q : Term) (e : Completion) :=
  ∃ y, ∀ x, Flat.Holds (value d) x →
    (Flat.Holds (value m) (pair x (pair y e)) ↔ Flat.Holds (value q) (pair x e))

theorem no_name (hc : Function.Injective (app (value c)))
    (hd : ∀ y, Flat.Holds (value d) (app (value c) y)) (hm : Form (value m))
    (e : Completion) :
    ¬ Named d m (diagonal c m) e := by
  rintro ⟨y,h⟩
  exact iff_not_self ((h _ (hd y)).trans (diagonal_at hc hm y e))

def reals := atom ProfileInjection.normalize Term.identity

theorem real_iff (x : Completion) :
    Flat.Holds (value reals) x ↔ ∃ X, Kernel.reprSet X = x := by
  rw [reals,atom_value,holds_atom,ProfileInjection.normalize_value]
  change app Kernel.project x = app (Completion.embed (Algebra.denote Term.identity)) x ↔ _
  rw [identity_apply,Kernel.fixed]

theorem missed (hm : Form (value m)) (e : Completion) :
    ¬ Named reals m (diagonal ProfileInjection.code m) e :=
  no_name ProfileInjection.injective
    (fun y => (real_iff _).mpr ((Kernel.fixed _).mp (ProfileInjection.canonical y))) hm e

/-- The natural attempted extension of comprehension to a domain `d`
with membership `m`. Only the query varies in the rule. -/
def agreement (d m q : Term) :=
  let t := q ◆ push first (second ◆ second)
  every (imp (d ◆ first) (push (imp m t) (imp t m)))

theorem agreement_value (d m q : Term) :
    value (agreement d m q) = Semantic.matchesOn (value d) (value m) (value q) := by
  simp only [agreement,every,imp,deny_value,neg_value,Finite.value_push,dot_value,first_value,
    second_value,Semantic.matchesOn,Semantic.imp,Semantic.both,Semantic.neg,Shallow.Basis.lift]

def separation (d m : Term) : Bundle :=
  [one fun q => ⟨[formed q],Cover.hit (agreement d m q)⟩]

theorem separation_iff (hd : Form (value d)) (hm : Form (value m)) :
    Certified (separation d m) ↔ ∀ q, Form (value q) → ∀ e, Named d m q e := by
  have clause (q : Term) (hq : Form (value q)) :
      (Cover.hit (agreement d m q)).True ↔ ∀ e, Named d m q e := by
    rw [Cover.read,agreement_value,Cover.property]
    refine (and_iff_right (Semantic.form_matches hd hm hq).all).trans ?_
    exact forall_congr' fun e => exists_congr fun y => Semantic.holds_matches hd hm hq y e
  constructor
  · intro h q hq
    exact (clause q hq).mp (h _ (.head _) (fun _ => q) hq)
  intro h
  exact certified_cons (fun σ i => (clause _ i).mpr (h (σ 0) i)) nil

theorem no_separation (hm : Form (value m)) :
    ¬ Certified (separation reals m) := by
  have hr : Form (value reals) := by rw [reals,atom_value]; exact .atom _ _
  intro h
  exact missed hm (value m) ((separation_iff hr hm).mp h _ (form_diagonal _ hm) _)

end Hstar.Observation.Completion.Reflection.Work.Ambient
