module

public import Hstar.Oracle.FreshWitness
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.QueryAction
public import Hstar.Oracle.QueryLanguage
public import Hstar.Oracle.ScottCases
import Hstar.Oracle.RankedLanguage

/-! # A guarded proof language with one existence principle

Instantiating the proof compiler needs five substitution equations. The
guard is an arbitrary ranked query and need not present any specific data
until we ask for the constructor and induction rules.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow Generation
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Power (Base Ctx)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

def guardFor (d : Query) : Base → Query
  | .num => d
  | .sets => unit

def context (d : Query) : Ctx → Query
  | [] => unit
  | t :: Γ => ((guardFor d t).pull hd).meet ((context d Γ).pull tl)

variable (z s k : Completion) (d : Query)
local notation "B" => Enumerated.language z s (Splits.fold k)

def language : Language B Query where
  eq := Query.eq
  imp := arrow
  meet := Query.meet
  bind a := bound (guardFor d a)
  pull := Query.pull
  action := Query.pull_pull
  eq_pull := Query.eq_pull
  imp_pull := arrow_pull
  meet_pull := Query.meet_pull
  bind_pull a p t := bound_pull (guardFor d a) p t

local notation "L" => language z s k d

def zeros (x p : Completion) := Query.eq (app (app S p) x) BOT

def iffQuery (p q : Query) := (arrow p q).meet (arrow q p)

def agreement (d q : Query) :=
  bound d (iffQuery (zeros hd (comp hd tl)) (q.pull (concrete.lift tl)))

def Collection (r : Query → Query → Prop) (d : Query) :=
  ∀ q, Covers r (agreement d q)

theorem zeros_at (x p e : Completion) :
    (zeros x p).Accepts e ↔ app (app p e) (app x e) = BOT := by
  rw [zeros,Query.eq_at,subs_apply,bot_apply]

theorem agreement_at (q : Query) (p e : Completion) :
    (agreement d q).Accepts (pair p e) ↔
      ∀ x, d.Accepts x → (app p x = BOT ↔ q.Accepts (pair x e)) := by
  simp only [agreement,bound_at,iffQuery,Query.meet_at,arrow_at,zeros_at,Query.pull_at,
    Shallow.Basis.lift,show concrete.dot = comp from rfl,push_at,comp_apply,hd_pair,tl_pair,
    iff_iff_implies_and_implies]

theorem collection_iff :
    Collection Implies d ↔ ∀ q : Query, ∀ e, ∃ p, ∀ x, d.Accepts x →
      (app p x = BOT ↔ q.Accepts (pair x e)) := by
  simp only [Collection,covers_model,agreement_at]

theorem collection_model (h : Selectable d.Accepts) : Collection Implies d := by
  rw [collection_iff]
  intro q e
  exact hasKernels_iff.mpr h.isolated (fun x => q.Accepts (pair x e))

theorem absurd_eq : (L).absurd = fail := by
  change Query.eq (app K BOT) (app K TOP) = _
  rw [const_bot,const_top]
  rfl

theorem mem_eq (x p : Completion) : (L).mem x p = zeros x p := by
  change Query.eq _ (app K BOT) = _
  rw [const_bot]
  rfl

theorem collect_eq (q : Query) :
    (L).collect q = arrow (bound unit (arrow (agreement d q) fail)) fail := by
  rw [Language.collect,Language.someArg,Language.neg,Language.neg,Language.equiv,
    mem_eq,absurd_eq]
  rfl

namespace Logic
variable {r : Query → Query → Prop} (c : Logic r)
include c

theorem negate (p q : Query) : r p (arrow q fail) ↔ r p q.neg := by
  rw [c.residuate,c.negation]

theorem collect_iff (q : Query) :
    r unit ((L).collect q) ↔ Covers r (agreement d q) := by
  rw [collect_eq,c.negate,covers_iff c.toCore,existsArg]
  have both (p : Query) :
      r p (bound unit (arrow (agreement d q) fail)) ↔ r p (agreement d q).neg.all := by
    rw [c.limit,c.universal,unit_pull,arrow_pull,fail_pull,c.negate,neg_pull]
    exact ⟨fun h => c.trans (c.pair (c.refl _) (c.truth _)) h,
      fun h => c.trans (c.left _ _) h⟩
  exact ⟨fun h => c.trans h (c.contra ((both _).mpr (c.refl _))),
    fun h => c.trans h (c.contra ((both _).mp (c.refl _)))⟩

end Logic
end Hstar.Observation.Completion.Reflection.Small
