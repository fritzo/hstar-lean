module

public import Hstar.Oracle.WorkCancelFacts
import Hstar.Oracle.CounitReplay
import Hstar.Oracle.AnnihilatorReplay
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.WorkCancel

/-! # Source arithmetic with two closed facts replacing separation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Cancel
open Flat UnaryHorn Sequent Shallow
open Delta (alphabet code red Program Plain)
open Loop.Ground (scott conversion scott_decoder)
open Annihilator (zeroSorts compose_eq erase_formula)
local notation "B" => basis Program
local notation "hd" => Shallow.Basis.hd (basis Plain)
local notation "tl" => Shallow.Basis.tl (basis Plain)
local notation "L" => zeroSorts alphabet
local notation "Q" => Cell Plain
local notation "X" => Basis.dot B hd tl
local notation "H" => Basis.dot B tl tl
local notation "Z" => Basis.ap B (Basis.k B) (Basis.bot B)
local notation "A" => Basis.ap B (Basis.k B) (Basis.top B)
local notation "strong" => Cell.eq (U := Plain) (Basis.dot B (code Term.div) (Basis.sub B hd A)) A

structure BasisRules (r : Program → Program → Prop) : Prop extends Steps r where
  sets : Annihilator.Sets alphabet r
  fixed : Pairs.Induct alphabet r
  cancel : entail r guardQ (Cell.eq X H)
  splitQ : entail r active strong

variable {r : Program → Program → Prop} (c : BasisRules r)
include c

theorem envelope (q : Q) : Covers (entail r) (Annihil.names q) := by
  apply c.logic.use_existence
  rw [entail,FixRespect.erase_reject,erase_formula]
  have e : erase (absurdQ Plain) = failure Program := erase_eq (U := Program) _ _
  rw [e]
  exact c.sets _ (c.reflexive q)

theorem names (q : Q) : Covers (entail r) ((L).names q) := by
  have w := Pairs.compare c.toSteps c.fixed red
  intro p h
  apply Annihil.collect c.logic (Orthogonal.hit c.logic w) (miss c.logic w c.splitQ c.cancel)
    compose_eq (envelope c) q p
  rw [Sorts.names,Cell.meet_pull] at h
  have t : (((L).sets.pull hd).pull (repack Plain)) = trivialQ Plain := by
    change ((trivialQ Plain).pull _).pull _ = _
    rw [unit_pull,unit_pull]
  erw [t] at h
  exact c.logic.trans (c.logic.pair (c.logic.truth _) (c.logic.refl _)) h

theorem compile {Γ : Power.Ctx} {p : Power.Pred Γ} (i : Power.Deriv .full p) :
    entail r ((L).env Γ) ((L).lang.translate p) :=
  Guarded.Iteration.sorted (s := L) c.logic ((callback red).growth c.logic)
    ((callback red).reads c.logic) ((callback red).equation c.logic
      (Pairs.compare c.toSteps c.fixed red)
      (Basis.sub B (Basis.dot B (B).i tl) hd) (Basis.ap B (Basis.k B) (Basis.bot B)))
    (names c) i

omit c
open Formal (push first second)
open Spell (atom neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
def cancelKey := push (push (push matchQ lowQ) highQ) (atom (first ◆ second) (second ◆ second))
def splitKey := push (neg (atom .identity (.k ▹ .bottom))) (atom .div (.k ▹ .top))
def fact (t : Term) : Clause Unit := ⟨[],(),.const t⟩
def extra := [fact cancelKey,fact splitKey]

theorem read {h : Unit → Program → Prop}
    (d : Closed (extra ++ Leibniz.original Annihilator.collectRule) h) :
    BasisRules (Raw.relation h) := by
  have u : Closed (Rejection.labels.map Annihilator.rule) h :=
    fun _ m => d _ (List.mem_append_right _ m)
  have t : Rejection.Common alphabet h := by
    intro l i j
    rw [← Annihilator.same j]
    exact u _ (List.mem_map_of_mem (Rejection.listed i))
  refine ⟨Rejection.steps (Rejection.logic t red.computes),?_,Rejection.induct t,?_,?_⟩
  · intro q j
    have f : Annihilator.collectRule.Step h (Raw.assign [q]) :=
      u _ (List.mem_map_of_mem (Rejection.listed (l := .collect) (by decide))) _
    erw [Annihilator.step (a := alphabet) (h := h),show Raw.assign [q] 0 = q from rfl] at f
    exact f j
  · have e : h () (code cancelKey) := d _ (.head _) (Raw.assign []) True.intro
    simp only [entail,guardQ,erase_meet]
    erw [erase_eq (U := Program),erase_eq (U := Program),erase_eq (U := Program),
      erase_eq (U := Program)]
    exact e
  have m := (Rejection.steps (Rejection.logic t red.computes)).logic
  have e : entail (Raw.relation h) (Cell.eq (basis Plain).i Z).neg
      (Cell.eq (code Term.div) A) := by
    rw [entail,erase_neg]
    erw [erase_eq (U := Program),erase_eq (U := Program)]
    exact d _ (.tail _ (.head _)) (Raw.assign []) True.intro
  have j := m.pull e (Basis.sub B hd A)
  erw [neg_pull,Cell.eq_pull (U := Plain),Cell.eq_pull (U := Plain),
    (B).left,(B).constant,(B).constant] at j
  exact j

theorem source (b : Bool) {Γ : Power.Ctx} {q : Power.Source.Formula Γ}
    (i : Power.Source.Proof [] q) :
    (Mixed.library (extra ++ FoldPair.core b Annihilator.collectRule)).Derives ()
      (Annihilator.Literal.target alphabet q.encode) := by
  apply FoldPair.transfer
  apply (UnaryHorn.proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) _ () _).mpr
  have j : code (Annihilator.Literal.target alphabet q.encode) = _ :=
    Annihilator.Literal.target_eq alphabet q.encode
  change Least _ () (code _)
  rw [j]
  intro h d
  exact compile (read d) i.compile

end Cancel

end Hstar.Observation.Completion.Reflection.Work
