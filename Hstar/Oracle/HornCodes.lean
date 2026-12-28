module

public import Hstar.Oracle.HornDetachment
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Structural and extensional addresses for detachment on hybrid codes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn.Hybrid
open HuffmanCode

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "PAIR" => embed (Algebra.denote Term.pair)

def shape (op : Behavior) (atoms : CodeShape) : CodeShape :=
  .sum (.sum (.sum (.bool ⊥ Top.top) (.bin (Algebra.denote .j))) (.bin op)) atoms

abbrev Tree (op : Behavior) (atoms : CodeShape) := CodeTerm (shape op atoms)

variable {op : Behavior} {atoms : CodeShape}

/-- This tree constructor is independent of the operation used by the evaluator. -/
def arrow := comp (app B INL) (comp (app B INR) PAIR)

theorem arrow_apply (a b : Completion) :
    app (app arrow a) b = app INL (app INR (pair a b)) := by
  rw [arrow, comp_apply, comp_apply]
  change app (comp INL (comp INR (app PAIR a))) b = _
  rw [comp_apply, comp_apply]
  rfl

def form (a b : Tree op atoms) : Tree op atoms := .inl (.inr (.bin op a b))

def leaf (op : Behavior) (atoms : CodeShape) : Tree op atoms :=
  .inl (.inl (.inl (.boolT _ _)))

def language (op : Behavior) (atoms : CodeShape) : Language (Tree op atoms) where
  toFamily := codeFamily _
  arrow := arrow
  form := form
  forms a b := by
    rw [arrow_apply]
    change app INL (app INR (pair (embed a.code) (embed b.code))) = _
    rw [pair, app_embed, app_embed, app_embed, app_embed]
    rfl

theorem value_form (a b : Tree op atoms) :
    embed (form a b).denote = app (app (embed op) (embed a.denote)) (embed b.denote) := by
  rw [app_embed, app_embed]
  rfl

/-- Replace the operation at the root after recoding its children. -/
private theorem root_change {old new : Behavior} (v : Val (shape new atoms) (shape old atoms)) :
    ∃ w : Tree new atoms, w.code = v.code := by
  cases v with
  | inr t => exact ⟨.inr t,rfl⟩
  | inl t =>
    cases t with
    | inl u => exact ⟨.inl (.inl u),rfl⟩
    | inr u =>
      cases u with
      | bin _ a b => exact ⟨form a b,rfl⟩

private theorem change_children {old : Behavior} (new : Behavior) {s : CodeShape}
    (v : Val (shape old atoms) s) : ∃ w : Val (shape new atoms) s, w.code = v.code := by
  induction v with
  | unit x => exact ⟨.unit x,rfl⟩
  | boolT t f => exact ⟨.boolT t f,rfl⟩
  | boolF t f => exact ⟨.boolF t f,rfl⟩
  | none v r => exact ⟨.none v r,rfl⟩
  | literal basis i => exact ⟨.literal basis i,rfl⟩
  | some v _ h =>
    obtain ⟨x,hx⟩ := h
    exact ⟨.some v x, congrArg Behavior.inr hx⟩
  | inl _ h =>
    obtain ⟨x,hx⟩ := h
    exact ⟨.inl x, congrArg Behavior.inl hx⟩
  | inr _ h =>
    obtain ⟨x,hx⟩ := h
    exact ⟨.inr x, congrArg Behavior.inr hx⟩
  | bin o _ _ hl hr =>
    obtain ⟨a,ha⟩ := hl
    obtain ⟨b,hb⟩ := hr
    obtain ⟨l,hl⟩ := root_change a
    obtain ⟨r,hr⟩ := root_change b
    refine ⟨.bin o l r, ?_⟩
    rw [Val.code, Val.code, hl, hr, ha, hb]

theorem same_addresses (new : Behavior) (a : Tree op atoms) :
    ∃ b : Tree new atoms, b.code = a.code := by
  obtain ⟨v,hv⟩ := change_children new a
  obtain ⟨w,hw⟩ := root_change v
  exact ⟨w,hw.trans hv⟩

theorem same_enumerator (old new : Behavior) (atoms : CodeShape) :
    (language old atoms).enum = (language new atoms).enum := by
  suffices h : ∀ a b : Behavior, (language a atoms).enum ≤ (language b atoms).enum from
    le_antisymm (h _ _) (h _ _)
  intro a b
  apply le_of_app_le
  intro f
  apply ((language a atoms).spec _ _).mpr
  intro t
  obtain ⟨u,hu⟩ := same_addresses b t
  change app f (embed t.code) ≤ _
  rw [← hu]
  exact (language b atoms).member f u

theorem same_table (old new : Behavior) (atoms : CodeShape) (p : Completion) :
    (language old atoms).table p = (language new atoms).table p := by
  unfold Language.table consequences detach
  rw [show (language old atoms).toFamily.enum = (language new atoms).toFamily.enum from
    same_enumerator old new atoms]
  rfl

def single (a : Tree op atoms) := app (embed (eqCode (shape op atoms))) (embed a.code)

theorem single_at (a b : Tree op atoms) :
    app (single a) (embed b.code) = @ite _ (a = b) (Classical.propDecidable _) I BOT := by
  rw [single, app_embed, app_embed, eq_code]
  split <;> rfl

theorem structural_leaf (op : Behavior) (atoms : CodeShape) (x : Tree op atoms) :
    I ≤ app ((language op atoms).table (single (leaf op atoms))) (embed x.code) ↔
      leaf op atoms = x := by
  have hs (a : Tree op atoms) :
      Program.sharp (app (single (leaf op atoms)) ((language op atoms).key a)) := by
    change Program.sharp (app _ (embed a.code))
    rw [single_at]
    split
    · exact .inr rfl
    exact .inl rfl
  rw [show embed x.code = (language op atoms).key x from rfl,
    Language.exact_iff _ _ hs]
  constructor
  · rintro ⟨d⟩
    induction d with
    | initial a h =>
      change I ≤ app _ (embed a.code) at h
      rw [single_at] at h
      split at h
      · assumption
      rw [embed_le_iff] at h
      exact False.elim (Plotkin.idB_ne_bot (le_bot_iff.mp h))
    | mp a b _ _ _ h =>
      change leaf op atoms = form a b at h
      cases h
  rintro rfl
  apply Nonempty.intro
  apply Language.Proof.initial
  change I ≤ app _ (embed (leaf op atoms).code)
  rw [single_at, ite_eq_left rfl]

/-- A comparator need only implement order on canonical inputs. -/
def Compares (op : Behavior) (atoms : CodeShape) (q : Completion) :=
  ∀ a b : Tree op atoms, app (app q (embed a.code)) (embed b.code) =
    @ite _ (a.denote ≤ b.denote) (Classical.propDecidable _) I BOT

def symmetricRow (q : Completion) (a : Tree op atoms) :=
  app (app (embed (Algebra.denote Term.s)) (app q (embed a.code)))
    (app (app (embed (Algebra.denote Term.c)) q) (embed a.code))

theorem symmetricRow_at {q : Completion} (h : Compares op atoms q) (a b : Tree op atoms) :
    app (symmetricRow q a) (embed b.code) =
      @ite _ (a.denote = b.denote) (Classical.propDecidable _) I BOT := by
  rw [symmetricRow, subs_apply, tran_apply, h, h]
  by_cases hab : a.denote ≤ b.denote
  · rw [ite_eq_left hab, identity_apply]
    by_cases hba : b.denote ≤ a.denote
    · rw [ite_eq_left hba, ite_eq_left (le_antisymm hab hba)]
    rw [ite_eq_right hba, ite_eq_right (fun e => hba e.ge)]
  rw [ite_eq_right hab, bot_apply, ite_eq_right (fun e => hab e.le)]

local notation "idOp" => (Algebra.denote Term.identity : Behavior)
local notation "pairOp" => (Algebra.denote Term.pair : Behavior)

theorem quotient_collapse {q : Completion} (h : Compares idOp atoms q)
    (x : Tree idOp atoms) :
    I ≤ app ((language idOp atoms).table (symmetricRow q (leaf idOp atoms))) (embed x.code) := by
  apply Language.application_collapse (language idOp atoms) _
    (fun t => embed t.denote) (leaf idOp atoms) rfl _ _ x
  · intro a b
    change embed (form a b).denote = _
    rw [value_form, identity_apply]
  intro t ht
  change I ≤ app _ (embed t.code)
  rw [symmetricRow_at h,
    ite_eq_left (show (leaf idOp atoms).denote = t.denote from (embedding.injective ht).symm)]

/-- Use the same addresses, changing only the seed's interpretation. -/
theorem quotient_pair {q : Completion} (h : Compares pairOp atoms q)
    (x : Tree pairOp atoms) :
    I ≤ app ((language idOp atoms).table (symmetricRow q (leaf pairOp atoms))) (embed x.code) ↔
      x.denote = ⊥ := by
  rw [same_table idOp pairOp]
  have hs (a : Tree pairOp atoms) :
      Program.sharp (app (symmetricRow q (leaf pairOp atoms)) (embed a.code)) := by
    rw [symmetricRow_at h]
    split
    · exact .inr rfl
    exact .inl rfl
  have hb (a : Tree pairOp atoms) :
      I ≤ app (symmetricRow q (leaf pairOp atoms)) (embed a.code) ↔ embed a.denote = BOT := by
    rw [symmetricRow_at h, show embed a.denote = BOT ↔ a.denote = ⊥ from
      ⟨fun e => embedding.injective e, fun e => congrArg embed e⟩]
    split
    · rename_i he
      exact iff_of_true le_rfl he.symm
    rename_i he
    rw [embed_le_iff]
    exact iff_of_false (fun hle => Plotkin.idB_ne_bot (le_bot_iff.mp hle)) (fun e => he e.symm)
  exact (Language.pair_stable (language pairOp atoms) _ (fun t => embed t.denote)
    (fun a b => value_form a b) hs hb x).trans embedding.injective.eq_iff

end Hstar.Observation.Completion.Horn.Hybrid
