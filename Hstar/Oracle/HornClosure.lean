module

public import Hstar.PartrecCompiler
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedClosure

/-! # Horn consequence as a Scott closure of a join of pure steps -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn
open PartrecCompiler (num eqC eq_num)
open ClosedLambda

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)

structure Edge where
  left : ℕ
  right : ℕ
  out : ℕ

def row (n : ℕ) : Completion := embed (Behavior.app eqC (num n))
def read (t : Completion) (n : ℕ) := app t (embed (num n))

theorem row_read (n m : ℕ) : read (row n) m = if n = m then I else BOT := by
  rw [read, row, app_embed, eq_num]
  split <;> rfl

def step (e : Edge) : Behavior :=
  lam1 (v0 ⋆ cst (num e.left) ⋆ (v0 ⋆ cst (num e.right) ⋆
    (cst eqC ⋆ cst (num e.out))))

theorem step_apply (e : Edge) (t : Completion) :
    app (embed (step e)) t =
      app (read t e.left) (app (read t e.right) (row e.out)) := by
  unfold read row
  approximate_completion
  unfold step
  beta

def generator (r : Edge → Prop) := ⨆ e : {e // r e}, embed (step e.val)
def table (p : ℕ → Prop) := ⨆ n : {n // p n}, row n.val

theorem table_read (p : ℕ → Prop) (n : ℕ) :
    read (table p) n = @ite _ (p n) (Classical.propDecidable _) I BOT := by
  unfold read table
  rw [iSup_app_left]
  change (⨆ i : {i // p i}, read (row i.val) n) = _
  by_cases h : p n
  · rw [ite_eq_left h]
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le ⟨n,h⟩ ?_)
    · rw [row_read]
      split
      · exact le_rfl
      · exact embed_bot_le _
    · rw [row_read, ite_eq_left rfl]
  · rw [ite_eq_right h]
    refine le_antisymm (iSup_le fun i => ?_) (embed_bot_le _)
    rw [row_read, ite_eq_right (show i.val ≠ n from fun e => h (e ▸ i.property))]

theorem row_le_table {p : ℕ → Prop} {n : ℕ} : row n ≤ table p ↔ p n := by
  constructor
  · intro h
    have hh : read (row n) n ≤ read (table p) n := app_mono h le_rfl
    by_contra hn
    rw [row_read, table_read, ite_eq_left rfl, ite_eq_right hn, embed_le_iff] at hh
    exact Plotkin.idB_ne_bot (le_bot_iff.mp hh)
  exact fun h => le_iSup_of_le ⟨n,h⟩ le_rfl

def Closed (r : Edge → Prop) (p : ℕ → Prop) :=
  ∀ e, r e → p e.left → p e.right → p e.out

theorem generator_le {r : Edge → Prop} {t : Completion} :
    app (generator r) t ≤ t ↔ ∀ e, r e →
      app (read t e.left) (app (read t e.right) (row e.out)) ≤ t := by
  rw [generator, iSup_app_left, iSup_le_iff]
  simp only [step_apply]
  exact ⟨fun h e he => h ⟨e,he⟩, fun h e => h _ e.property⟩

theorem closed_iff (r : Edge → Prop) (p : ℕ → Prop) :
    app (generator r) (table p) ≤ table p ↔ Closed r p := by
  rw [generator_le]
  constructor
  · intro h e he hl hr
    have g := h e he
    rw [table_read, table_read, ite_eq_left hl, ite_eq_left hr, identity_apply,
      identity_apply, row_le_table] at g
    exact g
  intro h e he
  rw [table_read, table_read]
  by_cases hl : p e.left
  · rw [ite_eq_left hl, identity_apply]
    by_cases hr : p e.right
    · rw [ite_eq_left hr, identity_apply, row_le_table]
      exact h _ he hl hr
    rw [ite_eq_right hr, bot_apply]
    exact embed_bot_le _
  rw [ite_eq_right hl, bot_apply]
  exact embed_bot_le _

inductive Proof (r : Edge → Prop) (seed : ℕ) : ℕ → Type where
  | start : Proof r seed seed
  | fire (e : Edge) : r e → Proof r seed e.left → Proof r seed e.right → Proof r seed e.out

def hull (r : Edge → Prop) (seed : ℕ) : Completion :=
  app (app V (generator r)) (row seed)

variable {r : Edge → Prop} {seed n : ℕ}

theorem fire_le {e : Edge} (he : r e) {t : Completion} (ht : app (generator r) t ≤ t)
    (hl : row e.left ≤ t) (hr : row e.right ≤ t) : row e.out ≤ t := by
  have hit {k : ℕ} (hk : row k ≤ t) : I ≤ read t k := by
    have hg : read (row k) k ≤ read t k := app_mono hk le_rfl
    rwa [row_read, ite_eq_left rfl] at hg
  have hi := app_mono (hit hl) (app_mono (hit hr) (le_refl (row e.out)))
  rw [identity_apply, identity_apply] at hi
  exact hi.trans (generator_le.mp ht e he)

theorem Proof.le (d : Proof r seed n) : row n ≤ hull r seed := by
  induction d with
  | start => exact le_closure _ _
  | fire e h _ _ i j => exact fire_le h (map_closure_le _ _) i j

theorem hull_eq (r : Edge → Prop) (seed : ℕ) :
    hull r seed = table (fun n => Nonempty (Proof r seed n)) := by
  apply le_antisymm
  · refine closure_le (row_le_table.mpr ⟨.start⟩) ((closed_iff _ _).mpr ?_)
    exact fun e he ⟨l⟩ ⟨r⟩ => ⟨.fire e he l r⟩
  exact iSup_le fun n => n.property.some.le

theorem hull_iff : row n ≤ hull r seed ↔ Nonempty (Proof r seed n) := by
  rw [hull_eq, row_le_table]

theorem hull_le_iff (p : ℕ → Prop) (hp : Closed r p) :
    hull r seed ≤ table p ↔ p seed :=
  ⟨fun h => row_le_table.mp ((le_closure _ _).trans h),
    fun h => closure_le (row_le_table.mpr h) ((closed_iff _ _).mpr hp)⟩

end Hstar.Observation.Completion.Horn
