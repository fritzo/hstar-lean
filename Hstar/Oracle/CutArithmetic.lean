module

public import Hstar.Oracle.CutSubstitution
public import Hstar.Oracle.PowerOrder

/-! # Interpretation of arithmetic in the untyped zero-fiber language -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Raw

def zero := lit .zero
def succ (a : Raw) := ap (lit .succ) a
def add (a b : Raw) := ap (ap (lit .add) a) b
def mul (a b : Raw) := ap (ap (lit .mul) a) b
def quant (b : Bool) (p : Raw) := if b then p.allNat else p.all
def absurd := lit .ident
def unit := absurd.imp absurd

theorem run_absurd (ρ : Store) : run ρ absurd ≠ BOT :=
  fun h => Plotkin.idB_ne_bot (embedding.injective h)

theorem run_zero (ρ : Store) : run ρ zero = numeral 0 := rfl

theorem run_succ {ρ : Store} {a : Raw} {n : ℕ} (h : run ρ a = numeral n) :
    run ρ a.succ = numeral (n+1) := by
  rw [succ, run, h, run, numeral, app_embed]
  rfl

theorem run_add {ρ : Store} {a b : Raw} {m n : ℕ} (h : run ρ a = numeral m)
    (k : run ρ b = numeral n) : run ρ (a.add b) = numeral (m+n) := by
  rw [add, run, run, h, k, run, numeral, numeral, app_embed, app_embed]
  exact congrArg embed (PartrecCompiler.add_num m n)

theorem run_mul {ρ : Store} {a b : Raw} {m n : ℕ} (h : run ρ a = numeral m)
    (k : run ρ b = numeral n) : run ρ (a.mul b) = numeral (m*n) := by
  rw [mul, run, run, h, k, run, numeral, numeral, app_embed, app_embed]
  exact congrArg embed (PartrecCompiler.mul_num m n)

theorem sub_quant (b : Bool) (p : Raw) (σ : ℕ → Raw) :
    (quant b p).sub σ = quant b (p.sub (liftSub σ)) := by
  cases b
  · exact sub_all _ _
  · exact sub_allNat _ _

end Raw
end Hstar.Observation.Completion.Cut

namespace Hstar.Power
open Observation Completion Completion.Cut Base
local notation "BOT" => embed (⊥ : Behavior)
variable {Γ Δ : Ctx} {s : Base} {k : Kind}

def numeric : Base → Bool
  | num => true
  | sets => false

def index : {Γ : Ctx} → {s : Base} → Var Γ s → ℕ
  | _, _, .here => 0
  | _, _, .there v => index v + 1

def lower : {Γ : Ctx} → {k : Kind} → Expr Γ k → Raw
  | _, _, .var v => .var (index v)
  | _, _, .zero => .zero
  | _, _, .succ a => (lower a).succ
  | _, _, .add a b => (lower a).add (lower b)
  | _, _, .mul a b => (lower a).mul (lower b)
  | _, _, .eq a b => (lower a).eq (lower b)
  | _, _, .mem a b => (lower b).ap (lower a)
  | _, _, .bot => .absurd
  | _, _, .meet p q => (lower p).both (lower q)
  | _, _, .imp p q => (lower p).imp (lower q)
  | _, _, .all t p => .quant (numeric t) (lower p)
  | _, _, .name p => (lower p).collect

def Matches : (t : Kind) → Completion → Den t → Prop
  | .obj num, x, n => x = numeral n
  | .obj sets, x, p => ∀ n, reads x n ↔ p n
  | .prop, x, p => x = BOT ↔ p

def Related (σ : Store) (ρ : Env Γ) :=
  ∀ {t} (v : Var Γ t), Matches (.obj t) (σ (index v)) (ρ v)

theorem Related.push {σ : Store} {ρ : Env Γ} (h : Related σ ρ)
    {x : Completion} {a : Val s} (ha : Matches (.obj s) x a) :
    Related (cons x σ) (Power.push ρ a) := by
  intro t v
  cases v with
  | here => exact ha
  | there v => exact h v

theorem lower_correct (a : Expr Γ k) (σ : Store) (ρ : Env Γ) (h : Related σ ρ) :
    Matches k (Raw.run σ (lower a)) (eval ρ a) := by
  induction a generalizing σ with
  | var v => exact h v
  | zero => rfl
  | succ a ih => exact Raw.run_succ (ih σ ρ h)
  | add a b i j => exact Raw.run_add (i σ ρ h) (j σ ρ h)
  | mul a b i j => exact Raw.run_mul (i σ ρ h) (j σ ρ h)
  | eq a b i j =>
    rw [Matches, lower, Raw.eq_iff, eval]
    have ha : Raw.run σ (lower a) = numeral (eval ρ a) := i σ ρ h
    have hb : Raw.run σ (lower b) = numeral (eval ρ b) := j σ ρ h
    rw [ha, hb]
    exact ⟨num_inj, congrArg numeral⟩
  | mem a b i j =>
    have ha : Raw.run σ (lower a) = numeral (eval ρ a) := i σ ρ h
    rw [Matches, lower, Raw.run, ha, eval]
    exact j σ ρ h _
  | bot => exact iff_false_intro (Raw.run_absurd _)
  | meet p q i j =>
    rw [Matches, lower, Raw.both_iff, eval]
    exact and_congr (i σ ρ h) (j σ ρ h)
  | imp p q i j =>
    rw [Matches, lower, Raw.imp_iff, eval]
    exact imp_congr (i σ ρ h) (j σ ρ h)
  | all t p ih =>
    rw [Matches, lower, eval]
    cases t with
    | num =>
      rw [show Raw.quant (numeric num) (lower p) = (lower p).allNat from rfl, Raw.allNat_iff]
      exact forall_congr' fun n => ih _ _ (h.push (s := num) (a := n) rfl)
    | sets =>
      rw [show Raw.quant (numeric sets) (lower p) = (lower p).all from rfl, Raw.all_iff]
      constructor
      · intro d q
        exact (ih _ _ (h.push (s := sets) (a := q) (reads_name q))).mp (d _ (name_ne q))
      · intro d x _
        exact (ih _ _ (h.push (s := sets) (a := reads x) (fun _ => Iff.rfl))).mpr (d _)
  | name p ih =>
    rw [Matches, lower, eval]
    intro n
    unfold reads
    rw [Raw.collect_beta]
    exact ih _ _ (h.push (s := num) (a := n) rfl)

theorem lower_sentence (p : Pred []) (σ : Store) :
    (lower p).run σ = BOT ↔ Holds (Γ := []) (fun v => nomatch v) p :=
  lower_correct p σ _ (fun v => nomatch v)

open Raw (sub_eq sub_quant sub_collect sub_imp sub_both liftSub ren_as_sub)

theorem lower_ren (a : Expr Γ k) (r : Ren Γ Δ) (f : ℕ → ℕ)
    (h : ∀ {t} (i : Var Γ t), index (r i) = f (index i)) :
    lower (ren r a) = (lower a).sub (Raw.var ∘ f) := by
  have hl {Γ Δ : Ctx} (r : Ren Γ Δ) (f : ℕ → ℕ)
      (h : ∀ {t} (i : Var Γ t), index (r i) = f (index i)) (t : Base) :
      ∀ {s} (i : Var (t :: Γ) s), index (upRen t r i) = Raw.up f (index i) := by
    intro s i
    cases i <;> simp only [index, upRen, Raw.up, h]
  have he (f : ℕ → ℕ) : liftSub (Raw.var ∘ f) = Raw.var ∘ Raw.up f := by
    funext i
    cases i <;> rfl
  induction a generalizing Δ f with
  | var v => rw [ren, lower, h]; rfl
  | all t p ih => rw [ren, lower, lower, sub_quant, he, ih _ _ (hl r f h t)]
  | name p ih => rw [ren, lower, lower, sub_collect, he, ih _ _ (hl r f h num)]
  | _ => simp only [ren, lower, sub_eq, sub_imp, sub_both, Raw.succ, Raw.add, Raw.mul,
      Raw.sub, Raw.zero, Raw.absurd, *]

theorem lower_wk (t : Base) (a : Expr Γ k) : lower (wk t a) = (lower a).shift := by
  rw [wk, Raw.shift, ren_as_sub]
  exact lower_ren _ _ _ (fun _ => rfl)

theorem lower_sub (a : Expr Γ k) (r : Sub Γ Δ) (f : ℕ → Raw)
    (h : ∀ {t} (i : Var Γ t), lower (r i) = f (index i)) :
    lower (sub r a) = (lower a).sub f := by
  have hl {Γ Δ : Ctx} (r : Sub Γ Δ) (f : ℕ → Raw)
      (h : ∀ {t} (i : Var Γ t), lower (r i) = f (index i)) (t : Base) :
      ∀ {s} (i : Var (t :: Γ) s), lower (upSub t r i) = liftSub f (index i) := by
    intro s i
    cases i <;> simp only [index, upSub, liftSub, lower_wk, h]; rfl
  induction a generalizing Δ f with
  | var v => exact h v
  | all t p ih => rw [sub, lower, lower, sub_quant, ih _ _ (hl r f h t)]
  | name p ih => rw [sub, lower, lower, sub_collect, ih _ _ (hl r f h num)]
  | _ => simp only [sub, lower, sub_eq, sub_imp, sub_both, Raw.succ, Raw.add, Raw.mul,
      Raw.sub, Raw.zero, Raw.absurd, *]

theorem lower_at (p : Expr (s :: Γ) k) (a : Term Γ s) :
    lower (atTerm p a) = (lower p).inst (lower a) := by
  apply lower_sub
  intro t i
  cases i <;> rfl

end Hstar.Power
