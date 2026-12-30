module

public import Hstar.Oracle.FormalQuery

/-! # Interpreting proof indices and formation evidence

All operations of the compiler commute with interpretation, including
substitution through a binder. The translation of every source formula
is exactly the previous ranked program.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Formal
open Power (Base Ctx Pred)
open Shallow Generation DataTerms
open Shallow.Basis (concrete)

variable (z s k : Program)
local notation "F" => basis z s k
local notation "G" => Enumerated.language (run z) (run s) (Splits.fold (run k))
local notation "L" => language z s k
local notation "R" => ranked (run z) (run s) (run k)
local notation "E" => Layout.eval z s k

theorem dot_at (x y : Program) : run ((F).dot x y) = (G).dot (run x) (run y) := run_dot _ _
theorem sub_at (x y : Program) : run ((F).sub x y) = (G).sub (run x) (run y) := run_sub _ _
theorem ap_at (x y : Program) : run ((F).ap x y) = (G).ap (run x) (run y) := run_ap _ _
theorem hd_at : run (F).hd = (G).hd := run_hd _ _ _
theorem tl_at : run (F).tl = (G).tl := run_tl _ _ _
theorem i_at : run (F).i = (G).i := rfl
theorem k_at : run (F).k = (G).k := rfl
theorem bot_at : run (F).bot = (G).bot := by
  exact value_bot
theorem top_at : run (F).top = (G).top := by
  change value .top = embed (Top.top : Behavior)
  rw [value,Behavior.denote_top]
theorem plug_at (t) : run ((F).plug t) = (G).plug (run t) := run_push _ _ _ _ _
theorem lift_at (t) : run ((F).lift t) = (G).lift (run t) := run_lift _
theorem next_at : run (F).inr = (G).inr := rfl
theorem seed_at : run (F).zero = (G).zero := rfl
theorem zero_at : run (F).zeroT = (G).zeroT := ap_at z s k (F).k z
theorem succ_at (x) : run ((F).succT x) = (G).succT (run x) := run_dot _ _

theorem bin_at (f x y) : run ((F).bin f x y) = (G).bin (run f) (run x) (run y) := by
  rw [Basis.bin,sub_at,dot_at]
  rfl

theorem fold_at (f h) : run ((F).foldWith (fold k) f h) =
    (G).foldWith (Splits.fold (run k)) (run f) (run h) := by
  rw [Basis.foldWith,ap_at,ap_at,run_fold]
  rfl

theorem add_at : run (F).add = (G).add := by
  rw [(iterates z s k).first,fold_at,i_at,dot_at,k_at,next_at]
  rfl

theorem mul_at : run (F).mul = (G).mul := by
  rw [(iterates z s k).second,fold_at,ap_at,k_at,seed_at,add_at]
  rfl

theorem eq_at (x y) : E ((L).eq x y) = (R).eq (run x) (run y) := rfl
theorem imp_at (p q) : E ((L).imp p q) = (R).imp (E p) (E q) := rfl
theorem meet_at (p q) : E ((L).meet p q) = (R).meet (E p) (E q) := rfl
theorem bind_at (a p) : E ((L).bind a p) = (R).bind a (E p) := rfl
theorem pull_at (p x) : E ((L).pull p x) = (R).pull (E p) (run x) :=
  Layout.eval_pull _ _ _ _ _

theorem neg_at (p) : E ((L).neg p) = (R).neg (E p) := by
  simp only [Language.neg,Language.absurd,imp_at,eq_at,ap_at,k_at,bot_at,top_at]

theorem mem_at (x p) : E ((L).mem x p) = (R).mem (run x) (run p) := by
  change E ((L).zero ((F).sub p x)) = (R).zero ((G).sub (run p) (run x))
  simp only [Language.zero,eq_at,sub_at,ap_at,k_at,bot_at]

theorem induct_at (p) : E ((L).inductOn p) = (R).inductOn (run p) := by
  simp only [Language.inductOn,imp_at,mem_at,bind_at,zero_at,succ_at,dot_at,hd_at,tl_at]

theorem collect_at (p) : E ((L).collect p) = (R).collect (E p) := by
  simp only [Language.collect,Language.someArg,Language.equiv,neg_at,bind_at,imp_at,meet_at,
    mem_at,pull_at,lift_at,dot_at,hd_at,tl_at]

variable {Γ : Ctx}

theorem proj_at {a : Base} (j : Power.Var Γ a) : run (proj F j) = proj G j := by
  induction j with
  | here => exact hd_at _ _ _
  | there _ ih => rw [proj,proj,dot_at,tl_at,ih]

theorem term_at : (a : Power.Term Γ .num) → run (transNum F a) = transNum G a
  | .var _ => by rw [transNum,transNum,proj_at]
  | .zero => by rw [transNum,transNum,zero_at]
  | .succ x => by rw [transNum,transNum,succ_at,term_at x]
  | .add x y => by
    rw [transNum,transNum,Basis.addT,bin_at,add_at,term_at x,term_at y]
    rfl
  | .mul x y => by
    rw [transNum,transNum,Basis.mulT,bin_at,mul_at,term_at x,term_at y]
    rfl

theorem translated {Γ : Ctx} : (p : Pred Γ) → E ((L).translate p) = (R).translate p
  | .eq x y => by rw [Language.translate,Language.translate,eq_at,term_at,term_at]
  | .mem a (.var i) => by rw [Language.translate,Language.translate,mem_at,term_at,proj_at]
  | .mem a (.name p) => by
    rw [Language.translate,Language.translate,pull_at,plug_at,term_at,translated p]
  | .bot => by simp only [Language.translate,Language.absurd,eq_at,ap_at,k_at,bot_at,top_at]
  | .meet p q => by rw [Language.translate,Language.translate,meet_at,translated p,translated q]
  | .imp p q => by rw [Language.translate,Language.translate,imp_at,translated p,translated q]
  | .all a p => by rw [Language.translate,Language.translate,bind_at,translated p]

theorem exact_output (p : Pred Γ) :
    E ((L).translate p) = lower (run z) (run s) (run k) p :=
  (translated _ _ _ p).trans (translate_eq_lower _ _ _ _)

end Hstar.Observation.Completion.Reflection.Formal
