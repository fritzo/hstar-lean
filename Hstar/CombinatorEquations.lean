module

public import Hstar.DataConstructors
public import Hstar.LeastFixedPoint
import Hstar.BasicTypes

/-!
# Equations for standard combinator spellings

The propositions use concrete behavior application and the expanded source
spellings of CB, CC, CS, SUBS, TRAN and WB. The application equations also
supply the beta steps for checking bracket-abstracted callbacks.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "W" => (Algebra.denote Term.w : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

theorem b_eval (f g x : Behavior) : app (app (app B f) g) x = app f (app g x) :=
  Algebra.b_apply f g x

theorem subs_apply (f g x : Behavior) :
    app (app (app S f) g) x = app (app f x) (app g x) := Algebra.s_apply f g x

theorem tran_apply (f x y : Behavior) :
    app (app (app C f) x) y = app (app f y) x := Algebra.c_apply f x y

theorem copy_apply (f x : Behavior) :
    app (app W f) x = app (app f x) x := Algebra.w_apply f x

theorem pair_app (r s f : Behavior) :
    app (app (app (Algebra.denote .pair) r) s) f = app (app f r) s :=
  Algebra.pair_apply r s f

theorem cb_app (x y : Behavior) : app (app (app C B) x) y = Algebra.comp y x :=
  tran_apply B x y

theorem cc_app (x y : Behavior) : app (app (app C C) x) y = app (app C y) x :=
  tran_apply C x y

theorem cs_app (x y : Behavior) : app (app (app C S) x) y = app (app S y) x :=
  tran_apply S x y

theorem wb_app (x : Behavior) : app (app W B) x = Algebra.comp x x :=
  copy_apply B x

theorem wb_apply (x y : Behavior) : app (app (app W B) x) y = app x (app x y) := by
  rw [wb_app, comp_apply]

theorem falseSelector_eq_c_k : falseSelector = app C K := by
  apply ext
  intro x
  apply ext
  intro y
  rw [falseSelector_apply, tran_apply, k_apply]

theorem w_eq_cs_identity : W = app (app C S) I := by
  apply ext
  intro f
  apply ext
  intro x
  rw [copy_apply, cs_app, subs_apply, identity_apply]

theorem b_eq_subs_k_s_k : B = app (app S (app K S)) K := by
  apply ext
  intro f
  apply ext
  intro g
  apply ext
  intro x
  rw [subs_apply, k_apply, subs_apply, k_apply]
  exact b_eval f g x

theorem c_eq_subs_b_b_s_k_k :
    C = app (app S (app (app B B) S)) (app K K) := by
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  rw [tran_apply, subs_apply, k_apply, b_eval, b_eval, subs_apply, k_apply]

theorem subs_k_left (f g : Behavior) : app (app S (app K f)) g = Algebra.comp f g := by
  apply ext
  intro x
  rw [subs_apply, k_apply, comp_apply]

theorem subs_k_right (f y : Behavior) : app (app S f) (app K y) = app (app C f) y := by
  apply ext
  intro x
  rw [subs_apply, k_apply, tran_apply]

theorem tran_k_left (f y : Behavior) : app (app C (app K f)) y = app K (app f y) := by
  apply ext
  intro x
  rw [tran_apply, k_apply, k_apply]

theorem comp_tran (f y g : Behavior) :
    Algebra.comp (app (app C f) y) g = app (app C (Algebra.comp f g)) y := by
  apply ext
  intro x
  rw [comp_apply, tran_apply, tran_apply, comp_apply]

theorem comp_subs (f g h : Behavior) :
    Algebra.comp (app (app S f) g) h = app (app S (Algebra.comp f h)) (Algebra.comp g h) := by
  apply ext
  intro x
  simp only [comp_apply, subs_apply]

theorem subs_bot (x : Behavior) : app (app S BOT) x = BOT := by
  apply ext
  intro y
  simp only [subs_apply, bot_apply]

theorem subs_top (x : Behavior) : app (app S TOP) x = TOP := by
  apply ext
  intro y
  simp only [subs_apply, top_apply]

theorem tran_bot (x : Behavior) : app (app C BOT) x = BOT := by
  apply ext
  intro y
  simp only [tran_apply, bot_apply]

theorem tran_top (x : Behavior) : app (app C TOP) x = TOP := by
  apply ext
  intro y
  simp only [tran_apply, top_apply]

theorem leastFixedPoint_le (f x : Behavior) (hx : app f x ≤ x) : app Y f ≤ x :=
  (leastFixedPoint_apply f).trans_le (fixed_le hx)

theorem leastFixedPoint_comp_self (f : Behavior) :
    app Y (Algebra.comp f f) = app Y f := by
  simpa only [leastFixedPoint_apply] using fixed_comp_self f

theorem leastFixedPoint_comp (f g : Behavior) :
    app Y (Algebra.comp f g) = app f (app Y (Algebra.comp g f)) := by
  simpa only [leastFixedPoint_apply] using fixed_comp f g

theorem leastFixedPoint_eq_comp_copy :
    Y = Algebra.comp (app W I) (app (app C B) (app W I)) :=
  leastFixedPoint_eq_pomagma_y

theorem leastFixedPoint_eq_subs_copy : Y = app (app (app S B) (app C B)) (app W I) := by
  rw [subs_apply]
  exact leastFixedPoint_eq_comp_copy

theorem leastFixedPoint_eq_subs_diagonal :
    Y = app (app S (app (app C B) (app W I))) (app (app C B) (app W I)) := by
  apply ext
  intro f
  rw [leastFixedPoint_eq_comp_copy, comp_apply, subs_apply, copy_apply, identity_apply]

theorem pair_eq_comp_c_box :
    (Algebra.denote .pair : Behavior) = Algebra.comp C (app C I) := by
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro f
  rw [pair_app, comp_apply, tran_apply, tran_apply, identity_apply]

theorem inl_eq_comp_b_k_box :
    (Algebra.denote .inl : Behavior) = Algebra.comp (app B K) (app C I) := by
  apply ext
  intro a
  apply ext
  intro f
  apply ext
  intro g
  change app (app (inl a) f) g = _
  rw [inl_apply, comp_apply, b_eval, k_apply, tran_apply, identity_apply]

theorem inr_eq_comp_k_box :
    (Algebra.denote .inr : Behavior) = Algebra.comp K (app C I) := by
  apply ext
  intro a
  apply ext
  intro f
  apply ext
  intro g
  change app (app (inr a) f) g = _
  rw [inr_apply, comp_apply, k_apply, tran_apply, identity_apply]

theorem inl_app_eq_k (f x : Behavior) : app (inl x) f = app K (app f x) := by
  apply ext; intro g; rw [inl_apply, k_apply]

theorem tran_inl_eq_tran_identity (g x : Behavior) :
    app (app C (inl x)) g = app (app C I) x := by
  apply ext; intro f; rw [tran_apply, inl_apply, tran_apply, identity_apply]

theorem inr_app_eq_tran_identity (f x : Behavior) :
    app (inr x) f = app (app C I) x := by
  apply ext; intro g; rw [inr_apply, tran_apply, identity_apply]

theorem tran_inr_eq_k (g x : Behavior) : app (app C (inr x)) g = app K (app g x) := by
  apply ext; intro f; rw [tran_apply, inr_apply, k_apply]

/-! ## Strict order separation among BOT, TOP, I, K, F, J -/

private theorem k_le_j : K ≤ J :=
  le_of_app_le fun _ => le_of_app_le fun _ => by rw [k_apply, j_apply]; exact le_sup_left

private theorem f_le_j : F ≤ J :=
  le_of_app_le fun _ => le_of_app_le fun _ => by rw [falseSelector_apply, j_apply]; exact le_sup_right

private theorem not_le_of_app2 {x y : Behavior} (a b : Behavior)
    (hx : app (app x a) b = TOP) (hy : app (app y a) b = BOT) : ¬ x ≤ y := fun h =>
  not_le_of_gt bot_lt_top (hx ▸ hy ▸ app_mono (app_mono h le_rfl) le_rfl)

private theorem not_le_of_app3 {x y : Behavior} (a b c : Behavior)
    (hx : app (app (app x a) b) c = TOP) (hy : app (app (app y a) b) c = BOT) : ¬ x ≤ y :=
  fun h => not_le_of_gt bot_lt_top (hx ▸ hy ▸ app_mono (app_mono (app_mono h le_rfl) le_rfl) le_rfl)

theorem not_i_le_bot : ¬ I ≤ BOT :=
  not_le_of_app2 TOP BOT (by rw [identity_apply, top_apply]) (by rw [bot_apply, bot_apply])

theorem not_k_le_bot : ¬ K ≤ BOT :=
  not_le_of_app2 TOP BOT (k_apply TOP BOT) (by rw [bot_apply, bot_apply])

theorem not_f_le_bot : ¬ F ≤ BOT :=
  not_le_of_app2 BOT TOP (falseSelector_apply BOT TOP) (by rw [bot_apply, bot_apply])

theorem not_j_le_bot : ¬ J ≤ BOT := fun h => not_k_le_bot (k_le_j.trans h)

theorem not_top_le_i : ¬ TOP ≤ I :=
  not_le_of_app2 BOT BOT (by rw [top_apply, top_apply]) (by rw [identity_apply, bot_apply])

theorem not_top_le_k : ¬ TOP ≤ K :=
  not_le_of_app2 BOT BOT (by rw [top_apply, top_apply]) (k_apply BOT BOT)

theorem not_top_le_f : ¬ TOP ≤ F :=
  not_le_of_app2 BOT BOT (by rw [top_apply, top_apply]) (falseSelector_apply BOT BOT)

theorem not_top_le_j : ¬ TOP ≤ J :=
  not_le_of_app2 BOT BOT (by rw [top_apply, top_apply]) (by rw [j_apply, sup_idem])

theorem not_k_le_f : ¬ K ≤ F :=
  not_le_of_app2 TOP BOT (k_apply TOP BOT) (falseSelector_apply TOP BOT)

theorem not_f_le_k : ¬ F ≤ K :=
  not_le_of_app2 BOT TOP (falseSelector_apply BOT TOP) (k_apply BOT TOP)

theorem not_j_le_k : ¬ J ≤ K := fun h => not_f_le_k (f_le_j.trans h)

theorem not_j_le_f : ¬ J ≤ F := fun h => not_k_le_f (k_le_j.trans h)

theorem not_f_le_i : ¬ F ≤ I :=
  not_le_of_app2 BOT TOP (falseSelector_apply BOT TOP) (by rw [identity_apply, bot_apply])

theorem not_j_le_i : ¬ J ≤ I := fun h => not_f_le_i (f_le_j.trans h)

theorem not_k_le_i : ¬ K ≤ I :=
  not_le_of_app3 I BOT TOP (by rw [k_apply, identity_apply])
    (by rw [identity_apply, identity_apply, bot_apply])

theorem not_i_le_j : ¬ I ≤ J :=
  not_le_of_app3 (box TOP) I BOT
    (by rw [identity_apply, box_apply, identity_apply, top_apply])
    (by rw [j_apply, sup_app, box_apply, bot_apply, identity_apply, sup_idem])

theorem not_i_le_k : ¬ I ≤ K := fun h => not_i_le_j (h.trans k_le_j)

theorem not_i_le_f : ¬ I ≤ F := fun h => not_i_le_j (h.trans f_le_j)

end Hstar.Observation.Behavior
