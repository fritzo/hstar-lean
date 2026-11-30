module

public import Hstar.Mask.Replace

/-!
# Deep hereditary masks retain every finite successful computation

Three mask layers per source head step suffice, including independently
masked stack arguments and duplication. This proves observation retention;
it does not prove that masked compositions normalize.
-/

@[expose] public section

namespace Hstar.Observation

open Behavior (applyList MaskRank)

private theorem s_at (f g x : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) f) g) x = Behavior.app (Behavior.app f x) (Behavior.app g x) := Algebra.s_apply _ _ _
private theorem b_at (f g x : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) f) g) x = Behavior.app f (Behavior.app g x) := Algebra.b_apply _ _ _
private theorem w_at (f x : Behavior) :
    Behavior.app (Behavior.app (Algebra.denote .w) f) x = Behavior.app (Behavior.app f x) x := Algebra.w_apply _ _

theorem Within.mask_observe (fuel : Nat) :
    ∀ {t : Code} {xs : List Code}, Within fuel t xs →
      ∀ {u : Behavior} {ys : List Behavior}, MaskReplace (3 * fuel) t u →
        List.Forall₂ (MaskReplace (3 * fuel)) xs ys → applyList u ys = ⊤ := by
  induction fuel with
  | zero => intro t xs h; cases h
  | succ fuel ih =>
    intro t xs hsource u ys hu hs
    cases hsource with
    | top =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      change applyList (Behavior.app p ⊤) ys = ⊤
      rw [hp.top, Behavior.applyList_top]
    | app hw =>
      obtain ⟨p, g, y, hp, hf, hx, rfl⟩ := hu.app_view
      let q := Behavior.projectionArrow (Algebra.denote .identity) p
      have hq : MaskRank (3 * fuel) q :=
        (MaskRank.arrow (MaskRank.identity (3 * fuel)) (hp.antitone (by omega))).down
      have hf' := MaskReplace.mask hq (hf.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
      have hh := ih hw hf' (.cons (hx.antitone (by omega)) (MaskReplace.list_antitone hs (by omega)))
      change applyList (Behavior.app (Behavior.app q g) y) ys = ⊤ at hh
      rw [Behavior.projectionArrow_apply, Behavior.identity_apply] at hh
      exact hh
    | k hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 2 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d _ hd =>
          cases hs with | cons hx hs => cases hs with | cons _ hs =>
            change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a (Behavior.projectionArrow c d))
              (Algebra.denote .k)) _) _) _ = ⊤
            rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, Behavior.k_apply]
            exact ih hw (.mask hd (.mask ha.down (hx.antitone (by omega))))
              (MaskReplace.list_antitone hs (by omega))
    | i hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 1 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hs with | cons hx hs =>
          rw [Behavior.primitive_i_eq]
          change applyList (Behavior.app (Behavior.app (Behavior.projectionArrow a b) (Algebra.denote .identity)) _) _ = ⊤
          rw [Behavior.projectionArrow_apply, Behavior.identity_apply]
          exact ih hw (.mask hb (.mask ha (hx.antitone (by omega))))
            (MaskReplace.list_antitone hs (by omega))
    | s hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 3 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d hc hd =>
          cases hd with | @arrow _ e h he hh =>
            cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
              change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a
                (Behavior.projectionArrow c (Behavior.projectionArrow e h))) (Algebra.denote .s)) _) _) _) _ = ⊤
              rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, s_at]
              have hfa := MaskReplace.mask (ha.antitone (show 3 * fuel ≤ 3 * fuel + 2 by omega))
                (hf.antitone (by omega))
              have hgc := MaskReplace.mask hc.down (hg.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
              have hxe := MaskReplace.mask he (hx.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
              exact ih hw (.mask hh (.app (.app hfa hxe) (.app hgc hxe)))
                (MaskReplace.list_antitone hs (by omega))
    | b hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 3 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d hc hd =>
          cases hd with | @arrow _ e h he hh =>
            cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
              rw [Behavior.primitive_b_eq]
              change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a
                (Behavior.projectionArrow c (Behavior.projectionArrow e h))) (Algebra.denote .b)) _) _) _) _ = ⊤
              rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, b_at]
              have hfa := MaskReplace.mask (ha.antitone (show 3 * fuel ≤ 3 * fuel + 2 by omega))
                (hf.antitone (by omega))
              have hgc := MaskReplace.mask hc.down (hg.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
              have hxe := MaskReplace.mask he (hx.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
              exact ih hw (.mask hh (.app hfa (.app hgc hxe)))
                (MaskReplace.list_antitone hs (by omega))
    | w hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 2 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d hc hd =>
          cases hs with | cons hf hs => cases hs with | cons hx hs =>
            rw [Behavior.primitive_w_eq]
            change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a (Behavior.projectionArrow c d))
              (Algebra.denote .w)) _) _) _ = ⊤
            rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply, w_at]
            have hfa := MaskReplace.mask ha.down (hf.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
            have hxc := MaskReplace.mask hc (hx.antitone (show 3 * fuel ≤ 3 * (fuel + 1) by omega))
            exact ih hw (.mask hd (.app (.app hfa hxc) hxc)) (MaskReplace.list_antitone hs (by omega))
    | j_left hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 2 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d hc hd =>
          cases hs with | @cons _ x _ _ hx hs => cases hs with | @cons _ y _ ys _ hs =>
            change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a (Behavior.projectionArrow c d))
              (Algebra.denote .j)) x) y) ys = ⊤
            rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply]
            change applyList (Behavior.app d (Behavior.app a x ⊔ Behavior.app c y)) ys = ⊤
            have hh := ih hw (.mask hd (.mask ha.down (hx.antitone (by omega))))
              (MaskReplace.list_antitone hs (by omega))
            apply _root_.le_top.antisymm
            rw [← hh]
            exact Behavior.applyList_mono (Behavior.app_mono le_rfl le_sup_left) ys
    | j_right hw =>
      obtain ⟨p, hp, rfl⟩ := hu.atomic_view (by intro f x he; cases he)
      have hp' := hp.antitone (show 3 * fuel + 2 ≤ 3 * (fuel + 1) by omega)
      cases hp' with | @arrow _ a b ha hb =>
        cases hb with | @arrow _ c d hc hd =>
          cases hs with | @cons _ x _ _ _ hs => cases hs with | @cons _ y _ ys hy hs =>
            change applyList (Behavior.app (Behavior.app (Behavior.app (Behavior.projectionArrow a (Behavior.projectionArrow c d))
              (Algebra.denote .j)) x) y) ys = ⊤
            rw [Behavior.projectionArrow_apply, Behavior.projectionArrow_apply]
            change applyList (Behavior.app d (Behavior.app a x ⊔ Behavior.app c y)) ys = ⊤
            have hh := ih hw (.mask hd (.mask hc (hy.antitone (by omega))))
              (MaskReplace.list_antitone hs (by omega))
            apply _root_.le_top.antisymm
            rw [← hh]
            exact Behavior.applyList_mono (Behavior.app_mono le_rfl le_sup_right) ys

end Hstar.Observation
