module

public import Hstar.KappaDomain.ExtSeparated

/-!
# Quantification, choice and quotients

Decode the two closed Boolean graphs before using the powerset operators.
Only the answers are projected back to the retract.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

variable (K : KappaCard.{u}) {A : Set K.ExtDomain} {p q x : K.ExtDomain}

def TotalBoolE (A : Set K.ExtDomain) (p : K.ExtDomain) :=
  ∀ a ∈ A, K.appE p a = K.combK_E ∨ K.appE p a = K.combF_E

noncomputable def decodeBool := K.chiFun K.isKappaSepE_boolSetE {K.combK_E.val}

noncomputable def decodePred := K.app K.combB K.decodeBool

lemma decode_true (h : K.appE p x = K.combK_E) :
    K.app (K.app K.decodePred p.val) x.val = K.combK := by
  rw [decodePred, K.app_combB, K.app_compose]
  change K.app K.decodeBool (K.appE p x).val = _
  rw [h]
  exact K.app_chiFun_mem _ ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩ rfl

lemma decode_false (h : K.appE p x = K.combF_E) :
    K.app (K.app K.decodePred p.val) x.val = K.combF := by
  rw [decodePred, K.app_combB, K.app_compose]
  change K.app K.decodeBool (K.appE p x).val = _
  rw [h]
  exact K.app_chiFun_not_mem _ ⟨_, Set.mem_insert _ _, rfl⟩
    (fun he => K.combK_E_ne_combF_E (Subtype.ext (Eq.symm he)))

lemma decode_total (h : K.TotalBoolE A p) :
    K.TotalBool (K.underlying A) (K.app K.decodePred p.val) := by
  rintro _ ⟨a, ha, rfl⟩
  exact (h _ ha).imp (K.decode_true (p := p) (x := a)) (K.decode_false (p := p) (x := a))

noncomputable def forallOpE (A : Set K.ExtDomain) :=
  K.toExt (K.compose (K.forallOp (K.underlying A)) K.decodePred)

noncomputable def epsOpE (A : Set K.ExtDomain) (d : K.ExtDomain) :=
  K.toExt (K.compose (K.epsOp (K.underlying A) d.val) K.decodePred)

variable (hc : #A < K.κ)
include hc

theorem appE_forallOpE_true (h : ∀ a ∈ A, K.appE p a = K.combK_E) :
    K.appE (K.forallOpE A) p = K.combK_E := by
  rw [forallOpE, K.appE_toExt, K.app_compose]
  apply congrArg K.toExt
  apply K.app_forallOp_true (show #(K.underlying A) < K.κ from mk_image_le.trans_lt hc)
  rintro _ ⟨a, ha, rfl⟩
  exact K.decode_true (h a ha)

theorem appE_forallOpE_false (hx : x ∈ A) (h : K.appE p x = K.combF_E) :
    K.appE (K.forallOpE A) p = K.combF_E := by
  rw [forallOpE, K.appE_toExt, K.app_compose,
    K.app_forallOp_false (show #(K.underlying A) < K.κ from mk_image_le.trans_lt hc) ⟨x, hx, rfl⟩ (K.decode_false h)]
  rfl

theorem epsOpE_exists (hp : K.TotalBoolE A p) (he : ∃ a ∈ A, K.appE p a = K.combK_E) :
    ∃ a ∈ A, K.appE p a = K.combK_E ∧ ∀ d, K.appE (K.epsOpE A d) p = a := by
  obtain ⟨b, hb, h⟩ := he
  let S := {a : K.underlying A | K.app (K.app K.decodePred p.val) a.val = K.combK}
  have hs : S.Nonempty := ⟨⟨_, b, hb, rfl⟩, K.decode_true h⟩
  let wf := (WellOrderingRel.isWellOrder (α := K.underlying A)).wf
  have hm : wf.min S hs ∈ S := wf.min_mem _ hs
  obtain ⟨a, ha, heq⟩ := (wf.min S hs).property
  refine ⟨a, ha, (hp a ha).resolve_right ?_, ?_⟩
  · intro hn
    have hf := K.decode_false hn
    rw [heq] at hf
    exact K.combK_ne_combF (Eq.trans (Eq.symm hm) hf)
  · intro d
    rw [epsOpE, K.appE_toExt, K.app_compose,
      K.app_epsOp_exists (show #(K.underlying A) < K.κ from mk_image_le.trans_lt hc) _ (K.decode_total hp) hs]
    exact (congrArg K.toExt heq.symm).trans (K.toExt_val a)

theorem epsOpE_none (d : K.ExtDomain) (h : ∀ a ∈ A, K.appE p a = K.combF_E) :
    K.appE (K.epsOpE A d) p = d := by
  rw [epsOpE, K.appE_toExt, K.app_compose, K.app_epsOp_none (show #(K.underlying A) < K.κ from mk_image_le.trans_lt hc),
    K.toExt_val]
  rintro _ ⟨a, ha, rfl⟩
  exact K.decode_false (h a ha)

theorem epsOpE_ext (d : K.ExtDomain) (hp : K.TotalBoolE A p)
    (h : ∀ a ∈ A, K.appE p a = K.appE q a) :
    K.appE (K.epsOpE A d) p = K.appE (K.epsOpE A d) q := by
  rw [epsOpE, K.appE_toExt, K.appE_toExt, K.app_compose, K.app_compose]
  apply congrArg K.toExt
  apply K.app_epsOp_ext (show #(K.underlying A) < K.κ from mk_image_le.trans_lt hc) _ (K.decode_total hp)
  rintro _ ⟨a, ha, rfl⟩
  rw [decodePred, K.app_combB, K.app_combB, K.app_compose, K.app_compose]
  exact congrArg (fun t : K.ExtDomain => K.app K.decodeBool t.val) (h a ha)

omit hc

variable (hA : K.IsKappaSepE A) (R : K.ExtDomain → K.ExtDomain → Prop)

noncomputable def qmkOpE :=
  K.extFunE hA fun a => K.appE (K.epsOpE A ⊥) (K.chiFunE hA {b | Relation.EqvGen R a b})

def quotSetE := {x ∈ A | K.appE (K.qmkOpE hA R) x = x}

theorem isKappaSepE_quotSetE : K.IsKappaSepE (K.quotSetE hA R) :=
  IsKappaSepE.mono hA fun _ h => h.1

theorem quot_soundE {y : K.ExtDomain} (hx : x ∈ A) (hy : y ∈ A) (h : R x y) :
    K.appE (K.qmkOpE hA R) x = K.appE (K.qmkOpE hA R) y := by
  have he : {z | Relation.EqvGen R x z} = {z | Relation.EqvGen R y z} := by
    ext z
    exact ⟨fun g => .trans _ _ _ (.symm _ _ (.rel _ _ h)) g,
      fun g => .trans _ _ _ (.rel _ _ h) g⟩
  rw [qmkOpE, K.appE_extFunE hA _ hx, K.appE_extFunE hA _ hy, he]

include hc

theorem card_quotSetE : #(K.quotSetE hA R) < K.κ :=
  (mk_le_mk_of_subset fun _ h => h.1).trans_lt hc

theorem quot_choiceE (hx : x ∈ A) :
    ∃ a ∈ A, Relation.EqvGen R x a ∧ ∀ d,
      K.appE (K.epsOpE A d) (K.chiFunE hA {b | Relation.EqvGen R x b}) = a := by
  have ht : K.TotalBoolE A (K.chiFunE hA {b | Relation.EqvGen R x b}) := by
    intro b hb
    by_cases h : Relation.EqvGen R x b
    · exact .inl (K.appE_chiFunE_mem hA hb h)
    · exact .inr (K.appE_chiFunE_not_mem hA hb h)
  obtain ⟨a, ha, hp, he⟩ := K.epsOpE_exists hc ht
    ⟨x, hx, K.appE_chiFunE_mem hA hx (Relation.EqvGen.refl _)⟩
  refine ⟨a, ha, ?_, he⟩
  by_contra hn
  exact K.combK_E_ne_combF_E (hp.symm.trans (K.appE_chiFunE_not_mem hA ha hn))

theorem quot_liftE (f : K.ExtDomain → K.ExtDomain)
    (hf : ∀ a b, R a b → f a = f b) (hx : x ∈ A) :
    f (K.appE (K.qmkOpE hA R) x) = f x := by
  obtain ⟨a, ha, h, he⟩ := K.quot_choiceE hc hA R hx
  rw [qmkOpE, K.appE_extFunE hA _ hx, he]
  clear he hx ha
  symm
  induction h with
  | rel a b hab => exact hf a b hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Hstar.KappaDomain.KappaCard
