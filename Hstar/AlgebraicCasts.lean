module

public import Hstar.Boool

/-!
# Raw casts for Church-encoded algebraic data

The payload-bearing casts have verified finite definitions, an exact
admissible-pair bound, and SEMI-based rejection of inputs outside their
proper envelopes. `AlgebraicTypes.lean` completes their structural
rounding argument and proves that all three raw casts are closures.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def maaybeTransport : Term := Expr.closeFin
  ((.app (.var 4) (.app (.app (.var 2) (.app (.var 3) (.var 1)))
    (.app (.app (.const .b) (.var 3)) (.var 0))) : Expr (Fin 5)).bindFin.bindFin.bindFin.bindFin.bindFin)

def suumTransport : Term := Expr.closeFin
  ((.app (.var 4) (.app (.app (.var 2) (.app (.app (.const .b) (.var 3)) (.var 1)))
    (.app (.app (.const .b) (.var 3)) (.var 0))) : Expr (Fin 5)).bindFin.bindFin.bindFin.bindFin.bindFin)

def proodTransport : Term := Expr.closeFin
  ((.app (.var 3) (.app (.var 1)
    (.app (.app (.const .b) (.app (.const .b) (.var 2))) (.var 0))) : Expr (Fin 4)).bindFin.bindFin.bindFin.bindFin)

def rawMaaybe : Term := .app .aConstructor .maaybeTransport
def rawSuum : Term := .app .aConstructor .suumTransport
def rawProod : Term := .app .aConstructor .proodTransport

def maaybeErase : Term := Expr.closeFin
  ((.app (.app (.var 1) (.var 0)) (.app (.const .k) (.var 0)) : Expr (Fin 2)).bindFin.bindFin)

def suumErase : Term := Expr.closeFin
  ((.app (.app (.var 1) (.app (.const .k) (.var 0)))
    (.app (.const .k) (.var 0)) : Expr (Fin 2)).bindFin.bindFin)

def proodErase : Term := Expr.closeFin
  ((.app (.var 1) (.app (.const .k) (.app (.const .k) (.var 0))) : Expr (Fin 2)).bindFin.bindFin)

def inl : Term := Expr.closeFin
  ((.app (.var 1) (.var 2) : Expr (Fin 3)).bindFin.bindFin.bindFin)

def inr : Term := Expr.closeFin
  ((.app (.var 0) (.var 2) : Expr (Fin 3)).bindFin.bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

def maaybeTransport (r s : Behavior) : Behavior := app (app (Algebra.denote .maaybeTransport) r) s
def suumTransport (r s : Behavior) : Behavior := app (app (Algebra.denote .suumTransport) r) s
def proodTransport (r s : Behavior) : Behavior := app (app (Algebra.denote .proodTransport) r) s

def rawMaaybe : Behavior := Algebra.denote .rawMaaybe
def rawSuum : Behavior := Algebra.denote .rawSuum
def rawProod : Behavior := Algebra.denote .rawProod

def maaybeErase (f : Behavior) : Behavior := app (Algebra.denote .maaybeErase) f
def suumErase (f : Behavior) : Behavior := app (Algebra.denote .suumErase) f
def proodErase (f : Behavior) : Behavior := app (Algebra.denote .proodErase) f

def inl (x : Behavior) : Behavior := app (Algebra.denote .inl) x
def inr (x : Behavior) : Behavior := app (Algebra.denote .inr) x

theorem maaybeTransport_apply (r s f x y : Behavior) :
    app (app (app (maaybeTransport r s) f) x) y =
      app r (app (app f (app s x)) (Algebra.comp s y)) := by
  simp only [maaybeTransport, Term.maaybeTransport, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem suumTransport_apply (r s f x y : Behavior) :
    app (app (app (suumTransport r s) f) x) y =
      app r (app (app f (Algebra.comp s x)) (Algebra.comp s y)) := by
  simp only [suumTransport, Term.suumTransport, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem proodTransport_apply (r s f h : Behavior) :
    app (app (proodTransport r s) f) h =
      app r (app f (app (app (Algebra.denote .b) (app (Algebra.denote .b) s)) h)) := by
  simp only [proodTransport, Term.proodTransport, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem maaybeErase_apply (f z : Behavior) :
    app (maaybeErase f) z = app (app f z) (app (Algebra.denote .k) z) := by
  simp only [maaybeErase, Term.maaybeErase, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem suumErase_apply (f z : Behavior) :
    app (suumErase f) z = app (app f (app (Algebra.denote .k) z)) (app (Algebra.denote .k) z) := by
  simp only [suumErase, Term.suumErase, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem proodErase_apply (f z : Behavior) :
    app (proodErase f) z = app f (app (Algebra.denote .k) (app (Algebra.denote .k) z)) := by
  simp only [proodErase, Term.proodErase, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem inl_apply (a x y : Behavior) : app (app (inl a) x) y = app x a := by
  simp only [inl, Term.inl, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem inr_apply (a x y : Behavior) : app (app (inr a) x) y = app y a := by
  simp only [inr, Term.inr, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem rawMaaybe_le_iff (f z : Behavior) : app rawMaaybe f ≤ z ↔
    ∀ r s : Behavior, Algebra.Admissible r s → app (maaybeTransport r s) f ≤ z :=
  aConstructor_head_le_iff (Algebra.denote .maaybeTransport) [f] z

theorem rawSuum_le_iff (f z : Behavior) : app rawSuum f ≤ z ↔
    ∀ r s : Behavior, Algebra.Admissible r s → app (suumTransport r s) f ≤ z :=
  aConstructor_head_le_iff (Algebra.denote .suumTransport) [f] z

theorem rawProod_le_iff (f z : Behavior) : app rawProod f ≤ z ↔
    ∀ r s : Behavior, Algebra.Admissible r s → app (proodTransport r s) f ≤ z :=
  aConstructor_head_le_iff (Algebra.denote .proodTransport) [f] z

private theorem app_bot_eq_top {f : Behavior} (h : app f ⊥ = ⊤) : f = ⊤ := by
  apply _root_.le_top.antisymm
  apply Algebra.le_of_app_le
  intro x
  change app ⊤ x ≤ app f x
  rw [top_apply, ← h]
  exact app_mono le_rfl _root_.bot_le

private theorem comp_constant (s x : Behavior) :
    Algebra.comp s (app (Algebra.denote .k) x) = app (Algebra.denote .k) (app s x) := by
  apply ext
  intro y
  rw [comp_apply, k_apply, k_apply]

private theorem doublePost_constant (s x : Behavior) :
    app (app (Algebra.denote .b) (app (Algebra.denote .b) s))
      (app (Algebra.denote .k) (app (Algebra.denote .k) x)) =
        app (Algebra.denote .k) (app (Algebra.denote .k) (app s x)) := by
  apply ext
  intro a
  apply ext
  intro b
  change Algebra.app (Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b)
    (Algebra.app (Algebra.denote .b) s)) _) a) b = _
  rw [Algebra.b_apply, Algebra.b_apply]
  change app s (app (app (app (Algebra.denote .k) (app (Algebra.denote .k) x)) a) b) =
    app (app (app (Algebra.denote .k) (app (Algebra.denote .k) (app s x))) a) b
  rw [k_apply, k_apply, k_apply, k_apply]

theorem maaybeErase_transport (r s f : Behavior) :
    maaybeErase (app (maaybeTransport r s) f) = Algebra.comp r (Algebra.comp (maaybeErase f) s) := by
  apply ext
  intro z
  rw [maaybeErase_apply, maaybeTransport_apply, comp_constant, comp_apply, comp_apply, maaybeErase_apply]

theorem suumErase_transport (r s f : Behavior) :
    suumErase (app (suumTransport r s) f) = Algebra.comp r (Algebra.comp (suumErase f) s) := by
  apply ext
  intro z
  rw [suumErase_apply, suumTransport_apply, comp_constant, comp_apply, comp_apply, suumErase_apply]

theorem proodErase_transport (r s f : Behavior) :
    proodErase (app (proodTransport r s) f) = Algebra.comp r (Algebra.comp (proodErase f) s) := by
  apply ext
  intro z
  rw [proodErase_apply, proodTransport_apply, doublePost_constant, comp_apply, comp_apply, proodErase_apply]

private theorem maaybeErase_reflect_top (f : Behavior) (h : maaybeErase f = ⊤) : f = ⊤ := by
  have hb := congrArg (fun g => app g ⊥) h
  rw [maaybeErase_apply, k_bot, top_apply] at hb
  exact app_bot_eq_top (app_bot_eq_top hb)

private theorem suumErase_reflect_top (f : Behavior) (h : suumErase f = ⊤) : f = ⊤ := by
  have hb := congrArg (fun g => app g ⊥) h
  rw [suumErase_apply, k_bot, top_apply] at hb
  exact app_bot_eq_top (app_bot_eq_top hb)

private theorem proodErase_reflect_top (f : Behavior) (h : proodErase f = ⊤) : f = ⊤ := by
  have hb := congrArg (fun g => app g ⊥) h
  rw [proodErase_apply, k_bot, k_bot, top_apply] at hb
  exact app_bot_eq_top hb

private theorem rawCast_raise_of_erase (raw : Behavior) (cast : Behavior → Behavior → Behavior)
    (erase : Behavior → Behavior)
    (hbound : ∀ f z, app raw f ≤ z ↔ ∀ r s, Algebra.Admissible r s → app (cast r s) f ≤ z)
    (hmono : Monotone erase)
    (htransport : ∀ r s f, erase (app (cast r s) f) = Algebra.comp r (Algebra.comp (erase f) s))
    (hreflect : ∀ f, erase f = ⊤ → f = ⊤)
    (f : Behavior) (hf : ¬ erase f ≤ Algebra.denote .identity) : app raw f = ⊤ := by
  have h : app semiCandidate (erase f) ≤ erase (app raw f) := by
    rw [← semiStep_eq_semiCandidate]
    apply (semiStep_le_iff _ _).mpr
    intro p hp
    rw [← htransport]
    exact hmono ((hbound f _).mp le_rfl p.1 p.2 hp.admissible)
  rw [semiCandidate_raise hf] at h
  exact hreflect _ (_root_.le_top.antisymm h)

theorem rawMaaybe_raise {f : Behavior} (hf : ¬ maaybeErase f ≤ Algebra.denote .identity) :
    app rawMaaybe f = ⊤ :=
  rawCast_raise_of_erase rawMaaybe maaybeTransport maaybeErase rawMaaybe_le_iff
    (fun _ _ h => app_mono le_rfl h) maaybeErase_transport maaybeErase_reflect_top f hf

theorem rawSuum_raise {f : Behavior} (hf : ¬ suumErase f ≤ Algebra.denote .identity) :
    app rawSuum f = ⊤ :=
  rawCast_raise_of_erase rawSuum suumTransport suumErase rawSuum_le_iff
    (fun _ _ h => app_mono le_rfl h) suumErase_transport suumErase_reflect_top f hf

theorem rawProod_raise {f : Behavior} (hf : ¬ proodErase f ≤ Algebra.denote .identity) :
    app rawProod f = ⊤ :=
  rawCast_raise_of_erase rawProod proodTransport proodErase rawProod_le_iff
    (fun _ _ h => app_mono le_rfl h) proodErase_transport proodErase_reflect_top f hf

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

def maaybeEnvelope : Behavior := Algebra.denote .k ⊔ inr ⊤
def suumEnvelope : Behavior := inl ⊤ ⊔ inr ⊤
def proodEnvelope : Behavior := Algebra.pair ⊤ ⊤

theorem maaybeEnvelope_apply (x y : Behavior) : app (app maaybeEnvelope x) y = x ⊔ app y ⊤ := by
  rw [maaybeEnvelope, sup_app, sup_app, k_apply, inr_apply]

theorem suumEnvelope_apply (x y : Behavior) : app (app suumEnvelope x) y = app x ⊤ ⊔ app y ⊤ := by
  rw [suumEnvelope, sup_app, sup_app, inl_apply, inr_apply]

theorem proodEnvelope_apply (h : Behavior) : app proodEnvelope h = app (app h ⊤) ⊤ := pair_apply _ _ _

private theorem le_constant_of_top {f z : Behavior} (h : app f ⊤ ≤ z) :
    f ≤ app (Algebra.denote .k) z := by
  apply Algebra.le_of_app_le
  intro x
  change app f x ≤ app (app (Algebra.denote .k) z) x
  rw [k_apply]
  exact (app_mono le_rfl _root_.le_top).trans h

private theorem le_doubleConstant_of_top {f z : Behavior} (h : app (app f ⊤) ⊤ ≤ z) :
    f ≤ app (Algebra.denote .k) (app (Algebra.denote .k) z) := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app f x) y ≤ app (app (app (Algebra.denote .k) (app (Algebra.denote .k) z)) x) y
  rw [k_apply, k_apply]
  exact (app_mono (app_mono le_rfl _root_.le_top) _root_.le_top).trans h

theorem maaybeErase_le_identity_iff (f : Behavior) :
    maaybeErase f ≤ Algebra.denote .identity ↔ f ≤ maaybeEnvelope := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    apply Algebra.le_of_app_le
    intro y
    change app (app f x) y ≤ app (app maaybeEnvelope x) y
    rw [maaybeEnvelope_apply]
    have hy : y ≤ app (Algebra.denote .k) (x ⊔ app y ⊤) := le_constant_of_top le_sup_right
    have he := app_mono h (le_refl (x ⊔ app y ⊤))
    rw [maaybeErase_apply, identity_apply] at he
    exact (app_mono (app_mono le_rfl le_sup_left) hy).trans he
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (maaybeErase f) z ≤ app (Algebra.denote .identity) z
    rw [maaybeErase_apply, identity_apply]
    have he := app_mono (app_mono h (le_refl z)) (le_refl (app (Algebra.denote .k) z))
    simpa only [maaybeEnvelope_apply, k_apply, sup_idem] using he

theorem suumErase_le_identity_iff (f : Behavior) :
    suumErase f ≤ Algebra.denote .identity ↔ f ≤ suumEnvelope := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    apply Algebra.le_of_app_le
    intro y
    change app (app f x) y ≤ app (app suumEnvelope x) y
    rw [suumEnvelope_apply]
    have hx : x ≤ app (Algebra.denote .k) (app x ⊤ ⊔ app y ⊤) := le_constant_of_top le_sup_left
    have hy : y ≤ app (Algebra.denote .k) (app x ⊤ ⊔ app y ⊤) := le_constant_of_top le_sup_right
    have he := app_mono h (le_refl (app x ⊤ ⊔ app y ⊤))
    rw [suumErase_apply, identity_apply] at he
    exact (app_mono (app_mono le_rfl hx) hy).trans he
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (suumErase f) z ≤ app (Algebra.denote .identity) z
    rw [suumErase_apply, identity_apply]
    have he := app_mono (app_mono h (le_refl (app (Algebra.denote .k) z)))
      (le_refl (app (Algebra.denote .k) z))
    simpa only [suumEnvelope_apply, k_apply, sup_idem] using he

theorem proodErase_le_identity_iff (f : Behavior) :
    proodErase f ≤ Algebra.denote .identity ↔ f ≤ proodEnvelope := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro k
    change app f k ≤ app proodEnvelope k
    rw [proodEnvelope_apply]
    have hk : k ≤ app (Algebra.denote .k) (app (Algebra.denote .k) (app (app k ⊤) ⊤)) :=
      le_doubleConstant_of_top le_rfl
    have he := app_mono h (le_refl (app (app k ⊤) ⊤))
    rw [proodErase_apply, identity_apply] at he
    exact (app_mono le_rfl hk).trans he
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (proodErase f) z ≤ app (Algebra.denote .identity) z
    rw [proodErase_apply, identity_apply]
    have he := app_mono h (le_refl (app (Algebra.denote .k) (app (Algebra.denote .k) z)))
    simpa only [proodEnvelope_apply, k_apply] using he

theorem rawMaaybe_raise_of_not_le_envelope {f : Behavior} (hf : ¬ f ≤ maaybeEnvelope) :
    app rawMaaybe f = ⊤ := rawMaaybe_raise (fun h => hf ((maaybeErase_le_identity_iff f).mp h))

theorem rawSuum_raise_of_not_le_envelope {f : Behavior} (hf : ¬ f ≤ suumEnvelope) :
    app rawSuum f = ⊤ := rawSuum_raise (fun h => hf ((suumErase_le_identity_iff f).mp h))

theorem rawProod_raise_of_not_le_envelope {f : Behavior} (hf : ¬ f ≤ proodEnvelope) :
    app rawProod f = ⊤ := rawProod_raise (fun h => hf ((proodErase_le_identity_iff f).mp h))

/-- Retractions distribute on these section outputs by admissibility. -/
private theorem retract_join_sections_le {r s : Behavior} (hadm : Algebra.Admissible r s)
    (x y : Behavior) : app r (app s x ⊔ app s y) ≤ x ⊔ y := by
  rw [admissible_join_section hadm]
  exact sup_le_sup ((Algebra.admissible_iff r s).mp hadm x) ((Algebra.admissible_iff r s).mp hadm y)

theorem maaybeTransport_envelope {r s : Behavior} (hadm : Algebra.Admissible r s) :
    app (maaybeTransport r s) maaybeEnvelope ≤ maaybeEnvelope := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (maaybeTransport r s) maaybeEnvelope) x) y ≤ app (app maaybeEnvelope x) y
  rw [maaybeTransport_apply, maaybeEnvelope_apply, maaybeEnvelope_apply, comp_apply]
  exact retract_join_sections_le hadm x (app y ⊤)

theorem suumTransport_envelope {r s : Behavior} (hadm : Algebra.Admissible r s) :
    app (suumTransport r s) suumEnvelope ≤ suumEnvelope := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (suumTransport r s) suumEnvelope) x) y ≤ app (app suumEnvelope x) y
  rw [suumTransport_apply, suumEnvelope_apply, suumEnvelope_apply, comp_apply, comp_apply]
  exact retract_join_sections_le hadm (app x ⊤) (app y ⊤)

theorem proodTransport_envelope {r s : Behavior} (hadm : Algebra.Admissible r s) :
    app (proodTransport r s) proodEnvelope ≤ proodEnvelope := by
  apply Algebra.le_of_app_le
  intro h
  change app (app (proodTransport r s) proodEnvelope) h ≤ app proodEnvelope h
  rw [proodTransport_apply, proodEnvelope_apply, proodEnvelope_apply]
  change app r (Algebra.app (Algebra.app
    (Algebra.app (Algebra.app (Algebra.denote .b) (Algebra.app (Algebra.denote .b) s)) h) ⊤) ⊤) ≤ _
  rw [Algebra.b_apply, Algebra.b_apply]
  exact (Algebra.admissible_iff r s).mp hadm _

theorem rawMaaybe_le_envelope {f : Behavior} (hf : f ≤ maaybeEnvelope) :
    app rawMaaybe f ≤ maaybeEnvelope := by
  apply (rawMaaybe_le_iff _ _).mpr
  intro r s hadm
  exact (app_mono le_rfl hf).trans (maaybeTransport_envelope hadm)

theorem rawSuum_le_envelope {f : Behavior} (hf : f ≤ suumEnvelope) :
    app rawSuum f ≤ suumEnvelope := by
  apply (rawSuum_le_iff _ _).mpr
  intro r s hadm
  exact (app_mono le_rfl hf).trans (suumTransport_envelope hadm)

theorem rawProod_le_envelope {f : Behavior} (hf : f ≤ proodEnvelope) :
    app rawProod f ≤ proodEnvelope := by
  apply (rawProod_le_iff _ _).mpr
  intro r s hadm
  exact (app_mono le_rfl hf).trans (proodTransport_envelope hadm)

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

theorem doublePost_apply (s h x y : Behavior) :
    app (app (app (app (Algebra.denote .b) (app (Algebra.denote .b) s)) h) x) y =
      app s (app (app h x) y) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b)
    (Algebra.app (Algebra.denote .b) s)) h) x) y = _
  rw [Algebra.b_apply, Algebra.b_apply]
  rfl

private theorem doublePost_identity (h : Behavior) :
    app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .identity))) h = h := by
  apply ext
  intro x
  apply ext
  intro y
  rw [doublePost_apply, identity_apply]

theorem rawMaaybe_extensive (f : Behavior) : f ≤ app rawMaaybe f := by
  have h := (rawMaaybe_le_iff f _).mp le_rfl _ _ Algebra.admissible_identity
  have he : app (maaybeTransport (Algebra.denote .identity) (Algebra.denote .identity)) f = f := by
    apply ext
    intro x
    apply ext
    intro y
    rw [maaybeTransport_apply, identity_apply, identity_apply, Algebra.identity_comp]
  rwa [he] at h

theorem rawSuum_extensive (f : Behavior) : f ≤ app rawSuum f := by
  have h := (rawSuum_le_iff f _).mp le_rfl _ _ Algebra.admissible_identity
  have he : app (suumTransport (Algebra.denote .identity) (Algebra.denote .identity)) f = f := by
    apply ext
    intro x
    apply ext
    intro y
    rw [suumTransport_apply, identity_apply, Algebra.identity_comp, Algebra.identity_comp]
  rwa [he] at h

theorem rawProod_extensive (f : Behavior) : f ≤ app rawProod f := by
  have h := (rawProod_le_iff f _).mp le_rfl _ _ Algebra.admissible_identity
  have he : app (proodTransport (Algebra.denote .identity) (Algebra.denote .identity)) f = f := by
    apply ext
    intro k
    rw [proodTransport_apply, identity_apply, doublePost_identity]
  rwa [he] at h

/-- Covariance of an actual finite constructor join in its answer type. -/
def MaaybeNatural (f : Behavior) : Prop := ∀ s x y : Behavior,
  app (app f (app s x)) (Algebra.comp s y) ≤ app s (app (app f x) y)

def SuumNatural (f : Behavior) : Prop := ∀ s x y : Behavior,
  app (app f (Algebra.comp s x)) (Algebra.comp s y) ≤ app s (app (app f x) y)

def ProodNatural (f : Behavior) : Prop := ∀ s h : Behavior,
  app f (app (app (Algebra.denote .b) (app (Algebra.denote .b) s)) h) ≤ app s (app f h)

private theorem sup_maps_le (s x y : Behavior) : app s x ⊔ app s y ≤ app s (x ⊔ y) :=
  sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem MaaybeNatural.bot : MaaybeNatural ⊥ := by
  intro s x y
  rw [bot_apply, bot_apply]
  exact _root_.bot_le

theorem MaaybeNatural.none : MaaybeNatural (Algebra.denote .k) := by
  intro s x y
  rw [k_apply, k_apply]

theorem MaaybeNatural.some (a : Behavior) : MaaybeNatural (inr a) := by
  intro s x y
  rw [inr_apply, inr_apply, comp_apply]

theorem MaaybeNatural.sup {f g : Behavior} (hf : MaaybeNatural f) (hg : MaaybeNatural g) :
    MaaybeNatural (f ⊔ g) := by
  intro s x y
  rw [sup_app, sup_app, sup_app, sup_app]
  exact (sup_le_sup (hf s x y) (hg s x y)).trans (sup_maps_le s _ _)

theorem SuumNatural.bot : SuumNatural ⊥ := by
  intro s x y
  rw [bot_apply, bot_apply]
  exact _root_.bot_le

theorem SuumNatural.inl (a : Behavior) : SuumNatural (inl a) := by
  intro s x y
  rw [inl_apply, inl_apply, comp_apply]

theorem SuumNatural.inr (a : Behavior) : SuumNatural (inr a) := by
  intro s x y
  rw [inr_apply, inr_apply, comp_apply]

theorem SuumNatural.sup {f g : Behavior} (hf : SuumNatural f) (hg : SuumNatural g) :
    SuumNatural (f ⊔ g) := by
  intro s x y
  rw [sup_app, sup_app, sup_app, sup_app]
  exact (sup_le_sup (hf s x y) (hg s x y)).trans (sup_maps_le s _ _)

theorem ProodNatural.bot : ProodNatural ⊥ := by
  intro s h
  rw [bot_apply]
  exact _root_.bot_le

theorem ProodNatural.pair (a b : Behavior) : ProodNatural (Algebra.pair a b) := by
  intro s h
  rw [pair_apply, pair_apply, doublePost_apply]

theorem ProodNatural.sup {f g : Behavior} (hf : ProodNatural f) (hg : ProodNatural g) :
    ProodNatural (f ⊔ g) := by
  intro s h
  rw [sup_app, sup_app]
  exact (sup_le_sup (hf s h) (hg s h)).trans (sup_maps_le s _ _)

theorem MaaybeNatural.fixed {f : Behavior} (hf : MaaybeNatural f) : app rawMaaybe f = f := by
  apply le_antisymm ?_ (rawMaaybe_extensive f)
  apply (rawMaaybe_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (maaybeTransport r s) f) x) y ≤ app (app f x) y
  rw [maaybeTransport_apply]
  exact (app_mono le_rfl (hf s x y)).trans ((Algebra.admissible_iff r s).mp hadm _)

theorem SuumNatural.fixed {f : Behavior} (hf : SuumNatural f) : app rawSuum f = f := by
  apply le_antisymm ?_ (rawSuum_extensive f)
  apply (rawSuum_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (suumTransport r s) f) x) y ≤ app (app f x) y
  rw [suumTransport_apply]
  exact (app_mono le_rfl (hf s x y)).trans ((Algebra.admissible_iff r s).mp hadm _)

theorem ProodNatural.fixed {f : Behavior} (hf : ProodNatural f) : app rawProod f = f := by
  apply le_antisymm ?_ (rawProod_extensive f)
  apply (rawProod_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro h
  change app (app (proodTransport r s) f) h ≤ app f h
  rw [proodTransport_apply]
  exact (app_mono le_rfl (hf s h)).trans ((Algebra.admissible_iff r s).mp hadm _)

end Hstar.Observation.Behavior

namespace Hstar.Term

/-- Retain a section inside a payload while cancelling it at the result. -/
def maaybePayload : Term := Expr.closeFin
  ((.app (.var 0) (.app (.var 2) (.var 1)) : Expr (Fin 3)).bindFin.bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

theorem maaybePayload_apply (s x y : Behavior) :
    app (app (app (Algebra.denote .maaybePayload) s) x) y = app y (app s x) := by
  simp only [Term.maaybePayload, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

/-- A payload depending on the abstract NONE argument is rounded up to TOP.
This uses one exact pair for the whole observation, including payload uses. -/
theorem rawMaaybe_continuation : app rawMaaybe continuation = inr ⊤ := by
  apply le_antisymm
  · apply (rawMaaybe_le_iff _ _).mpr
    intro r s hadm
    apply Algebra.le_of_app_le
    intro x
    apply Algebra.le_of_app_le
    intro y
    change app (app (app (maaybeTransport r s) continuation) x) y ≤ app (app (inr ⊤) x) y
    rw [maaybeTransport_apply, continuation_apply, comp_apply, inr_apply]
    exact ((Algebra.admissible_iff r s).mp hadm _).trans (app_mono le_rfl _root_.le_top)
  · have ht : app (Algebra.denote .maaybePayload) ⊤ = inr ⊤ := by
      apply ext
      intro x
      apply ext
      intro y
      rw [maaybePayload_apply, top_apply, inr_apply]
    rw [← ht]
    apply le_of_exact_sections
    intro p hp he
    have hb := (rawMaaybe_le_iff continuation _).mp le_rfl p.1 p.2 hp.admissible
    have hc : app (Algebra.denote .maaybePayload) p.2 = app (maaybeTransport p.1 p.2) continuation := by
      apply ext
      intro x
      apply ext
      intro y
      rw [maaybePayload_apply, maaybeTransport_apply, continuation_apply, comp_apply]
      have hh := congrArg (fun f => app f (app y (app p.2 x))) he
      simpa only [comp_apply, identity_apply] using hh.symm
    exact hc.le.trans hb

end Hstar.Observation.Behavior
