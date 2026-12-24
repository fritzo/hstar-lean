module

public import Hstar.KappaDomain.ExtRules

/-! # Closed terms, bracket abstraction and Curry's fixed point in the retract -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

/-- A common universe interprets the four typed operations. The levels
select valid codes and the choice default is specified at each code. -/
structure Assignment (K : KappaCard.{u}) where
  U : K.TarskiUniverseE
  level : ℕ → U.codes
  fallback : K.ExtDomain → K.ExtDomain

variable {K : KappaCard.{u}} (M : K.Assignment)

/-- The assignment parameter fixes the interpretation of the primitive operations. -/
inductive SkjlTerm (M : K.Assignment) where
  | s | k | j | restrict | forall_ | eq_ | eps_ | univ
  | app (f x : SkjlTerm M)

namespace SkjlTerm

variable {M}

noncomputable def denote : SkjlTerm M → K.ExtDomain
  | .s => K.combS_E
  | .k => K.combK_E
  | .j => K.combJ_E
  | .restrict => M.U.uniformRestrict
  | .forall_ => M.U.uniformForall
  | .eq_ => M.U.uniformEq
  | .eps_ => M.U.uniformEps M.fallback
  | .univ => M.U.univOp M.level
  | .app f x => K.appE f.denote x.denote

theorem denote_app (f x : SkjlTerm M) : (app f x).denote = K.appE f.denote x.denote := rfl

def I : SkjlTerm M := app (app s k) k
def F : SkjlTerm M := app k I
def B : SkjlTerm M := app (app s (app k s)) k
def C : SkjlTerm M := app (app s (app (app B B) s)) (app k k)
def W : SkjlTerm M := app (app C s) I

theorem denote_I : (I : SkjlTerm M).denote = K.combI_E := by
  apply K.extE
  intro x
  change K.appE (K.subsE K.combK_E K.combK_E) x = _
  rw [K.appE_combS, K.appE_combK, K.appE_combI]

theorem denote_F : (F : SkjlTerm M).denote = K.combF_E := by
  rw [F, denote_app, denote_I]
  apply K.extE
  intro x
  apply K.extE
  intro y
  rw [denote, K.appE_combK, K.appE_combI, K.appE_combF]

theorem denote_B : (B : SkjlTerm M).denote = K.combB_E := by
  apply K.extE
  intro f
  change K.appE (K.subsE (K.appE K.combK_E K.combS_E) K.combK_E) f = _
  rw [K.appE_combS, K.appE_combK]
  apply K.extE
  intro g
  apply K.extE
  intro x
  change K.appE (K.subsE (K.appE K.combK_E f) g) x = K.appE (K.composeE f g) x
  rw [K.appE_combS, K.appE_combK, K.appE_combB]

theorem denote_C : (C : SkjlTerm M).denote = K.combC_E := by
  simp only [C, denote_app, denote_B, denote]
  apply K.extE
  intro f
  change K.appE (K.subsE (K.composeE K.combB_E K.combS_E)
    (K.appE K.combK_E K.combK_E)) f = _
  rw [K.appE_combS, K.appE_combB, K.appE_combK]
  apply K.extE
  intro y
  apply K.extE
  intro x
  change K.appE (K.appE (K.composeE (K.appE K.combS_E f) K.combK_E) y) x =
    K.appE (K.tranE f y) x
  rw [K.appE_combB, K.appE_combC]
  exact (K.appE_combS f _ x).trans (by rw [K.appE_combK])

theorem denote_W : (W : SkjlTerm M).denote = K.combW_E := by
  rw [W, denote_app, denote_app, denote_C, denote_I]
  rfl

/-- One variable, with arbitrary duplication or erasure. -/
inductive Context (M : K.Assignment) where
  | hole
  | const (t : SkjlTerm M)
  | app (f x : Context M)

namespace Context

def plug (t : SkjlTerm M) : Context M → SkjlTerm M
  | .hole => t
  | .const a => a
  | .app f x => .app (plug t f) (plug t x)

noncomputable def eval (a : K.ExtDomain) : Context M → K.ExtDomain
  | .hole => a
  | .const t => t.denote
  | .app f x => K.appE (eval a f) (eval a x)

def bracketAbs : Context M → SkjlTerm M
  | .hole => I
  | .const t => .app k t
  | .app f x => .app (.app s f.bracketAbs) x.bracketAbs

theorem eval_bracketAbs (c : Context M) (a : K.ExtDomain) :
    K.appE c.bracketAbs.denote a = c.eval a := by
  induction c with
  | hole => rw [bracketAbs, denote_I, K.appE_combI, eval]
  | const t => exact K.appE_combK _ _
  | app f x hf hx =>
    change K.appE (K.subsE f.bracketAbs.denote x.bracketAbs.denote) a = _
    rw [K.appE_combS, hf, hx, eval]

theorem denote_plug (c : Context M) (t : SkjlTerm M) :
    (c.plug t).denote = c.eval t.denote := by
  induction c with
  | hole | const => rfl
  | app f x hf hx => rw [plug, denote_app, hf, hx, eval]

theorem bracketAbs_spec (c : Context M) (t : SkjlTerm M) :
    (SkjlTerm.app c.bracketAbs t).denote = (c.plug t).denote := by
  rw [denote_app, eval_bracketAbs, denote_plug]

end Context

def dup : SkjlTerm M := app W I

def Y : SkjlTerm M :=
  Context.bracketAbs (.app (.const dup) (.app (.app (.const B) .hole) (.const dup)))

def bot : SkjlTerm M := app Y I
def cap : SkjlTerm M := app Y j

theorem app_dup (x : K.ExtDomain) :
    K.appE (dup : SkjlTerm M).denote x = K.appE x x := by
  rw [dup, denote_app, denote_W, denote_I, K.appE_combW, K.appE_combI]

end SkjlTerm

/-- A closed diagonal can use the closure of its input. In a recursive call
the smaller input graph still lies below the same closed diagonal. -/
theorem diagonal_le {f d p : K.ExtDomain}
    (hd : ∀ x, K.appE d x = K.appE f (K.appE x x)) (hp : K.appE f p ≤ p) :
    K.appE d d ≤ p := by
  have main : ∀ g : K.Base, g ∈ d.val → (K.code.symm g).1.val ⊆ d.val →
      (K.code.symm g).2 ∈ p.val := by
    intro g
    induction g using WellFoundedLT.induction with
    | ind g ih =>
      intro hg hs
      obtain ⟨⟨e, b⟩, rfl⟩ := K.code.surjective g
      simp only [Equiv.symm_apply_apply] at hs ⊢
      have he : K.toExt e.val ≤ d :=
        (K.app_mono_right _ hs).trans_eq d.property
      have hsub : K.app e.val (K.toExt e.val).val ⊆ p.val := by
        rintro c ⟨w, hw, h⟩
        have h' := ih _ (K.lt_code e b h) (hs h) (by
          rw [Equiv.symm_apply_apply]
          exact hw.trans he)
        rwa [Equiv.symm_apply_apply] at h'
      have hself : K.appE (K.toExt e.val) (K.toExt e.val) ≤ p := by
        rw [K.appE_toExt]
        exact (K.app_mono_right _ hsub).trans_eq p.property
      have hb : b ∈ (K.appE d (K.toExt e.val)).val :=
        ⟨e, K.le_app_extRetract _, hg⟩
      rw [hd] at hb
      exact ((K.appE_mono le_rfl hself).trans hp) hb
  rintro b ⟨e, he, h⟩
  simpa using main _ h (by simpa using he)

namespace SkjlTerm

variable {M}

theorem denote_Y : (Y : SkjlTerm M).denote = K.combY_E := by
  apply K.extE
  intro f
  rw [Y, Context.eval_bracketAbs]
  simp only [Context.eval, denote_B, app_dup]
  let d := K.composeE f (dup : SkjlTerm M).denote
  have hd (x) : K.appE d x = K.appE f (K.appE x x) := by
    rw [show d = _ from rfl, K.appE_combB, app_dup]
  change K.appE d d = _
  exact le_antisymm (diagonal_le hd (K.appE_combY_fix f).le) (K.appE_combY_le (hd d).ge)

theorem denote_bot : (bot : SkjlTerm M).denote = ⊥ := by
  rw [bot, denote_app, denote_Y, denote_I, K.appE_combY_combI]

theorem denote_cap : (cap : SkjlTerm M).denote = K.appE K.combY_E K.combJ_E := by
  rw [cap, denote_app, denote_Y, denote]

end SkjlTerm

end Hstar.KappaDomain.KappaCard
