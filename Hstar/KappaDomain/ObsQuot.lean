module

public import Hstar.KappaDomain.ObsSyntax

/-! # Contextual order for non-bottom convergence -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable {K : KappaCard.{u}} {M : K.Assignment}

namespace SkjlTerm

def converges (t : SkjlTerm M) := t.denote ≠ ⊥

def traces (t : SkjlTerm M) : Set (SkjlTerm M) := {f | (app f t).converges}

def ObsLe (t u : SkjlTerm M) := t.traces ⊆ u.traces

variable {t u : SkjlTerm M}

theorem transfer (h : t.denote ≤ u.denote) : t.ObsLe u := by
  intro f hf he
  exact hf (le_bot_iff.mp ((K.appE_mono le_rfl h).trans he.le))

theorem ObsLe.context (h : t.ObsLe u) (c : Context M) :
    (c.plug t).converges → (c.plug u).converges := by
  have hh : (app c.bracketAbs t).converges → (app c.bracketAbs u).converges :=
    fun ht => h (a := c.bracketAbs) ht
  rwa [converges, converges, Context.bracketAbs_spec, Context.bracketAbs_spec] at hh

theorem ObsLe.plug (h : t.ObsLe u) (c : Context M) : (c.plug t).ObsLe (c.plug u) :=
  fun f => h.context (.app (.const f) c)

theorem ObsLe.app {x y : SkjlTerm M} (hf : t.ObsLe u) (hx : x.ObsLe y) :
    (app t x).ObsLe (app u y) := by
  have h₁ : (SkjlTerm.app t x).ObsLe (SkjlTerm.app u x) := hf.plug (.app .hole (.const x))
  have h₂ : (SkjlTerm.app u x).ObsLe (SkjlTerm.app u y) := hx.plug (.app (.const u) .hole)
  exact Set.Subset.trans h₁ h₂

/-- The largest compatible relation preserving convergence, with no
restriction on how many times an observer uses its input. -/
theorem maximal {R : SkjlTerm M → SkjlTerm M → Prop}
    (hr : ∀ a, R a a)
    (ha : ∀ {a b c d}, R a b → R c d → R (app a c) (app b d))
    (hc : ∀ {a b}, R a b → a.converges → b.converges) (h : R t u) :
    t.ObsLe u := fun f => hc (ha (hr f) h)

theorem ObsLe.converges (h : t.ObsLe u) : t.converges → u.converges :=
  h.context .hole

theorem I_ne_bot (K : KappaCard.{u}) : K.combI_E ≠ ⊥ := by
  intro h
  apply K.topE_not_le_bot
  exact (K.appE_combI _).ge.trans (by rw [h, K.appE_bot])

theorem k_not_le_F : ¬ (k : SkjlTerm M).ObsLe F := by
  intro h
  have hh := h.context (.app (.app .hole (.const I)) (.const bot))
  simp only [Context.plug, converges, denote_app, denote_I, denote_bot, denote_F,
    show (k : SkjlTerm M).denote = K.combK_E from rfl, K.appE_combK, K.appE_combF] at hh
  exact hh (I_ne_bot K) rfl

end SkjlTerm

/-- Concrete representation of the quotient by mutual observational order.
Two representatives are identified exactly when their profiles coincide. -/
def ObsQuot (M : K.Assignment) := ↥(Set.range (SkjlTerm.traces (M := M)))

namespace ObsQuot

open SkjlTerm

instance : PartialOrder (ObsQuot M) := inferInstanceAs (PartialOrder (Set.range SkjlTerm.traces :
  Set (Set (SkjlTerm M))))

def ofTerm (t : SkjlTerm M) : ObsQuot M := ⟨_, t, rfl⟩

def profile (x : ObsQuot M) : Set (SkjlTerm M) := x.val

theorem ofTerm_le {t u : SkjlTerm M} : ofTerm t ≤ ofTerm u ↔ t.ObsLe u := Iff.rfl

theorem ofTerm_eq {t u : SkjlTerm M} : ofTerm t = ofTerm u ↔ t.ObsLe u ∧ u.ObsLe t :=
  le_antisymm_iff

theorem sound {t u : SkjlTerm M} (h : t.denote = u.denote) : ofTerm t = ofTerm u :=
  ofTerm_eq.mpr ⟨transfer h.le, transfer h.ge⟩

theorem ofTerm_surjective : Function.Surjective (ofTerm (M := M)) := by
  rintro ⟨_, t, rfl⟩
  exact ⟨t, rfl⟩

noncomputable def rep (x : ObsQuot M) := (ofTerm_surjective x).choose

theorem ofTerm_rep (x : ObsQuot M) : ofTerm x.rep = x := (ofTerm_surjective x).choose_spec

noncomputable def appO (f x : ObsQuot M) := ofTerm (SkjlTerm.app f.rep x.rep)

theorem appO_ofTerm (t u : SkjlTerm M) : appO (ofTerm t) (ofTerm u) = ofTerm (SkjlTerm.app t u) := by
  obtain ⟨h, h'⟩ := ofTerm_eq.mp (ofTerm_rep (ofTerm t))
  obtain ⟨g, g'⟩ := ofTerm_eq.mp (ofTerm_rep (ofTerm u))
  exact ofTerm_eq.mpr ⟨h.app g, h'.app g'⟩

theorem appO_mono {f g x y : ObsQuot M} (hf : f ≤ g) (hx : x ≤ y) :
    appO f x ≤ appO g y := by
  have h : f.rep.ObsLe g.rep := ofTerm_le.mp (by rwa [ofTerm_rep, ofTerm_rep])
  have h' : x.rep.ObsLe y.rep := ofTerm_le.mp (by rwa [ofTerm_rep, ofTerm_rep])
  exact ofTerm_le.mpr (h.app h')

instance : OrderBot (ObsQuot M) where
  bot := ofTerm bot
  bot_le x := by
    obtain ⟨t, rfl⟩ := ofTerm_surjective x
    exact ofTerm_le.mpr (transfer (by rw [denote_bot]; exact bot_le))

theorem ofTerm_bot : ofTerm (bot : SkjlTerm M) = ⊥ := rfl

theorem ofTerm_eq_bot (t : SkjlTerm M) : ofTerm t = ⊥ ↔ t.denote = ⊥ := by
  constructor
  · intro h
    by_contra hn
    have hh := (ofTerm_le.mp (show ofTerm t ≤ ofTerm bot from h.le)).converges hn
    exact hh denote_bot
  · intro h
    exact sound (h.trans denote_bot.symm)

theorem k_ne_F : ofTerm (k : SkjlTerm M) ≠ ofTerm F := fun h => k_not_le_F (ofTerm_eq.mp h).1

/-- Application of J. A least-upper-bound law would require a separate proof. -/
noncomputable def joinO (x y : ObsQuot M) := appO (appO (ofTerm j) x) y

theorem appO_bot (x : ObsQuot M) : appO ⊥ x = ⊥ := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  rw [← ofTerm_bot, appO_ofTerm]
  exact sound (by rw [denote_app, denote_bot, K.appE_bot])

theorem appO_K (x y : ObsQuot M) : appO (appO (ofTerm k) x) y = x := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  obtain ⟨u, rfl⟩ := ofTerm_surjective y
  rw [appO_ofTerm, appO_ofTerm]
  exact sound (K.appE_combK _ _)

theorem appO_S (f g x : ObsQuot M) :
    appO (appO (appO (ofTerm s) f) g) x = appO (appO f x) (appO g x) := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  obtain ⟨b, rfl⟩ := ofTerm_surjective g
  obtain ⟨c, rfl⟩ := ofTerm_surjective x
  simp only [appO_ofTerm]
  exact sound (K.appE_combS _ _ _)

theorem appO_Y (f : ObsQuot M) : appO (ofTerm Y) f = appO f (appO (ofTerm Y) f) := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  simp only [appO_ofTerm]
  exact sound (by rw [denote_app, denote_app, denote_app, denote_Y, K.appE_combY_fix])

theorem eta (t : SkjlTerm M) :
    ofTerm (Context.bracketAbs (.app (.const t) .hole)) = ofTerm t := by
  apply sound
  apply K.extE
  intro x
  rw [Context.eval_bracketAbs]
  rfl

end ObsQuot

end Hstar.KappaDomain.KappaCard
