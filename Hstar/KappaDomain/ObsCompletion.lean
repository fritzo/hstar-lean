module

public import Hstar.KappaDomain.ObsQuot

/-!
# Unions of contextual profiles

Constant successful observers also accept bottom. Every union contains
that baseline, including the empty supremum. Arbitrary contextual profiles
need not turn the calculus join into set union.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable {K : KappaCard.{u}} {M : K.Assignment}

open ObsQuot SkjlTerm

structure ObsCompletion (M : K.Assignment) where
  carrier : Set (SkjlTerm M)
  base : (⊥ : ObsQuot M).profile ⊆ carrier
  covered : ∀ {f}, f ∈ carrier → ∃ x : ObsQuot M, f ∈ x.profile ∧ x.profile ⊆ carrier

namespace ObsCompletion

@[ext] theorem ext {x y : ObsCompletion M} (h : x.carrier = y.carrier) : x = y := by
  cases x
  cases y
  congr

instance : PartialOrder (ObsCompletion M) where
  le x y := x.carrier ⊆ y.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h g := ext (Set.Subset.antisymm h g)

instance : SupSet (ObsCompletion M) where
  sSup s := {
    carrier := {f | f ∈ (⊥ : ObsQuot M).profile ∨ ∃ c ∈ s, f ∈ c.carrier}
    base := fun _ h => Or.inl h
    covered := by
      rintro f (h | ⟨c, hc, h⟩)
      · exact ⟨⊥, h, fun _ g => Or.inl g⟩
      obtain ⟨x, hx, he⟩ := c.covered h
      exact ⟨x, hx, fun _ g => Or.inr ⟨c, hc, he g⟩⟩ }

instance : CompleteLattice (ObsCompletion M) := completeLatticeOfSup _ (by
  intro s
  constructor
  · exact fun c hc _ hf => Or.inr ⟨c, hc, hf⟩
  · intro z hz f hf
    rcases hf with h | ⟨c, hc, h⟩
    · exact z.base h
    · exact hz hc h)

def embed (x : ObsQuot M) : ObsCompletion M where
  carrier := x.profile
  base := (show (⊥ : ObsQuot M) ≤ x from bot_le)
  covered := fun h => ⟨x, h, Set.Subset.rfl⟩

theorem embed_le_iff {x y : ObsQuot M} : embed x ≤ embed y ↔ x ≤ y := Iff.rfl

def embedding : ObsQuot M ↪o ObsCompletion M where
  toFun := embed
  inj' := fun _ _ h => le_antisymm (embed_le_iff.mp h.le) (embed_le_iff.mp h.ge)
  map_rel_iff' := embed_le_iff

theorem embed_bot : embed (⊥ : ObsQuot M) = ⊥ :=
  le_bot_iff.mp (⊥ : ObsCompletion M).base

theorem dense (c : ObsCompletion M) :
    c = sSup {d | ∃ x, d = embed x ∧ d ≤ c} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨x, hx, he⟩ := c.covered hf
    exact Or.inr ⟨embed x, ⟨x, rfl, he⟩, hx⟩
  · apply sSup_le
    rintro _ ⟨x, rfl, h⟩
    exact h

local notation "TOP" => Top.top

theorem embed_top_iff (x : ObsQuot M) : embed x = TOP ↔ ∀ y, y ≤ x := by
  constructor
  · intro h y
    exact embed_le_iff.mp (h.ge.trans' le_top)
  · intro h
    apply top_le_iff.mp
    intro f hf
    obtain ⟨y, hy, _⟩ := (TOP : ObsCompletion M).covered hf
    exact (h y) hy

/-- Extend application by all definable lower approximants. These need
not be directed for contextual profiles. -/
noncomputable def appC (f x : ObsCompletion M) : ObsCompletion M :=
  sSup {z | ∃ a b, embed a ≤ f ∧ embed b ≤ x ∧ z = embed (appO a b)}

theorem appC_mono {f g x y : ObsCompletion M} (hf : f ≤ g) (hx : x ≤ y) :
    appC f x ≤ appC g y := by
  apply sSup_le_sSup
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, ha.trans hf, hb.trans hx, rfl⟩

theorem appC_embed (f x : ObsQuot M) : appC (embed f) (embed x) = embed (appO f x) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact embed_le_iff.mpr (appO_mono (embed_le_iff.mp ha) (embed_le_iff.mp hb))
  · exact le_sSup (s := {z | ∃ a b, embed a ≤ embed f ∧ embed b ≤ embed x ∧
      z = embed (appO a b)}) ⟨f, x, le_rfl, le_rfl, rfl⟩

def interpret (t : SkjlTerm M) := embed (ofTerm t)

theorem interpret_app (f x : SkjlTerm M) :
    appC (interpret f) (interpret x) = interpret (.app f x) := by
  rw [interpret, interpret, appC_embed, appO_ofTerm]
  rfl

theorem mem_sup {f : SkjlTerm M} {x y : ObsCompletion M} :
    f ∈ (x ⊔ y).carrier ↔ f ∈ x.carrier ∨ f ∈ y.carrier := by
  constructor
  · let z : ObsCompletion M := {
      carrier := x.carrier ∪ y.carrier
      base := x.base.trans Set.subset_union_left
      covered := by
        rintro a (h | h)
        · obtain ⟨b, hb, hs⟩ := x.covered h
          exact ⟨b, hb, hs.trans Set.subset_union_left⟩
        · obtain ⟨b, hb, hs⟩ := y.covered h
          exact ⟨b, hb, hs.trans Set.subset_union_right⟩ }
    have h : x ⊔ y ≤ z := sup_le (show x ≤ z from Set.subset_union_left)
      (show y ≤ z from Set.subset_union_right)
    exact fun hf => h hf
  · exact Or.rec (fun h => (show x ≤ x ⊔ y from le_sup_left) h)
      (fun h => (show y ≤ x ⊔ y from le_sup_right) h)

theorem bottom_profile_nonempty : (⊥ : ObsQuot M).profile.Nonempty := by
  refine ⟨.app .k I, ?_⟩
  change K.appE (K.appE K.combK_E (I : SkjlTerm M).denote) (bot : SkjlTerm M).denote ≠ ⊥
  rw [K.appE_combK, denote_I]
  exact I_ne_bot K

/-- The two uses of the same argument can jointly succeed even when
neither selector alone succeeds. -/
def both : SkjlTerm M :=
  Context.bracketAbs (.app (.app .hole (.app (.app .hole (.const bot)) (.const I))) (.const bot))

lemma both_test (t : SkjlTerm M) : both ∈ t.traces ↔
    K.appE (K.appE t.denote (K.appE (K.appE t.denote ⊥) K.combI_E)) ⊥ ≠ ⊥ := by
  change K.appE (both : SkjlTerm M).denote t.denote ≠ ⊥ ↔ _
  rw [both, Context.eval_bracketAbs]
  simp only [Context.eval, denote_bot, denote_I]

theorem both_selectors : both ∉ (k : SkjlTerm M).traces ∪ F.traces := by
  simp only [Set.mem_union, both_test, denote_F, show (k : SkjlTerm M).denote = K.combK_E from rfl,
    K.appE_combK, K.appE_combF, ne_eq, not_true_eq_false, or_self, not_false_eq_true]

theorem both_of_upper (x : ObsQuot M) (hk : ofTerm k ≤ x) (hf : ofTerm F ≤ x) :
    both ∈ x.profile := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  let a := fun b c : SkjlTerm M => SkjlTerm.app (.app b (.app (.app c bot) I)) bot
  have h : (a k F).ObsLe (a t t) :=
    ((ofTerm_le.mp hk).app (((ofTerm_le.mp hf).app (transfer le_rfl)).app
      (transfer le_rfl))).app (transfer le_rfl)
  apply (both_test t).mpr
  conv_lhs => rw [← show (bot : SkjlTerm M).denote = ⊥ from denote_bot,
      ← show (I : SkjlTerm M).denote = K.combI_E from denote_I]
  apply h.converges
  simp only [a, converges, denote_app, denote_F, denote_I,
    show (k : SkjlTerm M).denote = K.combK_E from rfl, K.appE_combK, K.appE_combF]
  exact I_ne_bot K

theorem no_common_approximant :
    ¬ ∃ x : ObsQuot M, ofTerm k ≤ x ∧ ofTerm F ≤ x ∧
      embed x ≤ interpret k ⊔ interpret F := by
  rintro ⟨x, hk, hf, h⟩
  exact both_selectors (mem_sup.mp (h (both_of_upper x hk hf)))

theorem join_not_sup :
    embed (joinO (ofTerm k) (ofTerm F)) ≠ interpret (k : SkjlTerm M) ⊔ interpret F := by
  intro h
  apply no_common_approximant (M := M)
  refine ⟨_, ?_, ?_, h.le⟩
  · rw [joinO, appO_ofTerm, appO_ofTerm]
    apply ofTerm_le.mpr
    apply transfer
    change _ ≤ K.appE (K.appE K.combJ_E _ ) _
    rw [K.appE_combJ]
    exact le_sup_left
  · rw [joinO, appO_ofTerm, appO_ofTerm]
    apply ofTerm_le.mpr
    apply transfer
    change _ ≤ K.appE (K.appE K.combJ_E _) _
    rw [K.appE_combJ]
    exact le_sup_right

end ObsCompletion

end Hstar.KappaDomain.KappaCard
