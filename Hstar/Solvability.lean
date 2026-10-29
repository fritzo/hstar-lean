module

public import Hstar.Behavior

/-!
# Solvability traces and the context lemma

A solvability trace may append finitely many TOP arguments after its test
stack. These traces characterize contextual comparison. The finite-observation
induction permits extra probes at intermediate heads and accumulates them in
the final stack. In particular, the observational order is extensional.
-/

@[expose] public section

namespace Hstar.Observation

/-- Observe a stack, with finitely many further TOP probes allowed. -/
def Probe (t : Code) (args : List Code) : Prop :=
  ∃ n : Nat, Succeeds t (args ++ List.replicate n .top)

@[simp] theorem probe_nil (t : Code) : Probe t [] ↔ Converges t := Iff.rfl

@[simp] theorem probe_app (f x : Code) (args : List Code) :
    Probe (.app f x) args ↔ Probe f (x :: args) := by
  simp only [Probe, succeeds_app, List.cons_append]

theorem Probe.converges {t : Code} {args : List Code} (h : Probe t args) : Converges t := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.top_stack⟩

theorem Within.fixed_probe_transfer {a b : Code} {n : Nat} {t : Code} {args : List Code}
    (h : Within n t args)
    (ih : ∀ {m f g xs ys}, m < n → Within m f xs → Replace a b f g →
      List.Forall₂ (Replace a b) xs ys → Probe g ys)
    {rest : List Code} (hs : List.Forall₂ (Replace a b) args rest) : Probe t rest := by
  cases h with
  | top => exact ⟨0, .top _⟩
  | app h =>
    obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h (.refl a b _) (.cons (.refl a b _) hs)
    exact ⟨k, .app hk⟩
  | s h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs =>
          obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h (.app (.app hf hx) (.app hg hx)) hs
          exact ⟨k, .s hk⟩
  | k h =>
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h hx hs
        exact ⟨k, .k hk⟩
  | i h =>
    cases hs with
    | cons hx hs =>
      obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h hx hs
      exact ⟨k, .i hk⟩
  | b h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs =>
          obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h (.app hf (.app hg hx)) hs
          exact ⟨k, .b hk⟩
  | w h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hx hs =>
        obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h (.app (.app hf hx) hx) hs
        exact ⟨k, .w hk⟩
  | j_left h =>
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h hx hs
        exact ⟨k, .j_left hk⟩
  | j_right h =>
    cases hs with
    | cons _ hs =>
      cases hs with
      | cons hy hs =>
        obtain ⟨k, hk⟩ := ih (Nat.lt_succ_self _) h hy hs
        exact ⟨k, .j_right hk⟩

/-- Comparison by all finite solvability traces. -/
def ProbeLess (t u : Code) : Prop := ∀ args, Probe t args → Probe u args

theorem ProbeLess.transfer {a b : Code} (hab : ProbeLess a b) (n : Nat) :
    ∀ {f g args rest}, Within n f args → Replace a b f g →
      List.Forall₂ (Replace a b) args rest → Probe g rest := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g args rest h ht hs
    have hrec : ∀ {m f g xs ys}, m < n → Within m f xs → Replace a b f g →
        List.Forall₂ (Replace a b) xs ys → Probe g ys :=
      fun hm hh hr hss => ih _ hm hh hr hss
    cases ht with
    | hole => exact hab _ (h.fixed_probe_transfer hrec hs)
    | app hf hx =>
      cases h with
      | app h =>
        exact (probe_app _ _ _).mpr (hrec (Nat.lt_succ_self _) h hf (.cons hx hs))
    | s => exact h.fixed_probe_transfer hrec hs
    | k => exact h.fixed_probe_transfer hrec hs
    | j => exact h.fixed_probe_transfer hrec hs
    | i => exact h.fixed_probe_transfer hrec hs
    | b => exact h.fixed_probe_transfer hrec hs
    | w => exact h.fixed_probe_transfer hrec hs
    | bot => exact h.fixed_probe_transfer hrec hs
    | top => exact h.fixed_probe_transfer hrec hs

theorem ProbeLess.contextual {a b : Code} (hab : ProbeLess a b) : Less a b := by
  intro c hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨n, hn⟩ := hk.bounded
  exact (hab.transfer n hn (c.replace a b) (Replace.list_refl a b _)).converges

namespace Code

def applyArgs (f : Code) : List Code → Code
  | [] => f
  | x :: xs => applyArgs (.app f x) xs

end Code

theorem succeeds_applyArgs (f : Code) (args rest : List Code) :
    Succeeds (f.applyArgs args) rest ↔ Succeeds f (args ++ rest) := by
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [Code.applyArgs, ih, succeeds_app, List.cons_append]

theorem converges_applyArgs (f : Code) (args : List Code) :
    Converges (f.applyArgs args) ↔ Probe f args := by
  simp only [Converges, Probe, succeeds_applyArgs]

theorem Less.applyArgs {t u : Code} (h : Less t u) (args : List Code) :
    Less (t.applyArgs args) (u.applyArgs args) := by
  induction args generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (h.app (.refl x))

theorem Less.probes {t u : Code} (h : Less t u) : ProbeLess t u := by
  intro args ht
  exact (converges_applyArgs u args).mp
    ((h.applyArgs args) .hole ((converges_applyArgs t args).mpr ht))

/-- The concrete contextual order is exactly comparison of solvability traces. -/
theorem less_iff_probes (t u : Code) : Less t u ↔ ProbeLess t u :=
  ⟨Less.probes, ProbeLess.contextual⟩

theorem converges_app_top (t : Code) : Converges (.app t .top) ↔ Converges t := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (succeeds_app _ _ _).mp hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, .app ?_⟩
    simpa only [← List.replicate_succ', List.replicate_succ] using hn.append [.top]

/-- Extensionality of the contextual order, including observations with no arguments. -/
theorem less_of_app_less {t u : Code} (h : ∀ x, Less (.app t x) (.app u x)) : Less t u := by
  apply ProbeLess.contextual
  intro args ht
  cases args with
  | nil =>
    have htu := h .top .hole ((converges_app_top t).mpr ((probe_nil t).mp ht))
    exact (probe_nil u).mpr ((converges_app_top u).mp htu)
  | cons x xs =>
    exact (probe_app u x xs).mp ((h x).probes xs ((probe_app t x xs).mpr ht))

/-- Universal solvability profiles characterize TOP in the contextual quotient. -/
theorem equiv_top_iff_probes (t : Code) : Equiv t .top ↔ ∀ args, Probe t args := by
  constructor
  · intro h args
    exact h.2.probes args ⟨0, .top _⟩
  · intro h
    exact ⟨le_top t, ProbeLess.contextual (fun args _ => h args)⟩

namespace Behavior

theorem le_of_app_le {f g : Behavior} (h : ∀ x, app f x ≤ app g x) : f ≤ g := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  exact less_of_app_less (fun x => h (ofCode x))

/-- The concrete observation quotient now supplies every algebraic hypothesis. -/
instance : OrderedAlgebra Behavior where
  toCombinatoryAlgebra := inferInstance
  app_mono := app_mono
  app_j _ _ := rfl
  sup_app := sup_app
  le_of_app_le := le_of_app_le

theorem ext {f g : Behavior} (h : ∀ x, app f x = app g x) : f = g := Algebra.ext h

theorem comp_apply (f g x : Behavior) : app (Algebra.comp f g) x = app f (app g x) :=
  Algebra.comp_apply f g x

theorem identity_apply (x : Behavior) : app (Algebra.denote .identity) x = x :=
  Algebra.identity_apply x

theorem k_apply (x y : Behavior) : app (app (Algebra.denote .k) x) y = x :=
  Algebra.k_apply x y

theorem j_apply (x y : Behavior) : app (app (Algebra.denote .j) x) y = x ⊔ y :=
  Algebra.j_apply x y

end Behavior
end Hstar.Observation
