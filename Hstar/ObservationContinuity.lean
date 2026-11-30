module

public import Hstar.Head.Exposure
public import Hstar.Solvability

/-!
# Finite-observation continuity of program contexts

If a directed family covers a program's solvability profile, every
successful context observation already succeeds on one family member.
The chosen member may have to satisfy several demands after duplication;
directedness combines those demands. Only positive observations are used.
-/

@[expose] public section

namespace Hstar.Observation

namespace HeadExpr

def plug {α : Type} (a : Code) : HeadExpr α → Code
  | .var _ => a
  | .const t => t
  | .app f x => .app (f.plug a) (x.plug a)

theorem plug_less {α : Type} {a b : Code} (hab : Less a b) (p : HeadExpr α) :
    Less (p.plug a) (p.plug b) := by
  induction p with
  | var => exact hab
  | const t => exact .refl t
  | app _ _ ihf ihx => exact ihf.app ihx

theorem plug_list_less {α : Type} {a b : Code} (hab : Less a b) (ps : List (HeadExpr α)) :
    List.Forall₂ Less (ps.map (plug a)) (ps.map (plug b)) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (p.plug_less hab) ih

theorem const_list_matches {α : Type} (a : Code) (args : List Code) :
    List.Forall₂ (fun t (p : HeadExpr α) => p.plug a = t) args (args.map .const) := by
  induction args with
  | nil => exact .nil
  | cons t args ih => exact .cons rfl ih

end HeadExpr

theorem Less.applyArgs₂ {f g : Code} {args rest : List Code} (hfg : Less f g)
    (hs : List.Forall₂ Less args rest) : Less (f.applyArgs args) (g.applyArgs rest) := by
  induction hs generalizing f g with
  | nil => exact hfg
  | cons hx _ ih => exact ih (hfg.app hx)

theorem Probe.mono {f g : Code} {args rest : List Code} (h : Probe f args)
    (hfg : Less f g) (hs : List.Forall₂ Less args rest) : Probe g rest :=
  (converges_applyArgs _ _).mp
    ((hfg.applyArgs₂ hs) .hole ((converges_applyArgs _ _).mpr h))

/-- Replacing just the stack uses only strictly shorter observations. -/
theorem Within.profile_args_transfer {α : Type} {a : Code} {family : Set Code}
    (hne : family.Nonempty) {n : Nat} {t : Code} {args : List Code}
    (h : Within n t args)
    (ih : ∀ {m f xs}, m < n → Within m f xs → ∀ (p : HeadExpr α) (ps : List (HeadExpr α)),
      p.plug a = f → List.Forall₂ (fun x q => q.plug a = x) xs ps →
        ∃ b ∈ family, Probe (p.plug b) (ps.map (HeadExpr.plug b)))
    {ps : List (HeadExpr α)} (hs : List.Forall₂ (fun x q => q.plug a = x) args ps) :
    ∃ b ∈ family, Probe t (ps.map (HeadExpr.plug b)) := by
  cases h with
  | top =>
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, hb, 0, .top _⟩
  | app h =>
    obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h (.const _) (.const _ :: ps) rfl (.cons rfl hs)
    exact ⟨b, hb, k, .app hk⟩
  | s h =>
    cases hs with
    | @cons _ pf _ _ hf hs =>
      cases hs with
      | @cons _ pg _ _ hg hs =>
        cases hs with
        | @cons _ px _ _ hx hs =>
          obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h
            (.app (.app pf px) (.app pg px)) _
            (by simp only [HeadExpr.plug, hf, hg, hx]) hs
          exact ⟨b, hb, k, .s hk⟩
  | k h =>
    cases hs with
    | @cons _ px _ _ hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h px _ hx hs
        exact ⟨b, hb, k, .k hk⟩
  | i h =>
    cases hs with
    | @cons _ px _ _ hx hs =>
      obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h px _ hx hs
      exact ⟨b, hb, k, .i hk⟩
  | b h =>
    cases hs with
    | @cons _ pf _ _ hf hs =>
      cases hs with
      | @cons _ pg _ _ hg hs =>
        cases hs with
        | @cons _ px _ _ hx hs =>
          obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h (.app pf (.app pg px)) _
            (by simp only [HeadExpr.plug, hf, hg, hx]) hs
          exact ⟨b, hb, k, .b hk⟩
  | w h =>
    cases hs with
    | @cons _ pf _ _ hf hs =>
      cases hs with
      | @cons _ px _ _ hx hs =>
        obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h (.app (.app pf px) px) _
          (by simp only [HeadExpr.plug, hf, hx]) hs
        exact ⟨b, hb, k, .w hk⟩
  | j_left h =>
    cases hs with
    | @cons _ px _ _ hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h px _ hx hs
        exact ⟨b, hb, k, .j_left hk⟩
  | j_right h =>
    cases hs with
    | cons _ hs =>
      cases hs with
      | @cons _ py _ _ hy hs =>
        obtain ⟨b, hb, k, hk⟩ := ih (Nat.lt_succ_self _) h py _ hy hs
        exact ⟨b, hb, k, .j_right hk⟩

/-- Directed profile covers transfer observations through arbitrary finite patterns. -/
theorem profile_cover_transfer {α : Type} {a : Code} {family : Set Code}
    (hne : family.Nonempty)
    (hdir : ∀ b ∈ family, ∀ c ∈ family, ∃ d ∈ family, Less b d ∧ Less c d)
    (hcover : ∀ args, Probe a args → ∃ b ∈ family, Probe b args) (fuel : Nat) :
    ∀ {t args}, Within fuel t args → ∀ (p : HeadExpr α) (ps : List (HeadExpr α)),
      p.plug a = t → List.Forall₂ (fun x q => q.plug a = x) args ps →
        ∃ b ∈ family, Probe (p.plug b) (ps.map (HeadExpr.plug b)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t args h p ps hp hs
    have hrec : ∀ {m f xs}, m < fuel → Within m f xs →
        ∀ (q : HeadExpr α) (qs : List (HeadExpr α)), q.plug a = f →
          List.Forall₂ (fun x r => r.plug a = x) xs qs →
            ∃ b ∈ family, Probe (q.plug b) (qs.map (HeadExpr.plug b)) :=
      fun hm hh q qs hq hqs => ih _ hm hh q qs hq hqs
    cases p with
    | var v =>
      change a = t at hp
      subst t
      obtain ⟨b, hb, hobs⟩ := h.profile_args_transfer hne hrec hs
      obtain ⟨c, hc, hcobs⟩ := hcover _ hobs
      obtain ⟨d, hd, hbd, hcd⟩ := hdir b hb c hc
      exact ⟨d, hd, hcobs.mono hcd (HeadExpr.plug_list_less hbd ps)⟩
    | const c =>
      change c = t at hp
      subst t
      exact h.profile_args_transfer hne hrec hs
    | app pf px =>
      change Code.app (pf.plug a) (px.plug a) = t at hp
      subst t
      cases h with
      | app h =>
        obtain ⟨b, hb, k, hk⟩ := hrec (Nat.lt_succ_self _) h pf (px :: ps) rfl (.cons rfl hs)
        exact ⟨b, hb, k, .app hk⟩

namespace Context

def pattern : Context → HeadExpr Unit
  | .hole => .var ()
  | .appLeft c x => .app c.pattern (.const x)
  | .appRight f c => .app (.const f) c.pattern

theorem plug_pattern (c : Context) (a : Code) : c.pattern.plug a = c.fill a := by
  induction c with
  | hole => rfl
  | appLeft c x ih => exact congrArg (fun f => Code.app f x) ih
  | appRight f c ih => exact congrArg (Code.app f) ih

end Context

/-- Every convergent context observation uses only one member of a directed profile cover. -/
theorem context_profile_cover {a : Code} {family : Set Code} (hne : family.Nonempty)
    (hdir : ∀ b ∈ family, ∀ c ∈ family, ∃ d ∈ family, Less b d ∧ Less c d)
    (hcover : ∀ args, Probe a args → ∃ b ∈ family, Probe b args)
    (c : Context) (h : Converges (c.fill a)) : ∃ b ∈ family, Converges (c.fill b) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨fuel, hfuel⟩ := hk.bounded
  obtain ⟨b, hb, hobs⟩ := profile_cover_transfer hne hdir hcover fuel hfuel c.pattern
    ((List.replicate k .top).map HeadExpr.const) (c.plug_pattern a)
    (HeadExpr.const_list_matches a _)
  rw [c.plug_pattern] at hobs
  exact ⟨b, hb, hobs.converges⟩

end Hstar.Observation
