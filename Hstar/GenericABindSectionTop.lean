module

import Hstar.GenericABindRelabel
import Mathlib.Data.List.Forall2
public import Hstar.GenericABindContexts
import Hstar.GenericABindRetractionOrder

/-! A section of TOP can stand in for TOP throughout a closing context.
When a retraction recognizes the replacement's head, it can continue
through the payload, which is itself TOP. -/

@[expose] public section

namespace Hstar.GenericABind

/-- Replace selected TOP occurrences by the section of TOP at one live pair. -/
private inductive InsertSection (a : Nat) : {n : Nat} → Expr n → Expr n → Prop where
  | var {n : Nat} (i : Fin n) : InsertSection a (.var i) (.var i)
  | code {n : Nat} (c : Observation.Code) : InsertSection a (.code (n := n) c) (.code c)
  | atom {n : Nat} (b : Atom) : InsertSection a (.atom (n := n) b) (.atom b)
  | sectionTop {n : Nat} : InsertSection a (.code (n := n) .top) (.app (.atom (.sec a)) (.code .top))
  | app {n : Nat} {f g x y : Expr n} :
      InsertSection a f g → InsertSection a x y → InsertSection a (f.app x) (g.app y)
  | join {n : Nat} {f g x y : Expr n} :
      InsertSection a f g → InsertSection a x y → InsertSection a (f.join x) (g.join y)
  | lam {n : Nat} {b d : Expr (n + 1)} :
      InsertSection a b d → InsertSection a b.lam d.lam
  | bind {n : Nat} {b d : Expr (n + 2)} :
      InsertSection a b d → InsertSection a b.bind d.bind

namespace InsertSection

private theorem refl {a n : Nat} (t : Expr n) : InsertSection a t t := by
  induction t with
  | var i => exact .var i
  | code c => exact .code c
  | atom b => exact .atom b
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

private theorem rename {a n m : Nat} {t u : Expr n} (h : InsertSection a t u) (ρ : Fin n → Fin m) :
    InsertSection a (t.rename ρ) (u.rename ρ) := by
  induction h generalizing m with
  | var => exact .var _
  | code c => exact .code c
  | atom b => exact .atom b
  | sectionTop => exact .sectionTop
  | app _ _ hf hx => exact .app (hf _) (hx _)
  | join _ _ hf hx => exact .join (hf _) (hx _)
  | lam _ hb => exact .lam (hb _)
  | bind _ hb => exact .bind (hb _)

private theorem lift {a n m : Nat} {σ τ : Fin n → Expr m}
    (h : ∀ i, InsertSection a (σ i) (τ i)) :
    ∀ i, InsertSection a (Expr.liftSub σ i) (Expr.liftSub τ i) :=
  fun i => Fin.cases (.var 0) (fun j => (h j).rename Fin.succ) i

private theorem subst {a n m : Nat} {t u : Expr n} (h : InsertSection a t u)
    {σ τ : Fin n → Expr m} (hs : ∀ i, InsertSection a (σ i) (τ i)) :
    InsertSection a (t.subst σ) (u.subst τ) := by
  induction h generalizing m with
  | var i => exact hs i
  | code c => exact .code c
  | atom b => exact .atom b
  | sectionTop => exact .sectionTop
  | app _ _ hf hx => exact .app (hf hs) (hx hs)
  | join _ _ hf hx => exact .join (hf hs) (hx hs)
  | lam _ hb => exact .lam (hb (lift hs))
  | bind _ hb => exact .bind (hb (lift (lift hs)))

private theorem round {a n : Nat} {t u : Expr n} (h : InsertSection a t u) (ns : List Nat) :
    InsertSection a (t.round ns) (u.round ns) := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom b => exact refl _
  | sectionTop => exact .sectionTop
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

private theorem fill {a n m : Nat} {t u : Expr n} (h : InsertSection a t u) (c : Context n m) :
    InsertSection a (c.fill t) (c.fill u) := by
  induction c with
  | hole => exact h
  | appLeft _ _ ih => exact .app ih (refl _)
  | appRight _ _ ih => exact .app (refl _) ih
  | joinLeft _ _ ih => exact .join ih (refl _)
  | joinRight _ _ ih => exact .join (refl _) ih
  | lam _ ih => exact .lam ih
  | bind _ ih => exact .bind ih

end InsertSection

private inductive SectionHead (a : Nat) : Head → Head → Prop where
  | same {zs tag xs ys} : List.Forall₂ (InsertSection a) xs ys →
      SectionHead a ⟨zs, tag, xs⟩ ⟨zs, tag, ys⟩
  | sectionTop (zs : List Nat) (ys : List (Expr 0)) :
      SectionHead a ⟨zs, none, []⟩ ⟨zs, some (.sec a), .code .top :: ys⟩

private theorem SectionHead.withBinder {a z : Nat} {h k : Head}
    (r : SectionHead a h k) : SectionHead a (h.withBinder z) (k.withBinder z) := by
  cases r with
  | same hs => exact .same hs
  | sectionTop _ _ => exact .sectionTop _ _

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hj : i < ys.length := h.length_eq ▸ hi
  exact ⟨ys[i], List.getElem?_eq_getElem hj, h.get hi hj⟩

private def ReplayExposure (a next : Nat) (t : Expr 0) (xs : List (Expr 0)) (last : Nat)
    (h : Head) : Prop :=
  ∀ {u ys}, InsertSection a t u → List.Forall₂ (InsertSection a) xs ys →
    ∃ k, Exposes next u ys last k ∧ SectionHead a h k

private def ReplayDefect (a next : Nat) (t : Expr 0) (name last : Nat) : Prop :=
  ∀ {u}, InsertSection a t u → BadForward next u name last

private theorem Exposes.insertSection {a next last : Nat} {t : Expr 0} {xs : List (Expr 0)}
    {h : Head} (run : Exposes next t xs last h) : ReplayExposure a next t xs last h := by
  refine Exposes.rec (motive_1 := fun n t xs l h _ => ReplayExposure a n t xs l h)
    (motive_2 := fun n t b l _ => ReplayDefect a n t b l)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ u ys ht hs
    cases ht with
    | code => exact ⟨_, .top, .same .nil⟩
    | sectionTop => exact ⟨_, .app (.atom (by intro i h; cases h)), .sectionTop [] ys⟩
  · intro _ b _ hbare u ys ht hs
    cases ht
    exact ⟨_, .atom (fun i hi => List.eq_nil_of_length_eq_zero (by rw [← hs.length_eq, hbare i hi]; rfl)),
      .same hs⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | app hf hx =>
      obtain ⟨k, hk, hr⟩ := ih hf (.cons hx hs)
      exact ⟨k, .app hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    obtain ⟨k, hk, hr⟩ := ih (.code _) (.cons (.code _) hs)
    exact ⟨k, .codeApp hk, hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs =>
          obtain ⟨k, hk, hr⟩ := ih (.app (.app hf hx) (.app hg hx)) hs
          exact ⟨k, .s hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨k, hk, hr⟩ := ih hx hs
        exact ⟨k, .k hk, hr⟩
  · intro _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hx hs =>
      obtain ⟨k, hk, hr⟩ := ih hx hs
      exact ⟨k, .i hk, hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs =>
          obtain ⟨k, hk, hr⟩ := ih (.app hf (.app hg hx)) hs
          exact ⟨k, .b hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hx hs =>
        obtain ⟨k, hk, hr⟩ := ih (.app (.app hf hx) hx) hs
        exact ⟨k, .w hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨k, hk, hr⟩ := ih hx hs
        exact ⟨k, .jLeft hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    cases hs with
    | cons _ hs =>
      cases hs with
      | cons hy hs =>
        obtain ⟨k, hk, hr⟩ := ih hy hs
        exact ⟨k, .jRight hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | join hx _ =>
      obtain ⟨k, hk, hr⟩ := ih hx hs
      exact ⟨k, .joinLeft hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | join _ hy =>
      obtain ⟨k, hk, hr⟩ := ih hy hs
      exact ⟨k, .joinRight hk, hr⟩
  · intro next c _ _ _ short _ ih _ _ ht hs
    have hc : c ≠ .top := by rintro rfl; simp [arity] at short
    cases ht with
    | code =>
      obtain ⟨k, hk, hr⟩ := ih (.code _) (List.rel_append hs (.cons (.atom (.rigid next)) .nil))
      exact ⟨_, .etaCode (hs.length_eq ▸ short) hk, hr.withBinder⟩
    | sectionTop => exact (hc rfl).elim
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | lam hb =>
      cases hs with
      | cons hx hs =>
        obtain ⟨k, hk, hr⟩ := ih (hb.subst (fun _ => hx)) hs
        exact ⟨k, .beta hk, hr⟩
  · intro next _ _ _ _ ih _ _ ht hs
    cases ht with
    | lam hb =>
      cases hs
      obtain ⟨k, hk, hr⟩ := ih (hb.subst (fun _ => .atom (.rigid next))) .nil
      exact ⟨_, .lambda hk, hr.withBinder⟩
  · intro next _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | bind hb =>
      let pair : Fin 2 → Expr 0 := Fin.cases (.atom (.sec next)) (fun _ => .atom (.retract next))
      have hp (i : Fin 2) : InsertSection a (pair i) (pair i) := InsertSection.refl _
      obtain ⟨k, hk, hh⟩ := ih (hb.subst hp) hs
      exact ⟨k, .bind hk, hh⟩
  · intro _ b _ _ _ _ _ hmis ih _ _ ht hs
    cases ht
    cases hs with
    | cons hx hs =>
      obtain ⟨k, hk, hr⟩ := ih hx .nil
      cases hr with
      | same hr =>
        refine ⟨_, .mismatch hk ?_, .same .nil⟩
        intro hm
        exact hmis ⟨hm.1, hr.length_eq.trans hm.2⟩
      | sectionTop zs ys =>
        by_cases he : a = b
        · subst b
          by_cases hl : ys.length = zs.length
          · exact ⟨_, .payload hk hl .top, .same .nil⟩
          · exact ⟨_, .mismatch hk (fun hm => hl (Nat.add_right_cancel hm.2)), .same .nil⟩
        · exact ⟨_, .mismatch hk (fun hm => he (Atom.sec.inj (Option.some.inj hm.1))), .same .nil⟩
  · intro _ _ _ _ _ _ z _ _ _ _ hlen _ ih ihp _ _ ht hs
    cases ht
    cases hs with
    | cons hx hs =>
      obtain ⟨k, hk, hr⟩ := ih hx .nil
      cases hr with
      | same hr =>
        cases hr with
        | cons hp hf =>
          obtain ⟨q, hq, hr⟩ := ihp (hp.round z) hs
          exact ⟨q, .payload hk (hf.length_eq.symm.trans hlen) hq, hr⟩
  · intro _ _ _ _ _ _ z _ _ _ _ name _ hlen hf hn _ ih ihb _ _ ht hs
    cases ht
    cases hs with
    | cons hx _ =>
      obtain ⟨k, hk, hr⟩ := ih hx .nil
      cases hr with
      | same hr =>
        cases hr with
        | cons _ hfields =>
          obtain ⟨y, hy, hrel⟩ := forall₂_getElem? hfields hf
          exact ⟨_, .forwarding hk (hfields.length_eq.symm.trans hlen) hy hn
            (ihb (hrel.round (z.filter (· != name)))), .same .nil⟩
  · intro _ _ _ _ _ _ hmis ih _ ht
    obtain ⟨k, hk, hr⟩ := ih ht .nil
    cases hr with
    | same hr =>
      exact .mismatch hk (hmis.imp id (fun hn he => hn (hr.length_eq.trans he)))
    | sectionTop =>
      exact .mismatch hk (Or.inl (by intro h; cases h))
  · intro _ _ _ _ _ _ _ _ name _ htag hlen hf hn _ ih ihb _ ht
    obtain ⟨k, hk, hr⟩ := ih ht .nil
    cases hr with
    | same hr =>
      obtain ⟨y, hy, hrel⟩ := forall₂_getElem? hr hf
      exact .field hk htag (hr.length_eq.symm.trans hlen) hy hn (ihb (hrel.round _))
    | sectionTop => cases htag

/-- A section of TOP is TOP in arbitrary contexts, including contexts
that place the hole in a live retraction's argument. -/
theorem contextual_section_top {n : Nat} (a : Nat) :
    let t : Expr n := .app (.atom (.sec a)) (.code .top)
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  refine ⟨contextual_le_top _, ?_⟩
  intro c h
  have rel := InsertSection.sectionTop (a := a) (n := n) |>.fill c
  let result := c.fill (.app (.atom (.sec a)) (.code .top))
  let next := max (c.fill (.code .top)).nameBound result.nameBound
  have hsrc : LiveAt next (c.fill (.code .top)) := LiveAt.of_bound (Nat.le_max_left _ _)
  have hres : LiveAt next result := LiveAt.of_bound (Nat.le_max_right _ _)
  obtain ⟨l, q, obs⟩ := converges_rebase (LiveAt.of_bound (Nat.le_refl _)) hsrc h
  obtain ⟨k, hk, _⟩ := obs.insertSection rel .nil
  exact converges_rebase hres (LiveAt.of_bound (Nat.le_refl _)) ⟨l, k, hk⟩

end Hstar.GenericABind
