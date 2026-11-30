module

import Mathlib.Data.Nat.Basic
import Hstar.GenericABind.Relabel
import Mathlib.Data.List.Forall2
public import Hstar.GenericABind.Contexts
import Hstar.GenericABind.RetractionOrder
import Hstar.GenericABind.Projection

/-! Two section spines can stand in for TOP throughout a closing context.
A recognized section either returns a TOP payload or detects a closed
converging extra field that cannot forward the fresh binder. -/

@[expose] public section

namespace Hstar.GenericABind

private def withClosedField {n : Nat} (a : Nat) (x : Expr 0) : Expr n :=
  ((Expr.atom (.sec a)).app (.code .bot)).app (x.rename Fin.elim0)

/-- Replace selected TOP occurrences by a section spine at one live pair. -/
private inductive InsertSection (a : Nat) (field : Expr 0) : {n : Nat} → Expr n → Expr n → Prop where
  | var {n : Nat} (i : Fin n) : InsertSection a field (.var i) (.var i)
  | code {n : Nat} (c : Observation.Code) : InsertSection a field (.code (n := n) c) (.code c)
  | atom {n : Nat} (b : Atom) : InsertSection a field (.atom (n := n) b) (.atom b)
  | sectionTop {n : Nat} : InsertSection a field (.code (n := n) .top) (.app (.atom (.sec a)) (.code .top))
  | sectionField {n : Nat} : InsertSection a field (.code (n := n) .top) (withClosedField a field)
  | app {n : Nat} {f g x y : Expr n} :
      InsertSection a field f g → InsertSection a field x y → InsertSection a field (f.app x) (g.app y)
  | join {n : Nat} {f g x y : Expr n} :
      InsertSection a field f g → InsertSection a field x y → InsertSection a field (f.join x) (g.join y)
  | lam {n : Nat} {b d : Expr (n + 1)} :
      InsertSection a field b d → InsertSection a field b.lam d.lam
  | bind {n : Nat} {b d : Expr (n + 2)} :
      InsertSection a field b d → InsertSection a field b.bind d.bind

namespace InsertSection

private theorem refl {a n : Nat} {field : Expr 0} (t : Expr n) : InsertSection a field t t := by
  induction t with
  | var i => exact .var i
  | code c => exact .code c
  | atom b => exact .atom b
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

private theorem rename {a n m : Nat} {field : Expr 0} {t u : Expr n} (h : InsertSection a field t u) (ρ : Fin n → Fin m) :
    InsertSection a field (t.rename ρ) (u.rename ρ) := by
  induction h generalizing m with
  | var => exact .var _
  | code c => exact .code c
  | atom b => exact .atom b
  | sectionTop => exact .sectionTop
  | sectionField =>
    simpa only [Expr.rename, withClosedField, Expr.rename_closed] using
      (InsertSection.sectionField (a := a) (field := field) (n := m))
  | app _ _ hf hx => exact .app (hf _) (hx _)
  | join _ _ hf hx => exact .join (hf _) (hx _)
  | lam _ hb => exact .lam (hb _)
  | bind _ hb => exact .bind (hb _)

private theorem lift {a n m : Nat} {field : Expr 0} {σ τ : Fin n → Expr m}
    (h : ∀ i, InsertSection a field (σ i) (τ i)) :
    ∀ i, InsertSection a field (Expr.liftSub σ i) (Expr.liftSub τ i) :=
  fun i => Fin.cases (.var 0) (fun j => (h j).rename Fin.succ) i

private theorem subst {a n m : Nat} {field : Expr 0} {t u : Expr n} (h : InsertSection a field t u)
    {σ τ : Fin n → Expr m} (hs : ∀ i, InsertSection a field (σ i) (τ i)) :
    InsertSection a field (t.subst σ) (u.subst τ) := by
  induction h generalizing m with
  | var i => exact hs i
  | code c => exact .code c
  | atom b => exact .atom b
  | sectionTop => exact .sectionTop
  | sectionField =>
    simpa only [Expr.subst, withClosedField, Expr.subst_closed] using
      (InsertSection.sectionField (a := a) (field := field) (n := m))
  | app _ _ hf hx => exact .app (hf hs) (hx hs)
  | join _ _ hf hx => exact .join (hf hs) (hx hs)
  | lam _ hb => exact .lam (hb (lift hs))
  | bind _ hb => exact .bind (hb (lift (lift hs)))

private theorem round {a n : Nat} {field : Expr 0} {t u : Expr n} (h : InsertSection a field t u) (ns : List Nat)
    (hs : ∀ i ∈ ns, field.nameBound ≤ i) : InsertSection a field (t.round ns) (u.round ns) := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom b => exact refl _
  | sectionTop => exact .sectionTop
  | @sectionField d =>
    have eq := ((LiveAt.of_bound (t := field) le_rfl).rename (Fin.elim0 : Fin 0 → Fin d)).round_above ns hs
    simpa only [withClosedField, Expr.round, eq] using
      (InsertSection.sectionField (a := a) (field := field) (n := d))
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

private theorem fill {a n m : Nat} {field : Expr 0} {t u : Expr n} (h : InsertSection a field t u) (c : Context n m) :
    InsertSection a field (c.fill t) (c.fill u) := by
  induction c with
  | hole => exact h
  | appLeft _ _ ih => exact .app ih (refl _)
  | appRight _ _ ih => exact .app (refl _) ih
  | joinLeft _ _ ih => exact .join ih (refl _)
  | joinRight _ _ ih => exact .join (refl _) ih
  | lam _ ih => exact .lam ih
  | bind _ ih => exact .bind ih

end InsertSection

private inductive SectionHead (a : Nat) (field : Expr 0) :
    Nat → Head → Nat → Head → Prop where
  | same {last zs tag xs ys} : List.Forall₂ (InsertSection a field) xs ys →
      SectionHead a field last ⟨zs, tag, xs⟩ last ⟨zs, tag, ys⟩
  | top {last last' zs zs'} :
      SectionHead a field last ⟨zs, none, []⟩ last' ⟨zs', none, []⟩
  | sectionTop {last} (zs : List Nat) (ys : List (Expr 0)) :
      SectionHead a field last ⟨zs, none, []⟩ last ⟨zs, some (.sec a), .code .top :: ys⟩
  | sectionField {last} (zs : List Nat) (ys : List (Expr 0)) :
      SectionHead a field last ⟨zs, none, []⟩ last ⟨zs, some (.sec a), .code .bot :: field :: ys⟩

private theorem SectionHead.withBinder {a z last last' : Nat} {field : Expr 0} {h k : Head}
    (r : SectionHead a field last h last' k) :
    SectionHead a field last (h.withBinder z) last' (k.withBinder z) := by
  cases r with
  | same hs => exact .same hs
  | top => exact .top
  | sectionTop _ _ => exact .sectionTop _ _
  | sectionField _ _ => exact .sectionField _ _

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hj : i < ys.length := h.length_eq ▸ hi
  exact ⟨ys[i], List.getElem?_eq_getElem hj, h.get hi hj⟩

private theorem badForward_closed_field {field : Expr 0} (h : Observes field)
    {name next : Nat} (hlo : field.nameBound ≤ name) (hhi : name < next) :
    ∃ last, BadForward next field name last := by
  obtain ⟨last, head, run⟩ := h
  let start := field.nameBound
  have hnext : start ≤ next := by omega
  let ρ (i : Nat) := if i < start then i else i + (next - start)
  have inj : Function.Injective ρ := by
    intro i j h
    dsimp only [ρ] at h
    split at h <;> split at h <;> omega
  have hr := run.relabel ρ inj (fun i hi _ => by
    have h := Nat.not_lt_of_ge (show start ≤ i from hi)
    have h' := Nat.not_lt_of_ge (show start ≤ i + 1 from hi.trans (Nat.le_succ i))
    simp only [ρ, h, h', ite_false]
    omega)
  have hfix := (LiveAt.of_bound (t := field) le_rfl).relabel_eq (ρ := ρ)
    (fun i hi => by simp [ρ, start, hi])
  rw [hfix, List.map_nil, show ρ start = next by simp [ρ]; omega] at hr
  refine ⟨_, .mismatch hr (Or.inl ?_)⟩
  intro hh
  obtain ⟨a, _, he⟩ := Option.map_eq_some_iff.mp hh
  cases a with
  | rigid i =>
    change Atom.rigid (ρ i) = Atom.rigid name at he
    have h' := Atom.rigid.inj he
    dsimp only [ρ] at h'
    split at h' <;> omega
  | retract | sec => cases he

private def ReplayExposure (a : Nat) (field : Expr 0) (next : Nat) (t : Expr 0)
    (xs : List (Expr 0)) (last : Nat) (h : Head) : Prop :=
  ∀ {u ys}, field.nameBound ≤ next → LiveAt next t → LiveStack next xs →
    InsertSection a field t u → List.Forall₂ (InsertSection a field) xs ys →
    ∃ last' k, Exposes next u ys last' k ∧ SectionHead a field last h last' k

private def ReplayDefect (a : Nat) (field : Expr 0) (next : Nat) (t : Expr 0) (name : Nat) : Prop :=
  ∀ {u}, field.nameBound ≤ next → LiveAt next t → InsertSection a field t u →
    ∃ last', BadForward next u name last'

private theorem Exposes.insertSection {a next last : Nat} {field t : Expr 0} {xs : List (Expr 0)}
    {h : Head} (run : Exposes next t xs last h) (hfield : Observes field) :
    ReplayExposure a field next t xs last h := by
  refine Exposes.rec (motive_1 := fun n t xs l h _ => ReplayExposure a field n t xs l h)
    (motive_2 := fun n t b _ _ => ReplayDefect a field n t b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ u ys _ _ _ ht _
    cases ht with
    | code => exact ⟨_, _, .top, .same .nil⟩
    | sectionTop => exact ⟨_, _, .app (.atom (by intro i h; cases h)), .sectionTop [] ys⟩
    | sectionField =>
      simpa only [withClosedField, Expr.rename_closed_zero] using
        (show ∃ l k, Exposes _ (((Expr.atom (.sec a)).app (.code .bot)).app field) ys l k ∧
          SectionHead a field _ .top l k from
          ⟨_, _, .app (.app (.atom (by intro i h; cases h))), .sectionField [] ys⟩)
  · intro _ b _ hbare u ys _ _ _ ht hs
    cases ht
    exact ⟨_, _, .atom (fun i hi => List.eq_nil_of_length_eq_zero (by rw [← hs.length_eq, hbare i hi]; rfl)),
      .same hs⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase hsrc hx ht hs
    cases ht with
    | app hf ha =>
      cases hsrc with
      | app hsl hsa =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hsl (.cons hsa hx) hf (.cons ha hs)
        exact ⟨l, k, .app hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    obtain ⟨l, k, hk, hr⟩ := ih hbase (.code _) (.cons (.code _) hx) (.code _) (.cons (.code _) hs)
    exact ⟨l, k, .codeApp hk, hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons ha hs =>
          obtain ⟨l, k, hk, hr⟩ := ih hbase
            (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head))
            hx.tail.tail.tail (.app (.app hf ha) (.app hg ha)) hs
          exact ⟨l, k, .s hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head hx.tail.tail ha hs
        exact ⟨l, k, .k hk, hr⟩
  · intro _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha hs =>
      obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head hx.tail ha hs
      exact ⟨l, k, .i hk, hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons ha hs =>
          obtain ⟨l, k, hk, hr⟩ := ih hbase
            (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
            (.app hf (.app hg ha)) hs
          exact ⟨l, k, .b hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons ha hs =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase (.app (.app hx.head hx.tail.head) hx.tail.head)
          hx.tail.tail (.app (.app hf ha) ha) hs
        exact ⟨l, k, .w hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha hs =>
      cases hs with
      | cons _ hs =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head hx.tail.tail ha hs
        exact ⟨l, k, .jLeft hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons _ hs =>
      cases hs with
      | cons ha hs =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hx.tail.head hx.tail.tail ha hs
        exact ⟨l, k, .jRight hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase hsrc hx ht hs
    cases ht with
    | join ha _ =>
      cases hsrc with
      | join hl _ =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hl hx ha hs
        exact ⟨l, k, .joinLeft hk, hr⟩
  · intro _ _ _ _ _ _ _ ih _ _ hbase hsrc hx ht hs
    cases ht with
    | join _ ha =>
      cases hsrc with
      | join _ hl =>
        obtain ⟨l, k, hk, hr⟩ := ih hbase hl hx ha hs
        exact ⟨l, k, .joinRight hk, hr⟩
  · intro next c _ _ _ short _ ih _ _ hbase _ hx ht hs
    have hc : c ≠ .top := by rintro rfl; simp [arity] at short
    cases ht with
    | code =>
      obtain ⟨l, k, hk, hr⟩ := ih (hbase.trans (Nat.le_succ _)) (.code _)
        ((hx.weaken (Nat.le_succ _)).append (.cons (.atom _ (Nat.lt_succ_self _)) (.nil _)))
        (.code _) (List.rel_append hs (.cons (.atom (.rigid next)) .nil))
      exact ⟨l, _, .etaCode (hs.length_eq ▸ short) hk, hr.withBinder⟩
    | sectionTop | sectionField => exact (hc rfl).elim
  · intro _ _ _ _ _ _ _ ih _ _ hbase hsrc hx ht hs
    cases ht with
    | lam hb =>
      cases hsrc with
      | lam hbl =>
        cases hs with
        | cons ha hs =>
          obtain ⟨l, k, hk, hr⟩ := ih hbase (hbl.beta hx.head) hx.tail (hb.subst (fun _ => ha)) hs
          exact ⟨l, k, .beta hk, hr⟩
  · intro next _ _ _ _ ih _ _ hbase hsrc _ ht hs
    cases ht with
    | lam hb =>
      cases hsrc with
      | lam hbl =>
        cases hs
        obtain ⟨l, k, hk, hr⟩ := ih (hbase.trans (Nat.le_succ _))
          ((hbl.weaken (Nat.le_succ _)).beta (.atom _ (Nat.lt_succ_self _))) (.nil _)
          (hb.subst (fun _ => .atom (.rigid next))) .nil
        exact ⟨l, _, .lambda hk, hr.withBinder⟩
  · intro next _ _ _ _ _ ih _ _ hbase hsrc hx ht hs
    cases ht with
    | bind hb =>
      cases hsrc with
      | bind hbl =>
        let pair : Fin 2 → Expr 0 := Fin.cases (.atom (.sec next)) (fun _ => .atom (.retract next))
        have hp (i : Fin 2) : InsertSection a field (pair i) (pair i) := InsertSection.refl _
        obtain ⟨l, k, hk, hr⟩ := ih (hbase.trans (Nat.le_succ _)) hbl.openPair
          (hx.weaken (Nat.le_succ _)) (hb.subst hp) hs
        exact ⟨l, k, .bind hk, hr⟩
  · intro next b _ _ _ _ source hmis ih _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha _ =>
      obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head (.nil _) ha .nil
      cases hr with
      | same hr =>
        refine ⟨_, _, .mismatch hk ?_, .top⟩
        intro hm
        exact hmis ⟨hm.1, hr.length_eq.trans hm.2⟩
      | top =>
        exact ⟨_, _, .mismatch hk (by simp [Head.matches]), .top⟩
      | sectionTop zs ys =>
        by_cases he : a = b
        · subst b
          by_cases hl : ys.length = zs.length
          · exact ⟨_, _, .payload hk hl .top, .top⟩
          · exact ⟨_, _, .mismatch hk (fun hm => hl (Nat.add_right_cancel hm.2)), .top⟩
        · exact ⟨_, _, .mismatch hk (fun hm => he (Atom.sec.inj (Option.some.inj hm.1))), .top⟩
      | sectionField zs ys =>
        by_cases he : a = b
        · subst b
          by_cases hl : (field :: ys).length = zs.length
          · cases zs with
            | nil => simp at hl
            | cons name zs =>
              have hscope := source.live hx.head (.nil _)
              have hz := hscope.fresh name (by simp)
              have hf := LiveAt.of_bound (t := field) le_rfl
              have eq := hf.round_above ((name :: zs).filter (· != name))
                (fun i hi => hbase.trans (hscope.fresh i (List.mem_filter.mp hi).1).1)
              obtain ⟨l', bad⟩ := badForward_closed_field hfield (hbase.trans hz.1) hz.2
              rw [← eq] at bad
              exact ⟨l', _, Exposes.forwarding (i := 0) hk hl rfl rfl bad, .top⟩
          · exact ⟨_, _, .mismatch hk (fun hm => hl (Nat.add_right_cancel hm.2)), .top⟩
        · exact ⟨_, _, .mismatch hk (fun hm => he (Atom.sec.inj (Option.some.inj hm.1))), .top⟩
  · intro _ _ _ _ _ _ z _ _ _ source hlen _ ih ihp _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha hs =>
      obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head (.nil _) ha .nil
      cases hr with
      | same hr =>
        cases hr with
        | cons hp hf =>
          have hscope := source.live hx.head (.nil _)
          obtain ⟨l', q, hq, hr⟩ := ihp (hbase.trans hscope.advance)
            (hscope.args.head.round _) (hx.tail.weaken hscope.advance)
            (hp.round z (fun i hi => hbase.trans (hscope.fresh i hi).1)) hs
          exact ⟨l', q, .payload hk (hf.length_eq.symm.trans hlen) hq, hr⟩
  · intro _ _ _ _ _ _ z _ _ _ _ name source hlen hf hn _ ih ihb _ _ hbase _ hx ht hs
    cases ht
    cases hs with
    | cons ha _ =>
      obtain ⟨l, k, hk, hr⟩ := ih hbase hx.head (.nil _) ha .nil
      cases hr with
      | same hr =>
        cases hr with
        | cons _ hfields =>
          have hscope := source.live hx.head (.nil _)
          obtain ⟨y, hy, hrel⟩ := forall₂_getElem? hfields hf
          obtain ⟨l', hb⟩ := ihb (hbase.trans hscope.advance)
            ((hscope.args.tail _ (List.mem_of_getElem? hf)).round _)
            (hrel.round _ (fun i hi => hbase.trans (hscope.fresh i (List.mem_filter.mp hi).1).1))
          exact ⟨l', _, .forwarding hk (hfields.length_eq.symm.trans hlen) hy hn hb, .top⟩
  · intro _ _ _ _ _ _ hmis ih _ hbase hsrc ht
    obtain ⟨l, k, hk, hr⟩ := ih hbase hsrc (.nil _) ht .nil
    cases hr with
    | same hr =>
      refine ⟨_, .mismatch hk ?_⟩
      rcases hmis with h | h
      · exact Or.inl h
      · exact Or.inr (fun he => h (hr.length_eq.trans he))
    | top | sectionTop | sectionField =>
      exact ⟨_, .mismatch hk (Or.inl (by intro h; cases h))⟩
  · intro _ _ _ _ _ _ _ _ name source htag hlen hf hn _ ih ihb _ hbase hsrc ht
    obtain ⟨l, k, hk, hr⟩ := ih hbase hsrc (.nil _) ht .nil
    cases hr with
    | same hr =>
      have hscope := source.live hsrc (.nil _)
      obtain ⟨y, hy, hrel⟩ := forall₂_getElem? hr hf
      obtain ⟨l', hb⟩ := ihb (hbase.trans hscope.advance)
        ((hscope.args _ (List.mem_of_getElem? hf)).round _)
        (hrel.round _ (fun i hi => hbase.trans (hscope.fresh i (List.mem_filter.mp hi).1).1))
      exact ⟨l', .field hk htag (hr.length_eq.symm.trans hlen) hy hn hb⟩
    | top | sectionTop | sectionField => cases htag

private theorem less_of_insertSection {n a : Nat} {field : Expr 0} {u : Expr n}
    (hfield : Observes field) (h : InsertSection a field (.code .top) u) :
    Less (.code .top) u := by
  intro c obs
  let next := max (c.fill (.code .top)).nameBound (max (c.fill u).nameBound field.nameBound)
  have hsrc : LiveAt next (c.fill (.code .top)) := LiveAt.of_bound (Nat.le_max_left _ _)
  have hres : LiveAt next (c.fill u) :=
    LiveAt.of_bound ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  have hbase : field.nameBound ≤ next := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  obtain ⟨l, q, run⟩ := converges_rebase (LiveAt.of_bound le_rfl) hsrc obs
  obtain ⟨l', k, hk, _⟩ := run.insertSection hfield hbase hsrc (.nil _) (h.fill c) .nil
  exact converges_rebase hres (LiveAt.of_bound le_rfl) ⟨l', k, hk⟩

/-- A section of TOP is TOP in arbitrary contexts, including contexts
that place the hole in a live retraction's argument. -/
theorem contextual_section_top {n : Nat} (a : Nat) :
    let t : Expr n := .app (.atom (.sec a)) (.code .top)
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  exact ⟨contextual_le_top _, less_of_insertSection (field := .code .top) ⟨0, _, .top⟩ .sectionTop⟩

/-- An extra closed converging field cannot forward any binder introduced
during inspection. A section of BOT with such a field is contextually TOP. -/
theorem contextual_section_closed_field_top (a : Nat) {x : Expr 0} (hx : Observes x) :
    Less (.code .top) (((Expr.atom (.sec a)).app (.code .bot)).app x) := by
  simpa only [withClosedField, Expr.rename_closed_zero] using
    (less_of_insertSection (n := 0) hx (InsertSection.sectionField (a := a)))

end Hstar.GenericABind
