module

public import Hstar.GenericABind.Counterexamples

/-! Exact laws for a generic retraction in a head state. These compare
head exposures with any pending stack. -/

@[expose] public section

namespace Hstar.GenericABind

private inductive Response (a : Nat) (args : List (Expr 0)) : Nat → Head → Nat → Head → Prop where
  | mismatch {mid h} : ¬ h.matches a → Response a args mid h mid .top
  | payload {mid last z x fields h} :
      fields.length = z.length → Exposes mid (x.round z) args last h →
      Response a args mid ⟨z, some (.sec a), x :: fields⟩ last h
  | forwarding {mid last z x fields} {i : Nat} {arg : Expr 0} {name : Nat} :
      fields.length = z.length →
      fields[i]? = some arg → z[i]? = some name →
      BadForward mid (arg.round (z.filter (· != name))) name last →
      Response a args mid ⟨z, some (.sec a), x :: fields⟩ last .top

private theorem retract_exposes_iff {a next last : Nat} {t : Expr 0}
    {xs : List (Expr 0)} {h : Head} :
    Exposes next (retract a t) xs last h ↔
      ∃ mid input, Exposes next t [] mid input ∧ Response a xs mid input last h := by
  constructor
  · intro h
    cases h with
    | app h =>
      cases h with
      | atom ht => cases ht a rfl
      | mismatch he hn => exact ⟨_, _, he, .mismatch hn⟩
      | payload he hl hp => exact ⟨_, _, he, .payload hl hp⟩
      | forwarding he hl ha hn hf => exact ⟨_, _, he, .forwarding hl ha hn hf⟩
  · rintro ⟨mid, input, he, hr⟩
    apply Exposes.app
    cases hr with
    | mismatch hn => exact .mismatch he hn
    | payload hl hp => exact .payload he hl hp
    | forwarding hl ha hn hf => exact .forwarding he hl ha hn hf

theorem retract_strict_head {a next last : Nat} {t : Expr 0}
    {xs : List (Expr 0)} {h : Head} (run : Exposes next (retract a t) xs last h) :
    ∃ mid input, Exposes next t [] mid input := by
  obtain ⟨mid, input, he, _⟩ := retract_exposes_iff.mp run
  exact ⟨mid, input, he⟩

theorem retract_congr_input_head {a next last : Nat} {t u : Expr 0}
    {xs : List (Expr 0)} {h : Head}
    (eq : ∀ mid input, Exposes next t [] mid input ↔ Exposes next u [] mid input) :
    Exposes next (retract a t) xs last h ↔ Exposes next (retract a u) xs last h := by
  simp only [retract_exposes_iff, eq]

private theorem exposes_section {a next last : Nat} {x : Expr 0} {h : Head} :
    Exposes next (.app (.atom (.sec a)) x) [] last h ↔
      last = next ∧ h = ⟨[], some (.sec a), [x]⟩ := by
  constructor
  · intro run
    cases run with
    | app run =>
      cases run with
      | atom => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .app (.atom (by intro i hi; cases hi))

theorem Expr.round_nil {n : Nat} (x : Expr n) : x.round [] = x := by
  induction x with
  | var | code => rfl
  | atom a => cases a <;> simp [Expr.round]
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.round, hf, hx]
  | lam _ h | bind _ h => simp only [Expr.round, h]

theorem retract_section_head (a next last : Nat) (x : Expr 0) (xs : List (Expr 0)) (h : Head) :
    Exposes next (retract a (.app (.atom (.sec a)) x)) xs last h ↔ Exposes next x xs last h := by
  rw [retract_exposes_iff]
  constructor
  · rintro ⟨mid, input, he, hr⟩
    obtain ⟨rfl, rfl⟩ := exposes_section.mp he
    cases hr with
    | mismatch hn => exact (hn ⟨rfl, rfl⟩).elim
    | payload _ hp => simpa only [Expr.round_nil] using hp
    | forwarding _ harg _ _ => simp at harg
  · intro he
    exact ⟨next, _, exposes_section.mpr ⟨rfl, rfl⟩, .payload rfl (by simpa only [Expr.round_nil])⟩

theorem retract_other_section_head {a b : Nat} (hne : a ≠ b)
    (next last : Nat) (x : Expr 0) (xs : List (Expr 0)) (h : Head) :
    Exposes next (retract a (.app (.atom (.sec b)) x)) xs last h ↔
      last = next ∧ h = .top := by
  rw [retract_exposes_iff]
  constructor
  · rintro ⟨mid, input, he, hr⟩
    obtain ⟨rfl, rfl⟩ := exposes_section.mp he
    cases hr with
    | mismatch => exact ⟨rfl, rfl⟩
    | payload | forwarding => exact (hne rfl).elim
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, exposes_section.mpr ⟨rfl, rfl⟩, .mismatch ?_⟩
    intro hm
    exact hne (Atom.sec.inj (Option.some.inj hm.1)).symm

private theorem exposes_join_iff {next last : Nat} {x y : Expr 0}
    {xs : List (Expr 0)} {h : Head} :
    Exposes next (.join x y) xs last h ↔
      Exposes next x xs last h ∨ Exposes next y xs last h := by
  constructor
  · intro he
    cases he with
    | joinLeft hl => exact Or.inl hl
    | joinRight hr => exact Or.inr hr
  · rintro (hl | hr)
    · exact .joinLeft hl
    · exact .joinRight hr

theorem retract_join_head (a next last : Nat) (x y : Expr 0) (xs : List (Expr 0)) (h : Head) :
    Exposes next (retract a (.join x y)) xs last h ↔
      Exposes next (.join (retract a x) (retract a y)) xs last h := by
  rw [exposes_join_iff, retract_exposes_iff, retract_exposes_iff, retract_exposes_iff]
  constructor
  · rintro ⟨mid, input, he, hr⟩
    rcases exposes_join_iff.mp he with hl | hr'
    · exact Or.inl ⟨mid, input, hl, hr⟩
    · exact Or.inr ⟨mid, input, hr', hr⟩
  · rintro (⟨mid, input, hl, hr⟩ | ⟨mid, input, hr', hr⟩)
    · exact ⟨mid, input, .joinLeft hl, hr⟩
    · exact ⟨mid, input, .joinRight hr', hr⟩

end Hstar.GenericABind
