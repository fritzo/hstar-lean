module

public import Hstar.LeastFixedPoint
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.ToAdditive
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-!
# Finite observation approximation of operational fixed points

Every successful observation of a fixed point, in an arbitrary context,
already succeeds on a finite bottom-based unfolding. This is proved by
induction on the concrete head computation, including duplicated occurrences.
-/

@[expose] public section

namespace Hstar.Observation

theorem HeadLess.refl (t : Code) : HeadLess t t := fun _ h => h

theorem HeadLess.trans {t u v : Code} (h : HeadLess t u) (h' : HeadLess u v) :
    HeadLess t v := fun args ht => h' args (h args ht)

theorem HeadLess.replace {a b t u : Code} (hab : HeadLess a b) (h : Replace a b t u) :
    HeadLess t u := by
  intro args ht
  obtain ⟨n, hn⟩ := ht.bounded
  exact hab.transfer n hn h (Replace.list_refl a b args)

theorem HeadLess.app {f g x y : Code} (hf : HeadLess f g) (hx : HeadLess x y) :
    HeadLess (.app f x) (.app g y) := by
  have hfg : HeadLess (.app f x) (.app g x) := by
    intro args h
    exact .app (hf _ ((succeeds_app _ _ _).mp h))
  exact hfg.trans (hx.replace (.app (.refl x y g) .hole))

theorem HeadLess.applyArgs {f g : Code} {args rest : List Code} (hf : HeadLess f g)
    (hs : List.Forall₂ HeadLess args rest) : HeadLess (f.applyArgs args) (g.applyArgs rest) := by
  induction hs generalizing f g with
  | nil => exact hf
  | cons hx _ ih => exact ih (hf.app hx)

theorem HeadLess.stacks {f g : Code} {args rest : List Code} (hf : HeadLess f g)
    (hs : List.Forall₂ HeadLess args rest) (h : Succeeds f args) : Succeeds g rest := by
  have hin : Succeeds (f.applyArgs args) [] := by
    simpa only [List.append_nil] using (succeeds_applyArgs f args []).mpr (by simpa using h)
  have hout := (hf.applyArgs hs) [] hin
  simpa only [List.append_nil] using (succeeds_applyArgs g rest []).mp hout

/-- Change the substituted value while retaining the syntactic replacement pattern. -/
theorem Replace.rebase {p q source t : Code} (h : Replace p q source t) (r : Code) :
    ∃ u, Replace p r source u ∧ Replace r q u t := by
  induction h with
  | hole => exact ⟨r, .hole, .hole⟩
  | s => exact ⟨.s, .s, .s⟩
  | k => exact ⟨.k, .k, .k⟩
  | j => exact ⟨.j, .j, .j⟩
  | i => exact ⟨.ident, .i, .i⟩
  | b => exact ⟨.compose, .b, .b⟩
  | w => exact ⟨.copy, .w, .w⟩
  | bot => exact ⟨.bot, .bot, .bot⟩
  | top => exact ⟨.top, .top, .top⟩
  | app _ _ ihf ihx =>
    obtain ⟨f, hf, hf'⟩ := ihf
    obtain ⟨x, hx, hx'⟩ := ihx
    exact ⟨.app f x, .app hf hx, .app hf' hx'⟩

theorem Replace.list_rebase {p q : Code} {xs ys : List Code}
    (h : List.Forall₂ (Replace p q) xs ys) (r : Code) :
    ∃ zs, List.Forall₂ (Replace p r) xs zs ∧ List.Forall₂ (Replace r q) zs ys := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons ht _ ih =>
    obtain ⟨z, hz, hz'⟩ := ht.rebase r
    obtain ⟨zs, hzs, hzs'⟩ := ih
    exact ⟨z :: zs, .cons hz hzs, .cons hz' hzs'⟩

namespace Code

def iterate (f : Code) : Nat → Code
  | 0 => .bot
  | n + 1 => .app f (iterate f n)

end Code

theorem iterate_le_succ (f : Code) (n : Nat) :
    HeadLess (.iterate f n) (.iterate f (n + 1)) := by
  induction n with
  | zero => exact fun args h => (not_succeeds_bot args h).elim
  | succ n ih => exact (HeadLess.refl f).app ih

theorem iterate_le_fixed (f : Code) (n : Nat) : HeadLess (.iterate f n) (.fixed f) := by
  induction n with
  | zero => exact fun args h => (not_succeeds_bot args h).elim
  | succ n ih =>
    exact ((HeadLess.refl f).app ih).trans (fun args h => (fixed_unfold_head f args).mpr h)

/-- Observation fuel bounds the required unfolding depth, uniformly in all replaced occurrences. -/
theorem fixed_approx_transfer (f : Code) (fuel : Nat) :
    ∀ (depth : Nat), fuel ≤ depth → ∀ {t u args rest}, Within fuel t args →
      Replace (.fixed f) (.iterate f depth) t u →
      List.Forall₂ (Replace (.fixed f) (.iterate f depth)) args rest → Succeeds u rest := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro depth hdepth t u args rest h ht hs
    have hrec : ∀ {m t u xs ys}, m < fuel → Within m t xs →
        Replace (.fixed f) (.iterate f depth) t u →
        List.Forall₂ (Replace (.fixed f) (.iterate f depth)) xs ys → Succeeds u ys :=
      fun hm hh hr hss => ih _ hm depth (by omega) hh hr hss
    cases ht with
    | hole =>
      obtain ⟨m, hm, hh⟩ := h.fixed_contract
      cases depth with
      | zero => omega
      | succ depth =>
        obtain ⟨middle, hlo, hhi⟩ := Replace.list_rebase hs (.iterate f depth)
        have hb := ih m hm depth (by omega) hh (.app (.refl _ _ f) .hole) hlo
        have hargs : List.Forall₂ HeadLess middle rest :=
          List.Forall₂.imp (fun _ _ h => (iterate_le_succ f depth).replace h) hhi
        exact (HeadLess.refl _).stacks hargs hb
    | app hf hx =>
      cases h with
      | app h => exact .app (hrec (Nat.lt_succ_self _) h hf (.cons hx hs))
    | s => exact h.fixed_transfer hrec hs
    | k => exact h.fixed_transfer hrec hs
    | j => exact h.fixed_transfer hrec hs
    | i => exact h.fixed_transfer hrec hs
    | b => exact h.fixed_transfer hrec hs
    | w => exact h.fixed_transfer hrec hs
    | bot => exact h.fixed_transfer hrec hs
    | top => exact h.fixed_transfer hrec hs

/-- A successful head trace already succeeds on a finite bottom-based iterate. -/
theorem fixed_succeeds_iff (f : Code) (args : List Code) :
    Succeeds (.fixed f) args ↔ ∃ n, Succeeds (.iterate f n) args := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.bounded
    exact ⟨n, fixed_approx_transfer f n n le_rfl hn .hole (Replace.list_refl _ _ args)⟩
  · rintro ⟨n, hn⟩
    exact iterate_le_fixed f n args hn

/-- Finite unfolding approximation holds in every program context. -/
theorem fixed_context_iff (f : Code) (c : Context) :
    Converges (c.fill (.fixed f)) ↔ ∃ n, Converges (c.fill (.iterate f n)) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := hk.bounded
    exact ⟨n, k, fixed_approx_transfer f n n le_rfl hn (c.replace _ _)
      (Replace.list_refl _ _ _)⟩
  · rintro ⟨n, hn⟩
    exact (iterate_le_fixed f n).contextual c hn

namespace Behavior

/-- Bottom-based finite unfoldings, in the observational quotient. -/
def unfold (f : Behavior) : Nat → Behavior
  | 0 => ⊥
  | n + 1 => app f (unfold f n)

theorem unfold_ofCode (f : Code) (n : Nat) :
    unfold (ofCode f) n = ofCode (.iterate f n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (app (ofCode f)) ih

theorem unfold_le_fixed (f : Behavior) (n : Nat) : unfold f n ≤ fixed f := by
  induction f using Quotient.inductionOn with | h f
  change unfold (ofCode f) n ≤ fixed (ofCode f)
  rw [unfold_ofCode, fixed_ofCode]
  exact (iterate_le_fixed f n).contextual

/-- A fixed point is the supremum of its finite unfoldings in this quotient. -/
theorem fixed_le_iff_unfold (f z : Behavior) :
    fixed f ≤ z ↔ ∀ n, unfold f n ≤ z := by
  constructor
  · intro h n
    exact (unfold_le_fixed f n).trans h
  · induction f using Quotient.inductionOn with | h f
    induction z using Quotient.inductionOn with | h z
    change (∀ n, unfold (ofCode f) n ≤ ofCode z) → Less (.fixed f) z
    intro h c hc
    obtain ⟨n, hn⟩ := (fixed_context_iff f c).mp hc
    have hnz : Less (.iterate f n) z := by
      simpa only [unfold_ofCode, ofCode_le] using h n
    exact hnz c hn

/-- Application in function position preserves this particular supremum. -/
theorem fixed_app_le_iff_unfold (f x z : Behavior) :
    app (fixed f) x ≤ z ↔ ∀ n, app (unfold f n) x ≤ z := by
  constructor
  · intro h n
    exact (app_mono (unfold_le_fixed f n) le_rfl).trans h
  · induction f using Quotient.inductionOn with | h f
    induction x using Quotient.inductionOn with | h x
    induction z using Quotient.inductionOn with | h z
    change (∀ n, app (unfold (ofCode f) n) (ofCode x) ≤ ofCode z) →
      Less (.app (.fixed f) x) z
    intro h c hc
    have hc' : Converges ((c.compose (.appLeft .hole x)).fill (.fixed f)) := by
      simpa only [Context.fill_compose, Context.fill] using hc
    obtain ⟨n, hn⟩ := (fixed_context_iff f (c.compose (.appLeft .hole x))).mp hc'
    have hnz : Less (.app (.iterate f n) x) z := by
      simpa only [unfold_ofCode, app_ofCode, ofCode_le] using h n
    apply hnz c
    simpa only [Context.fill_compose, Context.fill] using hn

theorem fixed_isLUB_unfold (f : Behavior) : IsLUB (Set.range (unfold f)) (fixed f) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact unfold_le_fixed f n
  · intro z hz
    exact (fixed_le_iff_unfold f z).mpr (fun n => hz ⟨n, rfl⟩)

/-- Agreement on a bottom-containing invariant suffices for equal least fixed points. -/
theorem fixed_eq_of_invariant (f g : Behavior) (P : Behavior → Prop) (hbot : P ⊥)
    (hstep : ∀ x, P x → P (app f x)) (hagree : ∀ x, P x → app f x = app g x) :
    fixed f = fixed g := by
  have h (n : Nat) : P (unfold f n) ∧ unfold f n = unfold g n := by
    induction n with
    | zero => exact ⟨hbot, rfl⟩
    | succ n ih =>
      exact ⟨hstep _ ih.1, (hagree _ ih.1).trans (congrArg (app g) ih.2)⟩
  have hr : Set.range (unfold f) = Set.range (unfold g) :=
    congrArg Set.range (funext fun n => (h n).2)
  have hf := fixed_isLUB_unfold f
  have hg := fixed_isLUB_unfold g
  rw [← hr] at hg
  exact (hf.2 hg.1).antisymm (hg.2 hf.1)

end Behavior

end Hstar.Observation
