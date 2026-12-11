module

public import Hstar.Oracle.CompletedConstants
public import Hstar.Oracle.ExtensionalCodes

/-!
# Transfer of H* rules to completed constants

Rules of pomagma's theories must hold when variables range over terms that
call a completed constant such as the oracle. This module proves the
general transfer principles for the semantics `OTerm.osem`:

* `osem_le_of_forall_interp`: identities that hold at every approximant
  hold in the completion;
* `osem_le_iff_app`: the completed order is pointwise extensional, by
  splitting a trace into its first argument and the rest;
* `osem_le_embed_bot_of_app_top` and `embed_top_le_osem_of_app_bot`: the
  rules reflecting BOT and TOP through application;
* `osem_Y_le` and `osem_V_le`: least-fixed-point and closure induction.

TOP is not compact in the completion (`not_compact_top`): the directed
family `e | K e | ... | K^n e` with `e = \x. x BOT` has no member equal to
TOP but has supremum `embed TOP`. So the TOP reflection rule cannot be
proved instance by instance; it follows from extensionality instead.
-/

@[expose] public noncomputable section

namespace Hstar.Observation

open Behavior
open Hstar.Quoting (konst konst_zero konst_succ_apply bots)
open Hstar.ClosedLambda

local notation "TOP" => (Top.top : Behavior)

namespace Behavior

theorem traces_mono {x y : Behavior} (h : x ≤ y) : x.traces ⊆ y.traces :=
  (traces_le_iff x y).mpr h

theorem nil_mem_traces_top : [] ∈ (TOP).traces := ⟨0, .top _⟩

/-- Probes pad with TOP, so the empty trace is the trace `[TOP]`. -/
theorem nil_mem_traces_iff (b : Behavior) : [] ∈ b.traces ↔ [] ∈ (app b TOP).traces := by
  rw [show TOP = ofCode .top from rfl, mem_traces_app]
  induction b using Quotient.inductionOn with | h t
  change Probe t [] ↔ Probe t [.top]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := hn.append [.top]
    simp only [List.nil_append] at this
    rwa [← List.replicate_succ', List.replicate_succ] at this
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa [List.replicate_succ] using hn⟩

end Behavior

namespace OTerm

variable {ι : Sort*} {X : ι → Behavior}

/-! ## Instance-wise identities -/

theorem osem_le_of_forall_interp {t u : OTerm} (h : ∀ o, interp o t ≤ interp o u) :
    osem X t ≤ osem X u :=
  iSup_mono fun i => (Completion.embed_le_iff _ _).mpr (h (X i))

/-! ## Pointwise extensionality -/

theorem mem_osem_cons (t : OTerm) (c : Code) (rest : List Code) :
    c :: rest ∈ (osem X t).carrier ↔ rest ∈ (osem X (app t (const (ofCode c)))).carrier := by
  simp only [osem, Completion.mem_iSup, Completion.mem_embed, interp, mem_traces_app]

theorem mem_osem_nil (t : OTerm) :
    [] ∈ (osem X t).carrier ↔ [] ∈ (osem X (app t (const TOP))).carrier := by
  simp only [osem, Completion.mem_iSup, Completion.mem_embed, interp]
  exact exists_congr fun _ => nil_mem_traces_iff _

/-- The completed order is extensional: compare all applications to codes. -/
theorem osem_le_iff_app [Nonempty ι] (hX : Directed (· ≤ ·) X) (t u : OTerm) :
    osem X t ≤ osem X u ↔
      ∀ c : Code, osem X (app t (const (ofCode c))) ≤ osem X (app u (const (ofCode c))) := by
  refine ⟨fun h c => osem_app_le hX h le_rfl, fun h args ha => ?_⟩
  cases args with
  | nil =>
      rw [mem_osem_nil] at ha ⊢
      exact h .top ha
  | cons c rest =>
      rw [mem_osem_cons] at ha ⊢
      exact h c ha

theorem embed_le_osem_iff [Nonempty ι] (hX : Directed (· ≤ ·) X) (b : Behavior) (u : OTerm) :
    Completion.embed b ≤ osem X u ↔
      ∀ c : Code, Completion.embed (Behavior.app b (ofCode c)) ≤ osem X (app u (const (ofCode c))) := by
  rw [← osem_const (X := X), osem_le_iff_app hX]
  simp only [osem, interp, iSup_const]

/-! ## Reflection of BOT and TOP -/

/-- `LESS APP f TOP BOT / LESS f BOT`. -/
theorem osem_le_embed_bot_of_app_top [Nonempty ι] (hX : Directed (· ≤ ·) X) {t : OTerm}
    (h : osem X (app t (const TOP)) ≤ Completion.embed ⊥) : osem X t ≤ Completion.embed ⊥ := by
  rw [← osem_const (X := X), osem_le_iff_app hX]
  intro c
  refine (osem_app_le hX le_rfl ?_).trans (h.trans ?_)
  · rw [osem_const, osem_const, Completion.embed_le_iff]
    exact _root_.le_top
  · simp only [osem, interp, bot_apply, iSup_const, le_rfl]

/-- `LESS TOP APP f BOT / LESS TOP f`, proved by extensionality since TOP is
not compact. -/
theorem embed_top_le_osem_of_app_bot [Nonempty ι] (hX : Directed (· ≤ ·) X) {t : OTerm}
    (h : Completion.embed TOP ≤ osem X (app t (const ⊥))) : Completion.embed TOP ≤ osem X t := by
  rw [embed_le_osem_iff hX]
  intro c
  rw [top_apply]
  refine h.trans (osem_app_le hX le_rfl ?_)
  rw [osem_const, osem_const, Completion.embed_le_iff]
  exact _root_.bot_le

/-! ## Least-fixed-point induction -/

/-- The operational fixed-point combinator `Y`. -/
abbrev Y : Behavior := Algebra.denote .leastFixedPoint

/-- `LESS APP f x x / LESS APP Y f x` over terms calling a completed constant. -/
theorem osem_Y_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {f x : OTerm}
    (h : osem X (app f x) ≤ osem X x) : osem X (app (const Y) f) ≤ osem X x := by
  refine iSup_le fun i => ?_
  change Completion.embed (Behavior.app Y (interp (X i) f)) ≤ _
  rw [leastFixedPoint_apply]
  have hu : ∀ n, Completion.embed (unfold (interp (X i) f) n) ≤ osem X x := by
    intro n
    induction n with
    | zero => exact Completion.embed_bot_le _
    | succ n ih =>
        refine (embed_le_osem X (app f (const (unfold (interp (X i) f) n))) i).trans ?_
        refine (osem_app_le hX le_rfl ?_).trans h
        rwa [osem_const]
  intro args ha
  rw [Completion.mem_embed, traces_fixed, Set.mem_iUnion] at ha
  obtain ⟨n, hn⟩ := ha
  exact hu n hn

/-- The least-closure operator `V`. -/
abbrev V : Behavior := Algebra.denote .closure

/-- `LESS APP f x x / LESS APP APP V f x x` over terms calling a completed
constant. -/
theorem osem_V_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {f x : OTerm}
    (h : osem X (app f x) ≤ osem X x) : osem X (app (app (const V) f) x) ≤ osem X x := by
  refine iSup_le fun i => ?_
  change Completion.embed (Behavior.app (closure (interp (X i) f)) (interp (X i) x)) ≤ _
  rw [closure_apply]
  have hx : Completion.embed (interp (X i) x) ≤ osem X x := embed_le_osem X x i
  have hu : ∀ n, Completion.embed (unfold (closureBody (interp (X i) f) (interp (X i) x)) n) ≤
      osem X x := by
    intro n
    induction n with
    | zero => exact Completion.embed_bot_le _
    | succ n ih =>
        change Completion.embed (Behavior.app (closureBody _ _) _) ≤ _
        rw [closureBody_apply]
        intro args ha
        change args ∈ (_ ⊔ _ : Behavior).traces at ha
        rw [traces_sup] at ha
        rcases ha with ha | ha
        · exact hx ha
        · refine ((embed_le_osem X (app f (const (unfold _ n))) i).trans
            ((osem_app_le hX le_rfl ?_).trans h)) ha
          rwa [osem_const]
  intro args ha
  rw [Completion.mem_embed, traces_fixed, Set.mem_iUnion] at ha
  obtain ⟨n, hn⟩ := ha
  exact hu n hn

end OTerm

/-! ## TOP is not compact -/

namespace TopChain

/-- `e = \x. x BOT`. -/
def e : Behavior := lam1 (v0 ⋆ cst ⊥)

theorem e_apply (x : Behavior) : app e x = app x ⊥ := by unfold e; beta

/-- `e | K e | ... | K^n e`. -/
def chain : ℕ → Behavior
  | 0 => e
  | n + 1 => chain n ⊔ konst (n + 1) e

theorem monotone_chain : Monotone chain := monotone_nat_of_le_succ fun _ => le_sup_left

theorem konst_le_chain (n : ℕ) : konst n e ≤ chain n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_right

/-- `K^k e` passes every trace of length `k`. -/
theorem mem_traces_konst (args : List Code) : args ∈ (konst args.length e).traces := by
  induction args with
  | nil =>
      rw [List.length_nil, konst_zero, nil_mem_traces_iff, e_apply, top_apply]
      exact nil_mem_traces_top
  | cons c rest ih =>
      rw [List.length_cons, ← mem_traces_app, konst_succ_apply]
      exact ih

theorem bots_bot (n : ℕ) : bots ⊥ n = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bots, bot_apply, ih]

theorem bots_top (n : ℕ) : bots TOP n = TOP := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bots, top_apply, ih]

theorem bots_sup (a b : Behavior) (n : ℕ) : bots (a ⊔ b) n = bots a n ⊔ bots b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [bots, bots, bots, sup_app, ih]

theorem bots_konst (m j : ℕ) (b : Behavior) : bots (konst m b) (m + j) = bots b j := by
  induction m with
  | zero => rw [Nat.zero_add, konst_zero]
  | succ m ih => rw [Nat.add_right_comm, bots, konst_succ_apply, ih]

theorem bots_e (j : ℕ) : bots e (j + 1) = ⊥ := by rw [bots, e_apply, bot_apply, bots_bot]

theorem bots_chain (n j : ℕ) : bots (chain n) (n + 1 + j) = ⊥ := by
  induction n generalizing j with
  | zero => rw [chain, Nat.zero_add, Nat.add_comm, bots_e]
  | succ n ih =>
      rw [chain, bots_sup, show n + 1 + 1 + j = n + 1 + (j + 1) by omega, ih, bot_sup_eq,
        show n + 1 + (j + 1) = (n + 1) + (j + 1) from rfl, bots_konst, bots_e]

theorem chain_ne_top (n : ℕ) : chain n ≠ TOP := by
  intro h
  have := bots_chain n 0
  rw [h, bots_top] at this
  exact Behavior.bot_ne_top this.symm

theorem iSup_embed_chain : ⨆ n, Completion.embed (chain n) = Completion.embed TOP := by
  refine le_antisymm (iSup_le fun n => (Completion.embed_le_iff _ _).mpr _root_.le_top) ?_
  intro args _
  exact (Completion.mem_iSup _ _).mpr
    ⟨args.length, traces_mono (konst_le_chain _) (mem_traces_konst args)⟩

end TopChain

/-- TOP is not compact in the completed observation order. -/
theorem not_compact_top :
    ∃ X : ℕ → Behavior, Monotone X ∧ (∀ n, X n ≠ TOP) ∧
      ⨆ n, Completion.embed (X n) = Completion.embed TOP :=
  ⟨TopChain.chain, TopChain.monotone_chain, TopChain.chain_ne_top, TopChain.iSup_embed_chain⟩

end Hstar.Observation
