module

public import Hstar.Oracle.OpenKernel
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.HornArithmetic
import Hstar.Oracle.HornFamilies

/-! # Faithful open expression codes in the completion -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut.OpenModel
open ClosedLambda
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "P" => embed (Algebra.denote Term.pair)

def hd := app (app C I) K
def tl := app (app C I) (app K I)
def push (a b : Completion) := app (app S (comp P a)) b
def tag (i : ℕ) (x : Completion) := pair (numeral i) x

def node (a b : Completion) := comp (app P (numeral 2)) (push a b)

def abstractBody : Behavior := lam3 (v2 ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ v1))

def wrap (p : Completion) := comp (app P (numeral 3)) (app (embed abstractBody) p)

theorem hd_pair (a b : Completion) : app hd (pair a b) = a := by
  rw [hd, tran_apply, identity_apply, Horn.pair_at, k_apply]

theorem tl_pair (a b : Completion) : app tl (pair a b) = b := by
  rw [tl, tran_apply, identity_apply, Horn.pair_at, k_apply, identity_apply]

theorem push_at (a b x : Completion) : app (push a b) x = pair (app a x) (app b x) := by
  rw [push, subs_apply, comp_apply]
  rfl

theorem node_at (a b x : Completion) :
    app (node a b) x = tag 2 (pair (app a x) (app b x)) := by
  rw [node, comp_apply, push_at]
  rfl

theorem body_at (a x y : Completion) :
    app (app (app (embed abstractBody) a) x) y = app a (pair y x) := by
  unfold pair
  approximate_completion
  unfold abstractBody
  beta

theorem wrap_at (a x : Completion) :
    app (wrap a) x = tag 3 (app (app (embed abstractBody) a) x) := by
  rw [wrap, comp_apply]
  rfl

def frame : Frame Completion where
  pair := pair
  hd := app hd
  tl := app tl
  dot := comp
  ident := I
  first := hd
  rest := tl
  push := push
  lit a := app K (tag 1 (numeral a.tag))
  node := node
  wrap := wrap
  hd_pair := hd_pair
  tl_pair := tl_pair
  assoc a b c := by apply ext_app; intro t; simp only [comp_apply]
  right a := by apply ext_app; intro t; rw [comp_apply, identity_apply]
  first_push a b := by apply ext_app; intro t; rw [comp_apply, push_at, hd_pair]
  rest_push a b := by apply ext_app; intro t; rw [comp_apply, push_at, tl_pair]
  lit_dot a b := by apply ext_app; intro t; rw [comp_apply, k_apply, k_apply]
  node_dot a b c := by apply ext_app; intro t; simp only [comp_apply, node_at]
  wrap_dot a b := by
    apply ext_app
    intro x
    rw [comp_apply, wrap_at, wrap_at]
    apply congrArg (tag 3)
    apply ext_app
    intro y
    rw [body_at, body_at, comp_apply, push_at, hd_pair, comp_apply, tl_pair]

theorem pair_eq {a b c d : Completion} : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have i := congrArg (app hd) h
    have j := congrArg (app tl) h
    rw [hd_pair, hd_pair] at i
    rw [tl_pair, tl_pair] at j
    exact ⟨i,j⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem tag_eq {i j : ℕ} {a b : Completion} : tag i a = tag j b ↔ i = j ∧ a = b := by
  rw [tag, tag, pair_eq]
  exact and_congr ⟨num_inj, fun e => congrArg numeral e⟩ Iff.rfl

theorem proj_cons (n : ℕ) (x y : Completion) :
    app (frame.proj (n + 1)) (pair x y) = app (frame.proj n) y := by
  change app (comp (frame.proj n) tl) (pair x y) = _
  rw [comp_apply, tl_pair]

/-- The infinite stream is used only to separate unequal codes. -/
def streamStep : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆
    (cst (Algebra.denote .pair) ⋆ cst (PartrecCompiler.num 0) ⋆ v0) ⋆
    (v1 ⋆ (cst (Algebra.denote .inr) ⋆ v0)))

def stream (n : ℕ) := embed (Behavior.app (Behavior.fixed streamStep) (PartrecCompiler.num n))

theorem stream_eq (n : ℕ) : stream n = pair (tag 0 (numeral n)) (stream (n + 1)) := by
  unfold stream tag pair numeral
  simp only [app_embed]
  apply congrArg embed
  conv_lhs => rw [Behavior.fixed_unfold]
  unfold streamStep
  beta

def Fresh (k : ℕ) (ρ : Completion) :=
  (∀ i, ∃ n, k ≤ n ∧ app (frame.proj i) ρ = tag 0 (numeral n)) ∧
  Function.Injective (fun i => app (frame.proj i) ρ)

theorem stream_proj (i n : ℕ) :
    app (frame.proj i) (stream n) = tag 0 (numeral (n + i)) := by
  induction i generalizing n with
  | zero => rw [stream_eq]; exact hd_pair _ _
  | succ i ih => rw [stream_eq, proj_cons, ih, Nat.add_right_comm n 1 i]; rfl

theorem fresh_stream (k : ℕ) : Fresh k (stream k) := by
  refine ⟨fun i => ⟨k+i,Nat.le_add_right _ _,stream_proj _ _⟩, ?_⟩
  intro i j h
  simp only [stream_proj, tag_eq] at h
  exact Nat.add_left_cancel (num_inj h.2)

theorem Fresh.extend {k : ℕ} {ρ : Completion} (h : Fresh (k + 1) ρ) :
    Fresh k (pair (tag 0 (numeral k)) ρ) := by
  have head : app (frame.proj 0) (pair (tag 0 (numeral k)) ρ) = tag 0 (numeral k) :=
    hd_pair _ _
  have diff (i : ℕ) : app (frame.proj i) ρ ≠ tag 0 (numeral k) := by
    obtain ⟨n,hn,e⟩ := h.1 i
    rw [e]
    exact fun he => (Nat.ne_of_gt hn) (num_inj (tag_eq.mp he).2)
  constructor
  · rintro (_ | i)
    · exact ⟨_,le_rfl,head⟩
    obtain ⟨n,hn,e⟩ := h.1 i
    exact ⟨n,Nat.le_of_succ_le hn,(proj_cons _ _ _).trans e⟩
  rintro (_ | i) (_ | j) e <;> dsimp only at e
  · rfl
  · rw [head, proj_cons] at e
    exact False.elim (diff _ e.symm)
  · rw [head, proj_cons] at e
    exact False.elim (diff _ e)
  rw [proj_cons, proj_cons] at e
  exact congrArg Nat.succ (h.2 e)

theorem lit_at (a : Atom) (ρ : Completion) :
    app (frame.lit a) ρ = tag 1 (numeral a.tag) := k_apply _ _

theorem Fresh.var {k : ℕ} {ρ : Completion} (fresh : Fresh k ρ) (i : ℕ) : ∃ z, app (frame.proj i) ρ = tag 0 z := by
    obtain ⟨n,_,e⟩ := fresh.1 i
    exact ⟨_,e⟩

theorem node_eval {ρ : Completion} (a b : Completion) :
      app (frame.node a b) ρ = tag 2 (pair (app a ρ) (app b ρ)) := node_at _ _ _

theorem wrap_eval {ρ : Completion} (a : Completion) :
      app (frame.wrap a) ρ = tag 3 (app (app (embed abstractBody) a) ρ) := wrap_at _ _

theorem separated (p q : Raw) {k : ℕ} {ρ : Completion} (fresh : Fresh k ρ)
    (hk : sizeOf p < k) (h : app (frame.enc p) ρ = app (frame.enc q) ρ) : p = q := by
  induction p generalizing q k ρ with
  | var i =>
    cases q with
    | var j => exact congrArg Raw.var (fresh.2 h)
    | _ =>
      obtain ⟨_,hi⟩ := fresh.var i
      simp [Frame.enc, hi, lit_at, node_eval, wrap_eval, tag_eq] at h
  | lit a =>
    cases q with
    | var i =>
      obtain ⟨_,hi⟩ := fresh.var i
      simp [Frame.enc, hi, lit_at, tag_eq] at h
    | lit b =>
      rw [Frame.enc, Frame.enc, lit_at, lit_at] at h
      exact congrArg Raw.lit (Atom.tag_inj.mp (num_inj (tag_eq.mp h).2))
    | _ => simp [Frame.enc, lit_at, node_eval, wrap_eval, tag_eq] at h
  | ap a b i j =>
    cases q with
    | var n =>
      obtain ⟨_,hi⟩ := fresh.var n
      simp [Frame.enc, hi, node_eval, tag_eq] at h
    | ap c d =>
      rw [Frame.enc, Frame.enc, node_eval, node_eval] at h
      obtain ⟨ha,hb⟩ := pair_eq.mp (tag_eq.mp h).2
      simp only [Raw.ap.sizeOf_spec] at hk
      exact congrArg₂ Raw.ap (i c fresh (by omega) ha) (j d fresh (by omega) hb)
    | _ => simp [Frame.enc, lit_at, node_eval, wrap_eval, tag_eq] at h
  | bind a i =>
    cases q with
    | var n =>
      obtain ⟨_,hi⟩ := fresh.var n
      simp [Frame.enc, hi, wrap_eval, tag_eq] at h
    | bind b =>
      rw [Frame.enc, Frame.enc, wrap_eval, wrap_eval] at h
      cases k with
      | zero => omega
      | succ k =>
        have hh := congrArg (fun f => app f (tag 0 (numeral k))) (tag_eq.mp h).2
        rw [body_at, body_at] at hh
        simp only [Raw.bind.sizeOf_spec] at hk
        exact congrArg Raw.bind (i b fresh.extend (by omega) hh)
    | _ => simp [Frame.enc, lit_at, node_eval, wrap_eval, tag_eq] at h

theorem enc_injective : Function.Injective frame.enc := by
  intro p q h
  exact separated p q (fresh_stream (sizeOf p + 1)) (by omega)
    (congrArg (fun f => app f _) h)

end Hstar.Observation.Completion.Cut.OpenModel
