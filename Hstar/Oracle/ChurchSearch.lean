module

public import Hstar.Oracle.ChurchExport
import Hstar.Oracle.OpenTranslate
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Exact unbounded search by Scott closure -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Orbit

local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)

def shift (s : Completion) := app (app C B) s
def search (s f : Completion) := app (app V (shift s)) f

theorem shift_at (s f x : Completion) : app (app (shift s) f) x = app f (app s x) := by
  rw [shift, tran_apply]
  exact comp_apply _ _ _

def stage (s f : Completion) : ℕ → Completion
  | 0 => f
  | n + 1 => app (shift s) (stage s f n)

theorem search_eq (s f : Completion) : search s f = ⨆ n, stage s f n := by
  apply le_antisymm
  · apply closure_le (le_iSup (stage s f) 0)
    apply le_of_app_le
    intro x
    rw [shift_at, iSup_app_left, iSup_app_left]
    apply iSup_le
    intro n
    refine le_iSup_of_le (n + 1) ?_
    rw [stage, shift_at]
  apply iSup_le
  intro n
  induction n with
  | zero => exact le_closure _ _
  | succ n ih => exact (app_mono (le_refl (shift s)) ih).trans (map_closure_le _ _)

theorem search_at (s f : Completion) (x : ℕ → Completion)
    (h : ∀ n, app s (x n) = x (n + 1)) :
    app (search s f) (x 0) = ⨆ n, app f (x n) := by
  have e (n m : ℕ) : app (stage s f n) (x m) = app f (x (m + n)) := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih => rw [stage, shift_at, h, ih, Nat.succ_add, Nat.add_succ]
  rw [search_eq, iSup_app_left]
  simp only [e, Nat.zero_add]

end Hstar.Observation.Completion.Orbit

namespace Hstar.Power.Native.Export
open Observation Completion Cut Base
open OpenModel (frame)
open Church (atom guard)
open SystemF.Certificate (fromChurch toChurch)
local notation "I" => embed (Algebra.denote Hstar.Term.identity)
local notation "K" => embed (Algebra.denote Hstar.Term.k)
local notation "C" => embed (Algebra.denote Hstar.Term.c)
local notation "D" => embed fromChurch
local notation "E" => embed toChurch
local notation "R" => embed (Algebra.denote Hstar.Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

def step := comp E (comp R D)

theorem step_at (n : ℕ) : app step (atom n) = atom (n + 1) := by
  rw [step, Completion.comp_apply, Completion.comp_apply, decode_atom, app_embed]
  change app E (embed (PartrecCompiler.num (n + 1))) = _
  rw [app_embed, SystemF.Certificate.toChurch_num]
  rfl

/-- For each input, search the second program's range for the first program's output. -/
def tests (f g : Completion) :=
  comp (Orbit.shift (comp D g)) (comp (embed PartrecCompiler.eqC) (comp D f))

def rangeCheck (f g : Completion) :=
  comp (app (app C I) (atom 0)) (comp (app (embed (Algebra.denote .closure)) (Orbit.shift step))
    (tests f g))

theorem range_at (f g x : Completion) :
    app (rangeCheck f g) x =
      ⨆ m, app (app (embed PartrecCompiler.eqC) (app D (app f x))) (app D (app g (atom m))) := by
  rw [rangeCheck, Completion.comp_apply, tran_apply, Completion.identity_apply, Completion.comp_apply]
  rw [← Orbit.search, Orbit.search_at _ _ atom step_at]
  simp only [tests, Completion.comp_apply, Orbit.shift_at]

def initial (n : ℕ) : Env [.num]
  | _, .here => n
  | _, .there i => nomatch i

def value (a : Arg) (n : ℕ) : ℕ := Hstar.Power.eval (initial n) a

theorem run_at (a : Arg) (n : ℕ) : app (prog (packet a)) (atom n) = atom (value a n) := by
  rw [emit_at]
  have h : Agrees (input (atom n)) (initial n) := by
    intro t i
    cases i with
    | here => rfl
    | there i => nomatch i
  exact faithful a h

theorem range_iff (a b : Arg) :
    guard (rangeCheck (prog (packet a)) (prog (packet b))) = guard (app K I) ↔
      ∀ n, ∃ m, value a n = value b m := by
  rw [Church.guard_eq]
  apply forall_congr'
  intro n
  change app _ (atom n) = app _ (atom n) ↔ _
  rw [range_at, k_apply]
  simp only [run_at, decode_atom, app_embed, PartrecCompiler.eq_num]
  constructor
  · intro h
    by_contra! he
    have hb : I ≤ BOT := by
      rw [← h]
      apply iSup_le
      intro m
      rw [ite_eq_right (he m)]
    exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm hb (embed_bot_le _)))
  rintro ⟨m,hm⟩
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le m ?_)
  · split
    · exact le_rfl
    exact embed_bot_le _
  rw [ite_eq_left hm]

def inner : Ren [.num] [.num, .num]
  | _, .here => .here
  | _, .there i => nomatch i

def covers (a b : Arg) : Pred [] :=
  .all .num (someOf .num (.eq (wk .num a) (ren inner b)))

theorem lower_inner (b : Arg) : lower (ren inner b) = lower b := by
  cases b with
  | var i => cases i with
    | here => rfl
    | there i => nomatch i
  | zero => rfl
  | succ a => rw [ren, lower, lower_inner, lower]
  | add a b => rw [ren, lower, lower_inner, lower_inner, lower]
  | mul a b => rw [ren, lower, lower_inner, lower_inner, lower]

def ask (x y : Completion) :=
  Ground.seq frame frame.empty frame.unit (frame.allNat (frame.imp
    (frame.allNat (frame.imp (frame.eq (frame.shift (code x)) (code y)) frame.bot)) frame.bot))

theorem ask_packet (a b : Arg) : ask (packet a) (packet b) =
    Ground.eval Basis.concrete.frame (statement (covers a b)) := by
  change _ = Ground.eval frame _
  rw [ask, code_packet, code_packet, statement, Ground.seq, Ground.seq, ← Ground.free.enc_unit,
    Ground.eval_pair, Ground.eval_lit, Ground.eval_pair, Frame.empty, Frame.empty, Ground.eval_pair,
    Ground.eval_lit, Ground.eval_pair, Ground.eval_enc, Ground.eval_enc, frame.enc_unit]
  simp only [covers, someOf, neg, lower, lower_wk, lower_inner, Frame.enc_quant,
    Frame.enc_imp, Frame.enc_eq, Frame.enc_shift]
  rfl

theorem covers_iff (a b : Arg) : Holds (Γ := []) (fun i => nomatch i) (covers a b) ↔
    ∀ n, ∃ m, value a n = value b m := by
  simp only [Holds, covers, someOf, neg, Hstar.Power.eval, eval_wk, eval_ren]
  apply forall_congr'
  intro n
  have he : @push [] .num (fun i => nomatch i) n = @initial n := by
    funext t i
    cases i with
    | here => rfl
    | there i => nomatch i
  have h (m : ℕ) :
      (fun {s} (i : Var [.num] s) => push (s := .num) (initial n) m (inner i)) =
        @initial m := by
    funext t i
    cases i with
    | here => rfl
    | there i => nomatch i
  simp only [he, h, value]
  exact ⟨fun hn => by_contra fun e => hn fun m hm => e ⟨m,hm⟩,
    fun ⟨m,hm⟩ hn => hn m hm⟩

def SearchRule (db ok : Completion → Prop) : Prop :=
  ∀ x y, ok x → ok y → Basis.concrete.accepts db (ask x y) →
    guard (rangeCheck (prog x) (prog y)) = guard (app K I)

theorem search_checked : SearchRule Basis.valid certified := by
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
  rw [ask_packet] at h
  exact (range_iff a b).mpr ((covers_iff a b).mp (basis_sound _ h))

theorem search_reflect {db ok : Completion → Prop} (h : Rules db ok)
    (hb : Basis.concrete.Closed db) (hs : SearchRule db ok)
    {a b : Arg} (d : Deriv .full (covers a b)) :
    guard (rangeCheck (prog (packet a)) (prog (packet b))) = guard (app K I) := by
  apply hs _ _ (h.form a) (h.form b)
  rw [ask_packet]
  exact basis_translation hb d

/-- Find the input by searching from zero, without a supplied search bound. -/
def coverIdentity : Deriv .full (covers head head) :=
  let p : Pred [.num, .num] := .eq (.var (.there .here)) (.var .here)
  let q : Pred [.num] := .eq head head
  let r : Pred [.num] := .all .num (neg p)
  .generalize (.mp (.mp (.dist r q .bot) (.instN (neg p) head))
    (.mp (.k q r) (.eqRefl head)))

private theorem prog_head : prog (packet head) = I := by
  change prog (packet (.var .here)) = I
  rw [packet, prog, OpenModel.tl_pair]

theorem search_identity :
    guard (rangeCheck I I) = guard (app K I) := by
  have h := search_reflect checked Basis.checked search_checked coverIdentity
  rwa [prog_head] at h

theorem search_missing : guard (rangeCheck I (app K (atom 0))) ≠ guard (app K I) := by
  have z : prog (packet .zero) = app K (atom 0) := by rw [packet, prog, OpenModel.tl_pair]
  intro ht
  have h := (range_iff head .zero).mp (by rwa [prog_head, z])
  obtain ⟨m,hm⟩ := h 1
  exact Nat.one_ne_zero hm

end Hstar.Power.Native.Export
