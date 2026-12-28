module

public import Hstar.Oracle.ChurchArithmetic
public import Hstar.Oracle.OpenBasis
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.OpenTranslate
public import Hstar.Oracle.ChurchReadback

/-! # A finite interface from arithmetic derivations to program equations -/

@[expose] public noncomputable section
namespace Hstar.Power.Native.Export
open Base Observation Completion Cut
open OpenModel (frame hd tl hd_pair tl_pair)
open PartrecCompiler (addC mulC)
open SystemF.Certificate (toChurch fromChurch)
local notation "E" => embed toChurch
local notation "D" => embed fromChurch
local notation "R" => embed (Algebra.denote Hstar.Term.inr)
local notation "S" => embed (Algebra.denote Hstar.Term.s)

abbrev Arg := Hstar.Power.Term [.num] .num

def code (x : Completion) := app hd x
def prog (x : Completion) := app tl x

def nextArg (x : Completion) :=
  pair (frame.suc (code x)) (comp E (comp R (comp D (prog x))))

def combineArg (op : Behavior) (x y : Completion) :=
  comp E (app (app S (comp (embed op) (comp D (prog x)))) (comp D (prog y)))

def sumArg (x y : Completion) := pair (frame.add (code x) (code y)) (combineArg addC x y)
def prodArg (x y : Completion) := pair (frame.mul (code x) (code y)) (combineArg mulC x y)

def packet : Arg → Completion
  | .zero => pair frame.zero (app (embed (Algebra.denote .k)) (Church.atom 0))
  | .var .here => pair frame.first (embed (Algebra.denote .identity))
  | .var (.there i) => nomatch i
  | .succ a => nextArg (packet a)
  | .add a b => sumArg (packet a) (packet b)
  | .mul a b => prodArg (packet a) (packet b)

theorem code_packet (a : Arg) : code (packet a) = frame.enc (lower a) := by
  cases a with
  | zero => rw [packet, code, hd_pair]; rfl
  | var i =>
    cases i with
    | here => rw [packet, code, hd_pair]; rfl
    | there i => nomatch i
  | succ a => rw [packet, nextArg, code, hd_pair, code_packet]; rfl
  | add a b => rw [packet, sumArg, code, hd_pair, code_packet, code_packet]; rfl
  | mul a b => rw [packet, prodArg, code, hd_pair, code_packet, code_packet]; rfl

def input (x : Completion) : Assignment [.num]
  | _, .here => x
  | _, .there i => nomatch i

theorem emit_at (a : Arg) (x : Completion) :
    app (prog (packet a)) x = denote (input x) a := by
  cases a with
  | zero => rw [packet, prog, tl_pair, k_apply]; rfl
  | var i =>
    cases i with
    | here => rw [packet, prog, tl_pair, Completion.identity_apply]; rfl
    | there i => nomatch i
  | succ a =>
    rw [packet, nextArg, prog, tl_pair, Completion.comp_apply, Completion.comp_apply, Completion.comp_apply, emit_at]
    rfl
  | add a b =>
    rw [packet, sumArg, prog, tl_pair, combineArg, Completion.comp_apply, Completion.subs_apply,
      Completion.comp_apply, Completion.comp_apply, Completion.comp_apply, emit_at, emit_at]
    rfl
  | mul a b =>
    rw [packet, prodArg, prog, tl_pair, combineArg, Completion.comp_apply, Completion.subs_apply,
      Completion.comp_apply, Completion.comp_apply, Completion.comp_apply, emit_at, emit_at]
    rfl

def query (x y : Completion) :=
  Ground.seq frame frame.empty frame.unit (frame.allNat (frame.eq (code x) (code y)))

theorem query_packet (a b : Arg) : query (packet a) (packet b) =
    Ground.eval Basis.concrete.frame (statement (.all .num (.eq a b))) := by
  change _ = Ground.eval frame _
  rw [query, code_packet, code_packet, statement, Ground.seq, Ground.seq, ← Ground.free.enc_unit,
    Ground.eval_pair, Ground.eval_lit, Ground.eval_pair, Frame.empty, Frame.empty, Ground.eval_pair,
    Ground.eval_lit, Ground.eval_pair, Ground.eval_enc, Ground.eval_enc, frame.enc_unit,
    lower, frame.enc_quant, lower, frame.enc_eq]
  rfl

/-- Five formation clauses and one elimination clause. Both relations are unary.
The exported equation can be used by ordinary congruence. -/
structure Rules (db ok : Completion → Prop) : Prop where
  var : ok (packet head)
  zero : ok (packet .zero)
  suc : ∀ x, ok x → ok (nextArg x)
  add : ∀ x y, ok x → ok y → ok (sumArg x y)
  mul : ∀ x y, ok x → ok y → ok (prodArg x y)
  out : ∀ x y, ok x → ok y → Basis.concrete.accepts db (query x y) →
    Church.guard (prog x) = Church.guard (prog y)

def certified (x : Completion) := ∃ a, x = packet a

theorem checked : Rules Basis.valid certified := by
  refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨.succ a,by rw [packet]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.add a b,by rw [packet]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.mul a b,by rw [packet]⟩
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
  rw [query_packet] at h
  have e := basis_sound _ h
  rw [Church.guard_eq]
  intro n
  rw [emit_at, emit_at]
  have hi := e n
  have henv : Agrees (input (Church.atom n)) (push (Γ := []) (s := .num)
      (fun i => nomatch i) n) := by
    intro t i
    cases i with
    | here => rfl
    | there i => nomatch i
  exact (faithful (.eq a b) henv).mpr hi

variable {db ok : Completion → Prop}

theorem Rules.form (h : Rules db ok) (a : Arg) : ok (packet a) := by
  cases a with
  | var i =>
    cases i with
    | here => exact h.var
    | there i => nomatch i
  | zero => exact h.zero
  | succ a => rw [packet]; exact h.suc _ (h.form a)
  | add a b => rw [packet]; exact h.add _ _ (h.form a) (h.form b)
  | mul a b => rw [packet]; exact h.mul _ _ (h.form a) (h.form b)

theorem Rules.reflect (h : Rules db ok) (hb : Basis.concrete.Closed db)
    {a b : Arg} (d : Deriv .full (.eq a b)) :
    Church.guard (prog (packet a)) = Church.guard (prog (packet b)) := by
  have he := h.out _ _ (h.form a) (h.form b)
  rw [query_packet] at he
  exact he (basis_translation hb (.generalize d))

theorem add_zero :
    Church.guard (prog (packet (.add head .zero))) = Church.guard (embed (Algebra.denote .identity)) := by
  have h := checked.reflect Basis.checked (Hilbert.addZ (head (Γ := []) (s := .num)))
  change _ = Church.guard (prog (packet (.var .here))) at h
  have e : prog (packet (.var .here)) = embed (Algebra.denote .identity) := by
    rw [packet, prog, tl_pair]
  exact h.trans (congrArg Church.guard e)

end Hstar.Power.Native.Export
