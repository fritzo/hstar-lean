module

public import Hstar.Oracle.BoardAgreement
public import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.BoardCompile
import Hstar.Oracle.AgreementBounds
public import Hstar.Oracle.BoardRead

/-! # Replacing ranked comprehension by a rank-optimal agreement test
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)
open Formal (first second pointwise push)
open Spelling (Raw)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

local notation "D" => send (guardCell a)

inductive Bridge : U → U → Prop where
  | initial {x y} : Initial x y → Bridge x y
  | reveal {q t v : Entry a} : q.Good → Tight q t → Agree D q v → Bridge t.key v.key

abbrev Direct : U → U → Prop := WithAgreement Tight Bridge

theorem small_at (h : a.Valid) (q : Raw) (e : Completion) :
    Sat h (Raw.cell a (small a q)) e ↔
      Sat h (agreement (guardCell a) (Raw.cell a q)) e := by
  rw [small,Agreement.equivalent,agreement,agreement,bound_at,bound_at,Raw.dataAt_eq]
  simp only [guardAt_iff,guard_at]

theorem bridge_sound (h : a.Valid) {x y : U} (b : Bridge x y) :
    View (Finite.Implies h) x y := by
  cases b with
  | initial i =>
    cases i
    exact view (r := Finite.Implies h) (Finite.total h)
  | reveal g t u =>
    obtain ⟨q,rfl⟩ := Entry.read g
    obtain ⟨q,rfl⟩ := spelling q
    obtain rfl := (tight_iff h q _).mp t
    obtain rfl := (agree_iff h _ _ _).mp u
    exact view (r := Finite.Implies h) fun e => (small_at h q e).mp

theorem direct_sound (h : a.Valid) {x y : U} (d : Direct x y) :
    View (Finite.Implies h) x y := by
  refine WithAgreement.read h (Finite.rules h) (fun b => bridge_sound h b) ?_ d
  intro q p t b i
  obtain ⟨q,rfl⟩ := spelling q
  obtain rfl := (tight_iff h q _).mp b
  rw [send_pull,send_pull] at i
  apply Finite.collection h (Raw.cell a q) p
  intro e m
  apply i.read h e
  rwa [pull_at,small_at,← pull_at]

theorem direct_collect (q p : Q)
    (i : Direct ((send (agreement (guardCell a) q)).pull (repack U)).key
      ((send p).pull (B).tl).key) : Direct (send (trivialQ U)).key (send p).key := by
  obtain ⟨q,rfl⟩ := spelling q
  apply WithAgreement.collect (good _) (good p) (tight a q)
  have b := Bridge.reveal (good _) (tight a q) (agreementRule (guardCell a) _)
  exact .trans (.pull (good _) (good _) (.given b) (repack U)) i

theorem direct_compile {p q : Q} (d : Proves a p q) :
    Direct (send p).key (send q).key :=
  compileUsing (fun i => .given (.initial i)) direct_collect d

open Power (Ctx Pred)
open Spelling

theorem direct_full (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Direct (code a (env (Raw.data a) Γ).key) (code a (query a (Raw.data a) p).key) := by
  rw [Raw.key_eq,Raw.key_eq,env_eq,query_eq,Raw.data_eq]
  exact direct_compile (Finite.full a d)

end Hstar.Observation.Completion.Reflection.Board
