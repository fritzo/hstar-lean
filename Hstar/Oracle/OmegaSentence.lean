module

public import Hstar.Oracle.OmegaPhrase
public import Hstar.Oracle.OmegaCheck
public import Hstar.Oracle.OmegaTower
public import Hstar.Oracle.WorkMenu

/-! # The arithmetic model principle as one closed fact

The witness is an ordinary completed program. The assertion is a finite
closed term, using the same existential operation as annihilator arithmetic.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega
open DataTerms (value)
open Program (left right)
open Phrase (num conj eq imp iff ex all)
variable {f g t : Completion → Completion} {P : Completion → Completion → Prop}

def member (u : Program f) (v : Program g) : Phrase (fun e => inside (f e) (g e)) := by
  unfold inside
  apply Phrase.ex
  apply Phrase.conj
  · exact num left
  exact eq ((left.after (u.after right)).ap left) (v.after right)

def cell (u : Program f) (v : Program g) (w : Program t) :
    Phrase (fun e => lookup (f e) (g e) (t e)) := by
  unfold lookup
  apply Phrase.ex
  refine conj (num left) (conj ?_ ?_)
  · exact eq ((left.after (u.after right)).ap left) (w.after right)
  exact eq (((right.after (u.after right)).ap (v.after right)).ap left) Program.bot

def over (u : Phrase (fun e => P (tl e) (hd e))) : Phrase (fun e => Check.over (P e)) := by
  unfold Check.over
  apply Phrase.all
  exact imp (num left) u

def realize (u : Program f) (v : Phrase (fun e => P (tl (tl e)) (hd e))) :
    Phrase (fun e => Check.has (f e) (P e)) := by
  unfold Check.has
  apply Phrase.ex
  refine conj (num left) ?_
  apply Phrase.all
  let a := (u.after right).after right
  exact imp (member a left) (iff (cell a (left.after right) left) v)

local macro "compile_rows" : tactic => `(tactic| with_reducible
  repeat' first
    | apply Phrase.conj
    | apply Phrase.iff
    | apply Phrase.imp
    | apply Phrase.all
    | apply Phrase.ex
    | apply Phrase.eq
    | apply realize
    | apply over
    | apply cell
    | apply member
    | exact Program.id
    | exact left
    | exact right
    | exact Program.bot
    | apply Program.after left
    | apply Program.after right
    | apply Program.ap
    | apply Program.paired)

def base : Phrase BaseClosed := by
  unfold BaseClosed
  let i := Program.id
  refine conj (member i (Program.const .s)) (conj (member i (Program.const .k))
    (conj (member i (Program.const .j)) ?_))
  compile_rows

def atom : Phrase Check.atom := by
  unfold Check.atom
  compile_rows

def pull : Phrase Check.pull := by
  unfold Check.pull
  compile_rows

def meet : Phrase Check.meet := by
  unfold Check.meet
  compile_rows

def imply : Phrase Check.imply := by
  unfold Check.imply
  compile_rows

def numbers : Phrase Check.numbers := by
  unfold Check.numbers
  compile_rows

def programs : Phrase Check.programs := by
  unfold Check.programs
  compile_rows

def collect : Phrase Check.collect := by
  unfold Check.collect
  compile_rows

def model : Phrase Certificate :=
  (conj base (conj atom (conj pull (conj meet (conj imply
    (conj numbers (conj programs collect))))))).change Check.test_iff

def Phrase.after {Q : Completion → Prop} (u : Phrase Q) (v : Program f) :
    Phrase (fun e => Q (f e)) :=
  ⟨Term.comp u.term v.term,by rw [Work.dot_value]; exact u.form.pull _,fun e => by
    rw [Work.dot_value,Flat.holds_dot,v.atEnv,u.atEnv]⟩

def witness : Phrase (fun e => Certificate (hd e) ∧ inside (hd e) (tl e)) :=
  conj (model.after left) (member left right)

def claim := Work.Cover.hit witness.term

open Shallow.Basis (hd_pair tl_pair)

theorem claim_iff : claim.True ↔ Reflects := by
  rw [claim,Work.Cover.read,Work.Cover.property,and_iff_right witness.form.all]
  exact forall_congr' fun x => exists_congr fun p =>
    (witness.atEnv _).trans (by rw [show hd (pair p x) = p from hd_pair ..,
      show tl (pair p x) = x from tl_pair ..])

def extension : Work.Block where
  rules := [Work.ground ⟨[],claim⟩]
  sound := Work.certified_cons (fun _ _ => claim_iff.mpr reflects) Work.nil

end Hstar.Observation.Completion.Reflection.Omega
