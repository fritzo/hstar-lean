module

public import Hstar.Oracle.FirstOrderRequest
public import Hstar.Oracle.InternalPolar
import Hstar.Oracle.ProgramBeta

/-! # Closed unary Horn deductions of order names and greatest vanishing tests -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Collection
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP
variable {f g p x y z : A}

def le (x y : Exp n) : Form n := .eq (Ordered.join x y) y

def names : Form 0 := .all (.ex (.all
  (.meet (.iff (.eq (.ap (.var 1) (.var 0)) (.lit BOT)) (le (.var 0) (.var 2)))
         (.iff (.eq (.ap (.var 1) (.var 0)) (.lit TOP)) (.neg (le (.var 0) (.var 2)))))))

theorem names_iff : names.true o ↔ ∀ x, ∃ p, Name o x p := by
  simp only [names,Form.true,Form.holds,Form.holds_ex,Form.holds_iff,le]
  rfl

def ceiling (q : Form (n + 1)) : Form n :=
  .ex (.all (.iff (le (.var 0) (.var 1)) (.all (.imp (q.rename insertTwo) row))))

theorem ceiling_iff (q : Form (n + 1)) (v : Fin n → A) :
    (ceiling q).holds o v ↔ ∃ g, Greatest o (evalSet o q v) g := by
  simp only [ceiling,Form.holds_ex,Form.holds_iff,Form.holds_imp,row,Form.holds,
    Form.holds_rename,le]
  have e (p f x : A) : Fin.cases x (Fin.cases f (Fin.cases p v)) ∘ insertTwo =
      Fin.cases x v := by funext i; cases i using Fin.cases <;> rfl
  simp only [e]; rfl

structure Base (b : Bool) (s : Bundle) : Prop where
  base : core b ⊆ s
  wires : wiring ⊆ s
  order : close Ordered.background ⊆ s
  extra : Observed.extra ⊆ s
  two : fact Detector.dichotomy ∈ s

def theory (b : Bool) :=
  core b ++ (wiring ++ (close Ordered.background ++ (Observed.extra ++ [fact Detector.dichotomy])))

theorem sound (b : Bool) : Certified (theory b) := by
  apply (core_certified _).append
  apply wiring_ok.append
  apply Ordered.certified.append
  apply Observed.sound.append
  intro r j
  exact Detector.signed_ok false r (List.mem_append_right _ j)

theorem instance_base (b : Bool) : Base b (theory b) := by
  constructor
  · exact fun _ k => List.mem_append_left _ k
  · exact fun _ k => List.mem_append_right _ (List.mem_append_left _ k)
  · exact fun _ k => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ k))
  · exact fun _ k => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ k)))
  simp only [theory,List.mem_append,List.mem_singleton,or_true]

namespace Base
variable (d : Base b s)
include d

theorem extend {t : Bundle} (e : s ⊆ t) : Base b t :=
  ⟨List.Subset.trans d.base e,List.Subset.trans d.wires e,List.Subset.trans d.order e,
    List.Subset.trans d.extra e,e d.two⟩

theorem interpret (m : Interprets o s) : Interp o b s :=
  ⟨d.base,m,Observed.recover m (Ordered.iff.mp (m.equations d.order)) d.extra,
    Detector.iff.mp (m.proof (.fire d.two (fun _ => .k) (fun _ h => nomatch h)))⟩

theorem order_names : Proves s (claim names) := by
  apply by_models d.base d.wires
  intro A _ o m
  exact names_iff.mpr (d.interpret m).principal

theorem strongest (q : Form (n + 1)) : Proves s (claim (ceiling q).closeAll) := by
  apply by_models d.base d.wires
  intro A _ o m
  exact (Form.close_iff _).mpr fun v => (ceiling_iff ..).mpr ((d.interpret m).strongest q v)

end Base

theorem program_names (b : Bool) : Proves (theory b) (claim names) :=
  (instance_base b).order_names

theorem collect (b : Bool) (q : Form (n + 1)) :
    Proves (theory b) (claim (ceiling q).closeAll) := (instance_base b).strongest q

end Collection
end Hstar.Observation.Completion.Reflection.FirstOrder
