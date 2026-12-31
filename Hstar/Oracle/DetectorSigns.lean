module

import Hstar.Oracle.ObserverOrder
public import Hstar.Oracle.WorkSupportRules
public import Hstar.Oracle.ObserverCompiler
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.DetectorElimination
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.ComplementMask

/-! # Signed consequences of the two-valued observation law -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "Y" => Term.leastFixedPoint
local notation "V" => Term.closure
local notation "D" => Term.div
local notation "I" => Term.identity
local notation "J" => Indexed.combine
variable {A : Type} {o : Ops A} {s : Bundle}

open Work.Signed
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "M" => Fusion.maskTerm
local notation "T" => Support.detector
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixr:55 " ⊔ₐ " => Indexed.combine o
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "d" => o.const D
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y

namespace Detector

theorem union {w u : Bundle} (a : Conservative s w) (k : Conservative s u) :
    Conservative s (w ++ u) :=
  a.compose fun _ j => k _ (fun _ n => j (List.mem_append_left _ n))

def shortcuts := Acceleration.recursion ++ Support.localLaws ++ Support.compare ++
  Support.recursion ++ Support.iteration

theorem Supports.shortcuts_ok {b : Bool} (u : Supports b s) : Conservative s shortcuts :=
  union (union (union (union u.toSupports.conservative (localLaws u)) (compare u))
    (recursion u)) (iteration u)

theorem conservative (b : Bool) : Conservative (theory b) shortcuts :=
  (supports b).shortcuts_ok

def dichotomy : Form 0 := .all
  (.iff (.eq (.post D (.var 0)) (.lit TOP)) (.neg (.eq (.var 0) (.lit BOT))))

def TwoValued (o : Ops A) := ∀ x, o.post D x = o.const TOP ↔ x ≠ o.const BOT

theorem iff : dichotomy.true o ↔ TwoValued o := by
  simp only [dichotomy,Form.true,Form.holds,Form.holds_iff]
  rfl

def signed (b : Bool) := theory b ++ [fact dichotomy]

theorem signed_ok (b : Bool) : Certified (signed b) := by
  apply (sound b).append
  refine certified_cons (fun _ _ => claim_iff.mpr (iff.mpr ?_)) Work.nil
  intro x
  change app (embed Behavior.div) x = DataTerms.value TOP ↔ x ≠ DataTerms.value BOT
  rw [Merge.value_top,DataTerms.value_bot]
  exact Complement.div_top _

theorem first (m : Interprets o s) (h : Observed o) (w : TwoValued o) (f : A) :
    o.post M f = o.const TOP ↔ ¬ Below o (o.ap f (o.const BOT)) (o.const BOT) := by
  have a (x : A) : o.post M f •ₐ x = (d ∘ₐ f) ⊔ₐ x := by
    rw [m.mask]
    rfl
  constructor
  · intro k j
    have z := a (o.const BOT)
    rw [k,h.top_app,h.join_bot] at z
    have e := congrArg (o.ap · (o.const BOT)) z.symm
    change (d ∘ₐ f) •ₐ o.const BOT = o.const TOP •ₐ o.const BOT at e
    rw [h.compose,m.point,h.top_app] at e
    exact (w _).mp e (h.bottom_eq j)
  intro k
  have n : f •ₐ o.const BOT ≠ o.const BOT := fun e => k (by rw [e]; exact h.idem _)
  have t : d ∘ₐ f = o.const TOP := by
    apply h.ext
    intro x
    rw [h.compose,m.point,h.top_app]
    apply (w _).mpr
    intro j
    have p := h.argument f (h.bottom x)
    rw [j] at p
    exact n (h.bottom_eq p)
  apply h.ext
  intro x
  rw [a,t,h.top_app,h.comm]
  exact h.greatest m _

theorem second (m : Interprets o s) (h : Observed o) (w : TwoValued o) (f : A) :
    o.post M (o.post M f) = o.const TOP ↔ ¬ Below o f (o.const BOT) := by
  rw [h.square m]
  constructor
  · intro k j
    have a := congrArg (fun x => o.ap x (o.const BOT)) k
    rw [h.distribute,h.constant,h.top_app,h.bottom_eq j,h.zero,h.join_bot] at a
    have u := congrArg (fun x => o.ap x (o.const BOT)) a
    change (d ⊔ₐ o.const BOT) •ₐ o.const BOT = _ at u
    rw [h.join_bot,m.point,h.zero,h.top_app] at u
    exact (w _).mp (h.zero.trans u) rfl
  intro k
  rw [(w f).mpr (fun j => k (by rw [j]; exact h.idem _))]
  exact h.greatest m _

theorem signs {b : Bool} (r : Supports b s) (j : fact dichotomy ∈ s) :
    Conservative s Support.signs := by
  apply NativeLaw.compile r.core r.wiring r.bridges
  · intro c k σ
    simp only [Support.signs,Work.unary,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at k
    rcases k with (rfl|rfl)|(rfl|rfl) <;> simp [one,Native.Fragment,Native.Supported]
  intro A _ u m c k σ
  have h := r.observed m
  have w := iff.mp (m.proof (.fire j (fun _ => .k) (fun _ l => nomatch l)))
  have p (x : Term) : NativeLaw.TrueIn u (.no .strict x) ↔
      ¬ Below u (u.ap (u.const x) (u.const BOT)) (u.const BOT) := not_congr (m.strict x)
  simp only [Support.signs,Work.unary,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at k
  rcases k with (rfl|rfl)|(rfl|rfl) <;>
    simp only [NativeLaw.SoundIn,one,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq,eq,m.nle,p,m.invoke M]
  · exact (first m h w _).mp
  · exact (first m h w _).mpr
  · exact (second m h w _).mp
  exact (second m h w _).mpr

theorem Supports.all_ok {b : Bool} (u : Supports b s) (j : fact dichotomy ∈ s) :
    Conservative s (shortcuts ++ Support.signs) := union u.shortcuts_ok (signs u j)

theorem all_conservative (b : Bool) : Conservative (signed b) (shortcuts ++ Support.signs) := by
  have r : theory b ⊆ signed b := fun _ j => List.mem_append_left _ j
  have k := supports b
  have u : Supports b (signed b) :=
    ⟨⟨List.Subset.trans k.core r,List.Subset.trans k.wiring r,List.Subset.trans k.bridges r,
      List.Subset.trans k.equations r,fun m => k.induction (m.shrink r)⟩,
      List.Subset.trans k.extra r⟩
  exact u.all_ok (List.mem_append_right _ (.head _))

end Detector
end Hstar.Observation.Completion.Reflection.FirstOrder
