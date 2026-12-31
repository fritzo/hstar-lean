module

public import Hstar.Oracle.StageFormula
import Hstar.Oracle.StageTheory
public import Hstar.Oracle.ProgramOrderTheory
import Hstar.Oracle.ProgramInduction
public import Hstar.Oracle.FirstOrderNative

/-! # Eliminate signed native induction rules from every derivation

The elementary program background consists of equations. The only
new logical assertion about recursion comes from the set model.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Work.Signed
local notation "BOT" => Term.bottom
local notation "Y" => Term.leastFixedPoint
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}

namespace Interprets
variable (m : Interprets o s)
include m

theorem invoke (f x : Term) : o.const (f ▹ x) = o.post f (o.const x) :=
  (m.ap ..).trans (m.post ..).symm

theorem le (x y : Term) :
    NativeLaw.TrueIn o (.le x y) ↔ Below o (o.const x) (o.const y) := by
  change o.const (x.join y) = o.const y ↔ _
  rw [m.join]
  rfl

theorem strict (f : Term) : NativeLaw.TrueIn o (Work.strict f) ↔
    Below o (o.ap (o.const f) (o.const BOT)) (o.const BOT) := by
  change NativeLaw.TrueIn o (.le (f ▹ BOT) BOT) ↔ _
  rw [m.le,m.ap]

theorem induction (h : fact Indexed.Clock.premise ∈ s) : Indexed.Induction o :=
  Indexed.Clock.induction o (m.proof (.fire h (fun _ => .k) (fun _ i => nomatch i)))

end Interprets

namespace Acceleration

def theory (b : Bool) :=
  ((FirstOrder.theory b Indexed.Clock.premise ++ wiring) ++ Native.bridges) ++ close Ordered.background

theorem sound (b : Bool) : Certified (theory b) :=
  (((Indexed.Clock.sound b).append wiring_ok).append Native.bridges_ok).append Ordered.certified

theorem base (b : Bool) : core b ⊆ theory b :=
  fun _ i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (core_in b _ i)))

theorem wires (b : Bool) : wiring ⊆ theory b :=
  fun _ i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ i))

theorem signs (b : Bool) : Native.bridges ⊆ theory b :=
  fun _ i => List.mem_append_left _ (List.mem_append_right _ i)

theorem stages (b : Bool) : fact Indexed.Clock.premise ∈ theory b :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (fact_in b _)))

theorem order (m : Interprets o (theory b)) : Ordered o :=
  Ordered.iff.mp (m.equations (fun _ i => List.mem_append_right _ i))

/-- Different foundational assertions may supply the same induction theorem. -/
structure Supports (b : Bool) (s : Bundle) : Prop where
  core : Work.core b ⊆ s
  wiring : FirstOrder.wiring ⊆ s
  bridges : Native.bridges ⊆ s
  equations : close Ordered.background ⊆ s
  induction : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Indexed.Induction o

theorem supports (b : Bool) : Supports b (theory b) :=
  ⟨base b,wires b,signs b,fun _ j => List.mem_append_right _ j,fun m => m.induction (stages b)⟩

theorem Supports.order (u : Supports b s) (m : Interprets o s) : Ordered o :=
  Ordered.iff.mp (m.equations u.equations)

theorem compile {w : Bundle} (u : Supports b s) (k : ∀ c ∈ w, ∀ σ, Native.Fragment (c σ))
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      Ordered o → Indexed.Induction o → ∀ c ∈ w, ∀ σ, NativeLaw.SoundIn o (c σ)) :
    Conservative s w :=
  NativeLaw.compile u.core u.wiring u.bridges k fun m => h m (u.order m) (u.induction m)

def recursion : Bundle :=
  [two fun f x => ⟨[.le (f ▹ x) x],.le (Y ▹ f) x⟩,
   two fun f g => ⟨[.le f g],.le (Y ▹ f) (Y ▹ g)⟩,
   one fun f => ⟨[strict f],.le (Y ▹ f) BOT⟩,
   one fun f => ⟨[.le (Y ▹ f) BOT],strict f⟩,
   two fun f g => ⟨[],.eq (Y ▹ (f ◆ g)) (f ▹ (Y ▹ (g ◆ f)))⟩,
   two fun f g => ⟨[.le (f ◆ g) (g ◆ f)],.le (Y ▹ f) (g ▹ (Y ▹ f))⟩,
   two fun f g => ⟨[strict g,.le (g ◆ f) (f ◆ g)],.le (g ▹ (Y ▹ f)) (Y ▹ f)⟩]

theorem commute (h : Ordered o) (i : Indexed.Induction o) {f g : A}
    (k : Below o (product o f g) (product o g f)) :
    Below o (o.post Y f) (o.ap g (o.post Y f)) := by
  apply h.least i
  have r := h.ap k (o.post Y f)
  rwa [h.compose,h.compose,← h.fixed] at r

theorem Supports.conservative (u : Supports b s) : Conservative s recursion := by
  apply compile u
  · intro c k σ
    simp only [recursion,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [two,one,Native.Fragment,Native.Supported,strict]
  intro A _ o m h i c k σ
  simp only [recursion,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,two,one,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,
      m.strict,m.le,m.invoke Y,m.comp]
  · rw [m.ap]; exact fun d => h.least i d
  · exact fun d => h.fixed_mono i d
  · exact (h.strict i _).mp
  · exact (h.strict i _).mpr
  · intro _
    change o.const (Y ▹ (_ ◆ _)) = o.const (_ ▹ (Y ▹ (_ ◆ _)))
    rw [m.invoke Y,m.ap,m.invoke Y,m.comp,m.comp]
    exact h.rotate i _ _
  · rw [m.ap,m.invoke Y]
    exact commute h i
  rw [m.ap,m.invoke Y]
  exact fun d => h.simulate i _ d.1 d.2

theorem conservative (b : Bool) : Conservative (theory b) recursion :=
  (supports b).conservative

end Acceleration
end Hstar.Observation.Completion.Reflection.FirstOrder
