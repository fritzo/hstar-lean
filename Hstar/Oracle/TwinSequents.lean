module

public import Hstar.Oracle.TwinForm
import Hstar.Oracle.CompletedOrder

/-! # Classical sequents on two simultaneous inputs

Validity requires both programs to decode at every environment.
In the rejection rule the body is evaluated on repacked inputs.
This preserves well-formedness in both directions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Twin
open Shallow.Basis (concrete)
local infixr:60 " ◆ " => concrete.dot
local notation "HD" => concrete.hd
local notation "TL" => concrete.tl
local notation "PACK" => concrete.push HD TL
local notation "NEG(" p ")" => concrete.all (p ◆ TL)
local notation "FAIL" => concrete.atom (concrete.ap concrete.k concrete.bot)
  (concrete.ap concrete.k concrete.top)
variable {p q r : Completion}

def Seq (p q : Completion) := Form p ∧ Form q ∧ ∀ e, Holds p e → Holds q e

theorem Form.refl (h : Form p) : Seq p p := ⟨h,h,fun _ => id⟩

theorem seq_self : Seq p p ↔ Form p := ⟨And.left,Form.refl⟩

theorem Seq.apply (d : Seq p q) {e : Two} (h : Holds p e) : Holds q e :=
  d.2.2 e h

theorem Seq.transfer (d : Seq p q) {e : Two} {P Q : Prop}
    (i : Decodes (act p e) P) (j : Decodes (act q e) Q) : P → Q :=
  fun h => j.holds.mp (d.apply (i.holds.mpr h))

theorem Seq.atom (x y : Completion) : Seq (concrete.atom x y) (concrete.atom x y) :=
  (Form.atom x y).refl

theorem Seq.trans (i : Seq p q) (j : Seq q r) : Seq p r :=
  ⟨i.1,j.2.1,fun _ h => j.apply (i.apply h)⟩

theorem Seq.pull (i : Seq p q) (x : Completion) : Seq (p ◆ x) (q ◆ x) := by
  refine ⟨i.1.pull x,i.2.1.pull x,fun e => ?_⟩
  rw [holds_dot,holds_dot]
  exact i.apply

theorem Seq.left (i : Seq p p) (j : Seq q q) : Seq (concrete.push p q) p :=
  ⟨i.1.push j.1,i.1,fun e h => ((holds_push p q e).mp h).1⟩

theorem Seq.right (i : Seq p p) (j : Seq q q) : Seq (concrete.push p q) q :=
  ⟨i.1.push j.1,j.1,fun e h => ((holds_push p q e).mp h).2⟩

theorem Seq.pair (i : Seq p q) (j : Seq p r) : Seq p (concrete.push q r) :=
  ⟨i.1,i.2.1.push j.2.1,fun e h => (holds_push q r e).mpr ⟨i.apply h,j.apply h⟩⟩

theorem decodes_fail (e : Two) : Decodes (act FAIL e) False := by
  rw [decodes_atom_iff]
  apply propext
  refine ⟨False.elim,fun h => ?_⟩
  have d := congrFun h false
  change app (app (embed (Algebra.denote .k)) (embed (⊥ : Behavior))) (e false) =
    app (app (embed (Algebra.denote .k)) (embed (Top.top : Behavior))) (e false) at d
  rw [k_apply,k_apply] at d
  exact Behavior.bot_ne_top (embedding.injective d)

theorem not_holds_fail (e : Two) : ¬ Holds FAIL e := (decodes_fail e).holds.mp

theorem form_tl_iff : Form (p ◆ TL) ↔ Form p := by
  refine ⟨fun i e => ?_,fun h => h.pull _⟩
  obtain ⟨_,d⟩ := i (mk e e)
  rw [decodes_dot_iff,tl_pair] at d
  exact ⟨_,d⟩

theorem form_pack_iff : Form (q ◆ PACK) ↔ Form (concrete.all q) := by
  rw [form_all_iff]
  constructor
  · intro i x e
    obtain ⟨_,d⟩ := i (mk x e)
    rw [decodes_dot_iff,push_at,hd_pair,tl_pair] at d
    exact ⟨_,d⟩
  intro i e
  obtain ⟨_,d⟩ := i (act HD e) (act TL e)
  exact ⟨_,by rw [decodes_dot_iff,push_at]; exact d⟩

theorem Seq.fresh (p q : Completion) :
    Seq p (concrete.all q) ↔ Seq (concrete.push (p ◆ TL) (q ◆ PACK)) FAIL := by
  constructor
  · rintro ⟨i,j,h⟩
    refine ⟨(i.pull TL).push (form_pack_iff.mpr j),Form.atom _ _,?_⟩
    intro t a
    rw [holds_push,holds_dot,holds_dot,push_at] at a
    exact ((holds_all j _).mp (h _ a.1) _ a.2).elim
  rintro ⟨g,_,h⟩
  obtain ⟨i,j⟩ := form_push_iff.mp g
  have m := form_pack_iff.mp j
  refine ⟨form_tl_iff.mp i,m,?_⟩
  intro e a
  apply (holds_all m e).mpr
  intro x t
  apply not_holds_fail (mk x e)
  apply h
  rw [holds_push,holds_dot,holds_dot,push_at,hd_pair,tl_pair]
  exact ⟨a,t⟩

theorem Seq.reject (i : Seq q q) : Seq (concrete.all q) (concrete.all q) :=
  i.1.all.refl

theorem Seq.dne (i : Seq q q) : Seq NEG(NEG(q)) q := by
  refine ⟨i.1.neg.neg,i.1,fun e => ?_⟩
  rw [holds_neg i.1.neg,holds_neg i.1]
  exact Classical.byContradiction

theorem Seq.identity (i : Seq p p) (x : Completion) : Seq p (concrete.atom x x) :=
  ⟨i.1,Form.atom _ _,fun e _ => (holds_atom x x e).mpr rfl⟩

theorem Seq.leibniz (i : Seq p p) (x y z : Completion) :
    Seq (concrete.push (concrete.atom x y) (p ◆ concrete.push y z)) (p ◆ concrete.push x z) := by
  refine ⟨(Form.atom x y).push (i.1.pull _),i.1.pull _,fun e h => ?_⟩
  rw [holds_push,holds_atom,holds_dot,push_at] at h
  rw [holds_dot,push_at,h.1]
  exact h.2

theorem Seq.replace (i : Seq p p) :
    Seq (concrete.push (concrete.atom (HD ◆ HD) (TL ◆ HD)) (p ◆ concrete.push (TL ◆ HD) TL))
      (p ◆ concrete.push (HD ◆ HD) TL) :=
  i.leibniz _ _ _

end Hstar.Observation.Completion.Reflection.Twin
