module

public import Hstar.Oracle.ExceptionSearch
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Nat.Pairing
meta import Mathlib.Tactic.Basic
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike
meta import Mathlib.Tactic.ToDual

/-! # A language for countable search over finite Boolean combinations of program comparisons -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app

namespace Cover
variable {X : Set Completion} {D E : Completion → Prop}

theorem Search.and (h : Search X D) (k : Search X E) : Search X (fun f => D f ∧ E f) := by
  obtain ⟨p,a,b⟩ := h
  obtain ⟨q,c,d⟩ := k
  refine ⟨fun n f => p n.unpair.1 f ∧ q n.unpair.2 f,?_,fun f => ?_⟩
  · intro n x j y l u v
    exact ⟨a _ x j y l u.1 v.1,c _ x j y l u.2 v.2⟩
  simp only [b,d]
  constructor
  · rintro ⟨⟨i,t⟩,⟨m,z⟩⟩
    exact ⟨Nat.pair i m,by simpa only [Nat.unpair_pair] using And.intro t z⟩
  rintro ⟨_,t,z⟩
  exact ⟨⟨_,t⟩,⟨_,z⟩⟩

theorem Search.any {v : ℕ → Completion → Prop} (h : ∀ i, Search X (v i)) :
    Search X (fun f => ∃ i, v i f) := by
  unfold Search at h
  choose p e using h
  refine ⟨fun n => p n.unpair.1 n.unpair.2,fun _ => (e _).1 _,fun f => ?_⟩
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨m,z⟩ := (e i).2 f |>.mp j
    exact ⟨Nat.pair i m,by simpa only [Nat.unpair_pair] using z⟩
  rintro ⟨n,t⟩
  exact ⟨n.unpair.1,((e _).2 f).mpr ⟨_,t⟩⟩

theorem Search.or (h : Search X D) (k : Search X E) : Search X (fun f => D f ∨ E f) := by
  let v := fun n : ℕ => if n = 0 then D else E
  have e : (fun f => D f ∨ E f) = (fun f => ∃ n, v n f) := by
    ext f
    constructor
    · exact fun j => j.elim (fun z => ⟨0,z⟩) (fun z => ⟨1,z⟩)
    rintro ⟨n,t⟩
    unfold v at t
    split at t
    · exact .inl t
    exact .inr t
  rw [e]
  exact Search.any fun i => by unfold v; split <;> assumption

inductive Query where
  | le (a b : Completion)
  | neg (d : Query)
  | and (d e : Query)

def Query.holds : Query → Completion → Prop
  | le a b, f => a •ₐ f ≤ b •ₐ f
  | neg d, f => ¬ d.holds f
  | and d e, f => d.holds f ∧ e.holds f

theorem signs (X : Set Completion) (d : Query) :
    Search X d.holds ∧ Search X (fun f => ¬ d.holds f) := by
  induction d with
  | le a b => exact ⟨(positive X a b).search,negative X a b⟩
  | neg d h =>
    exact ⟨h.2,by simpa only [Query.holds,not_not] using h.1⟩
  | and d e h k =>
    refine ⟨h.1.and k.1,?_⟩
    simpa only [Query.holds,not_and_or] using h.2.or k.2

end Cover

end Hstar.Observation.Completion.Relabel
