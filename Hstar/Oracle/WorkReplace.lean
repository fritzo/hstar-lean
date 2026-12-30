module

public import Hstar.Oracle.WorkExtension

/-! # Replace a conclusion by an equal key, even under contraposition
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
def Matches (s : Bundle) (p q : Claim) : Prop :=
  p = q ∨ ∃ x y : Term, p = .yes .proof x ∧ q = .yes .proof y ∧ Proves s (.eq x y)

def Replays (s t : Bundle) : Prop :=
  ∀ c ∈ s, ∀ σ, ∃ d ∈ t, (c σ).inputs = (d σ).inputs ∧ Matches t (c σ).output (d σ).output

variable {s t : Bundle} {p q u : Claim}

theorem Matches.direct (e : Matches t p q) (d : Proves t q) : Proves t p := by
  rcases e with rfl|⟨x,y,rfl,rfl,h⟩
  · exact d
  exact .yes d (.symm h)

theorem Matches.backward (e : Matches t p q) (m : Opposite p u) (d : Proves t u) :
    ∃ v, Opposite q v ∧ Proves t v := by
  rcases e with rfl|⟨x,y,rfl,rfl,h⟩
  · exact ⟨_,m,d⟩
  cases m
  exact ⟨_,.yes,.no d h⟩

theorem Replays.apply (m : Replays s t) (d : Proves s p) : Proves t p := by
  induction d with
  | refl x => exact .refl x
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | yes _ _ h j => exact .yes h j
  | no _ _ h j => exact .no h j
  | le _ _ _ h j k => exact .le h j k
  | nle _ _ _ h j k => exact .nle h j k
  | fire i σ _ h =>
    obtain ⟨c,j,a,b⟩ := m _ i σ
    rw [a] at h
    exact b.direct (.fire j σ h)
  | contra i σ j k l _ _ n h =>
    obtain ⟨c,r,a,b⟩ := m _ i σ
    obtain ⟨v,z,u⟩ := b.backward k n
    rw [a] at l h
    exact .contra r σ j z l u h

theorem Replays.same (i : s ⊆ t) : Replays s t :=
  fun c j _ => ⟨c,i j,rfl,.inl rfl⟩

theorem Replays.append {r : Bundle} (h : Replays s t) (i : Replays r t) : Replays (s ++ r) t :=
  fun c j => (List.mem_append.mp j).elim (h c) (i c)

end Hstar.Observation.Completion.Reflection.Work
