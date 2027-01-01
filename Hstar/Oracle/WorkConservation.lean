module

public import Hstar.Oracle.WorkAdmit

/-! # Eliminating learned rules in the presence of signed deductions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed
variable {s t w : Bundle} {r : Rule} {l : List Claim} {a : Claim}

/-- All the orientations that the signed calculus can use. When a literal occurs
twice, a reverse step discharges every occurrence of that same literal. -/
inductive Direction (r : Rule) : List Claim → Claim → Prop where
  | forward : Direction r r.inputs r.output
  | reverse {p q u} : Opposite p q → Opposite r.output u → p ∈ r.inputs →
      Direction r (u :: r.inputs.filter (· != p)) q

/-- Closure under the indicated rules, independently of the other rules in force. -/
def Handles (P : Claim → Prop) (w : Bundle) :=
  ∀ c ∈ w, ∀ σ, ∀ {l a}, Direction (c σ) l a → (∀ x ∈ l, P x) → P a

theorem native (i : w ⊆ s) : Handles (Proves s) w := by
  intro c m σ l a d h
  cases d with
  | forward => exact .fire (i m) σ h
  | reverse j k u =>
    refine .contra (i m) σ j k u (h _ (.head _)) ?_
    intro x e n
    exact h x (.tail _ (List.mem_filter.mpr ⟨e,bne_iff_ne.mpr n⟩))

theorem replay (i : Handles (Proves t) s) (d : Proves s a) : Proves t a := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k
  | ap _ _ h k => exact .ap h k
  | yes _ _ h k => exact .yes h k
  | no _ _ h k => exact .no h k
  | le _ _ _ h k j => exact .le h k j
  | nle _ _ _ h k j => exact .nle h k j
  | fire m σ _ h => exact i _ m σ .forward h
  | contra m σ j k u _ _ n h =>
    apply i _ m σ (.reverse j k u)
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact n
    obtain ⟨v,b⟩ := List.mem_filter.mp e
    exact h _ v (bne_iff_ne.mp b)

theorem lift (i : s ⊆ t) (d : Proves s a) : Proves t a := replay (native i) d

theorem Handles.append {P : Claim → Prop} (h : Handles P s) (k : Handles P t) :
    Handles P (s ++ t) := by
  intro c m
  exact (List.mem_append.mp m).elim (h c) (k c)

/-- A local proof can use the supplied premises as temporary ground facts. -/
def Local (s : Bundle) (l : List Claim) (a : Claim) := Proves (s ++ l.map assume) a

theorem given (s : Bundle) (m : a ∈ l) : Local s l a :=
  Proves.fire (c := assume a) (List.mem_append_right _ (List.mem_map_of_mem m))
    (fun _ => .k) (by intro x e; cases e)

theorem discharge (i : s ⊆ t) (d : Local s l a) (h : ∀ x ∈ l, Proves t x) :
    Proves t a := by
  refine replay ((native i).append ?_) d
  intro c m σ y b e _
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  cases e with
  | forward => exact h x j
  | reverse _ _ v => cases v

/-- Only the original theory and the inputs of one orientation are needed. -/
def Eliminates (s w : Bundle) :=
  ∀ c ∈ w, ∀ σ, ∀ {l a}, Direction (c σ) l a → Local s l a

/-- Adding the rules preserves every old-language consequence even alongside
arbitrary future rules. All rules here already use the same language. -/
def Conservative (s w : Bundle) :=
  ∀ t, s ⊆ t → ∀ a, Proves (t ++ w) a ↔ Proves t a

theorem Eliminates.handles (e : Eliminates s w) (i : s ⊆ t) : Handles (Proves t) w :=
  fun c m σ _ _ d => discharge i (e c m σ d)

theorem iff_local : Conservative s w ↔ Eliminates s w := by
  constructor
  · intro e c m σ x b d
    apply (e (s ++ x.map assume) (fun _ j => List.mem_append_left _ j) b).mp
    exact native (s := (s ++ x.map assume) ++ w)
      (w := w) (fun _ j => List.mem_append_right _ j) c m σ d
      (fun _ j => lift (fun _ k => List.mem_append_left _ k) (given s j))
  intro e u i p
  have j : u ⊆ u ++ w := fun _ m => List.mem_append_left _ m
  exact ⟨replay ((native (List.Subset.refl _)).append (e.handles i)),lift j⟩

theorem assume_iff : Handles (Proves s) [assume a] ↔ Proves s a := by
  constructor
  · exact fun h => h _ (.head _) (fun _ => .k) .forward (fun _ k => nomatch k)
  intro h c k σ l b d _
  obtain rfl := List.mem_singleton.mp k
  cases d with
  | forward => exact h
  | reverse _ _ i => cases i

/-- Installing a ground fact preserves all deductions iff we can already prove it. -/
theorem conservative_assume : Conservative s [assume a] ↔ Proves s a := by
  constructor
  · intro h
    exact (h s (List.Subset.refl _) a).mp (given (l := [a]) s (.head _))
  intro h u i b
  exact ⟨replay ((native (List.Subset.refl _)).append (assume_iff.mpr (lift i h))),
    lift (fun _ e => List.mem_append_left _ e)⟩

theorem Conservative.certified (h : Conservative s w) (i : Certified s) : Certified w := by
  intro c m σ l
  exact (((iff_local.mp h) c m σ .forward)).sound (i.append (assumed l))

theorem Conservative.compose {v : Bundle} (i : Conservative s w)
    (j : Conservative (s ++ w) v) : Conservative s (w ++ v) := by
  intro u k p
  have a : s ++ w ⊆ u ++ w := by
    intro c m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_left (fun n => k n))
  rw [← List.append_assoc,j _ a,i _ k]

end Signed

end Hstar.Observation.Completion.Reflection.Work
