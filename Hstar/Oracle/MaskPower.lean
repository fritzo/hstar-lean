module

public import Hstar.Oracle.MaskTabulate
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # The powerset as a fixed point type below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace MaskStream
open DataTerms

open Classical in
def flag (p : Prop) := if p then I else BOT

theorem flag_yes {p : Prop} (h : p) : flag p = I := by simp [flag,h]
theorem flag_no {p : Prop} (h : ¬p) : flag p = BOT := by simp [flag,h]
theorem flag_le (p : Prop) : flag p ≤ I := by
  by_cases d : p
  · exact (flag_yes d).le
  rw [flag_no d]
  exact embed_bot_le _

theorem id_ne : I ≠ BOT := fun e => Plotkin.idB_ne_bot (embedding.injective e)

theorem flag_order (p q : Prop) : flag p ≤ flag q ↔ (p → q) := by
  by_cases h : p
  · rw [flag_yes h]
    by_cases e : q
    · rw [flag_yes e]
      exact iff_of_true le_rfl (fun _ => e)
    rw [flag_no e]
    exact iff_of_false (fun v => id_ne (le_antisymm v (embed_bot_le _))) (fun v => e (v h))
  rw [flag_no h]
  exact iff_of_true (embed_bot_le _) (fun v => (h v).elim)

def name (s : Set ℕ) := pack (fun i => flag (i ∈ s))
def support (p : Completion) := {n | view n p ≠ BOT}
def project := tabulate check
def Canonical (p : Completion) := p ≤ I ∧ app (value project) p = p

variable {p q : Completion} {s t : Set ℕ}

theorem name_le (s : Set ℕ) : name s ≤ I := pack_le fun _ => flag_le _

theorem lookup (s : Set ℕ) (n : ℕ) : view n (name s) = flag (n ∈ s) :=
  view_pack (fun _ => flag_le _) n

theorem name_order : name s ≤ name t ↔ s ⊆ t :=
  (pack_order (fun _ => flag_le _) (fun _ => flag_le _)).trans
    ⟨fun h _ e => (flag_order ..).mp (h _) e,fun h _ => (flag_order ..).mpr fun e => h e⟩

theorem support_name (s : Set ℕ) : support (name s) = s := by
  ext n
  change view n (name s) ≠ BOT ↔ _
  rw [lookup]
  exact ⟨fun h => by_contra fun u => h (flag_no u),fun e => (flag_yes e).symm ▸ id_ne⟩

theorem name_injective : Function.Injective name :=
  Function.LeftInverse.injective (g := support) support_name

theorem project_at (d : p ≤ I) : app (value project) p = name (support p) := by
  rw [project,tabulate_at,name]
  apply congrArg pack
  funext n
  by_cases h : view n p = BOT
  · rw [flag_no (show ¬ n ∈ support p from fun e => e h),h,check_neg]
  rw [check_pos (view_le d n) h,flag_yes (show n ∈ support p from h)]

theorem canonical (s : Set ℕ) : Canonical (name s) :=
  ⟨name_le s,by rw [project_at (name_le s),support_name]⟩

theorem canonical_iff : Canonical p ↔ ∃ s, p = name s :=
  ⟨fun h => ⟨support p,h.2.symm.trans (project_at h.1)⟩,by rintro ⟨s,rfl⟩; exact canonical s⟩

theorem all_eq : value allTerm = name Set.univ := by
  rw [allTerm_at,name]
  simp only [flag_yes (Set.mem_univ _)]

theorem subset (h : Canonical p) : p ≤ value allTerm := by
  obtain ⟨s,rfl⟩ := canonical_iff.mp h
  rw [all_eq,name_order]
  exact Set.subset_univ s

theorem presentation (p : Completion) :
    p ≤ value allTerm ∧ app (value project) p = p ↔ ∃! s, p = name s := by
  have u : value allTerm ≤ I := all_eq.le.trans (name_le _)
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨s,e⟩ := (canonical_iff (p := p)).mp ⟨h.1.trans u,h.2⟩
    exact ⟨s,e,fun t u => name_injective (u.symm.trans e)⟩
  obtain ⟨s,rfl,_⟩ := h
  exact ⟨subset (canonical s),(canonical s).2⟩

def atom (n : ℕ) := place n I

theorem singleton (n : ℕ) : name {n} = atom n := by
  have b : ∀ i, place i BOT = BOT := by
    intro i
    induction i with
    | zero =>
      apply ext_app
      intro f
      apply ext_app
      intro x
      apply ext_app
      intro y
      simp only [place,Function.iterate_zero_apply,putL_at,bot_apply]
    | succ n ih => rw [place_succ,ih,putR_bot]
  apply le_antisymm
  · apply iSup_le
    intro i
    change place i (flag (i ∈ ({n} : Set ℕ))) ≤ atom n
    by_cases h : i = n
    · rw [flag_yes (show i ∈ ({n} : Set ℕ) from h),h]
      exact le_rfl
    rw [flag_no (show i ∉ ({n} : Set ℕ) from h),b]
    exact embed_bot_le _
  rw [atom,name,pack]
  refine le_iSup_of_le n ?_
  rw [flag_yes (Set.mem_singleton n)]

theorem member (n : ℕ) : atom n ≤ name s ↔ n ∈ s := by
  rw [← singleton,name_order,Set.singleton_subset_iff]

theorem atom_succ (n : ℕ) : atom (n+1) = app (value putR) (atom n) := place_succ n I

end MaskStream

end Hstar.Observation.Completion
