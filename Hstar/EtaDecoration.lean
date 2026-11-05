module

public import Hstar.BohmRename
public import Hstar.ProbeTags
import Hstar.HeadReadback
import Hstar.NormalReadback

/-! Semantic equations for the shared type assignment used in eta separation. -/

@[expose] public section

namespace Hstar.Observation.Behavior

def decorateEnv {n : Nat} (ρ : List Bool → PairData) (Γ : Fin n → TypeTag)
    (env : Fin n → Behavior) : Fin n → Behavior :=
  fun i => app (probePair ρ (Γ i).type).2 (env i)

def decorate {n : Nat} (ρ : List Bool → PairData) (Γ : Fin n → TypeTag)
    (out : TypeTag) (b : Bohm n) (env : Fin n → Behavior) : Behavior :=
  app (probePair ρ out.type).1 (b.denote (decorateEnv ρ Γ env))

theorem decorate_lam_at {n : Nat} (ρ : List Bool → PairData) (Γ : Fin n → TypeTag)
    (out : TypeTag) (b : Bohm (n + 1)) (env : Fin n → Behavior) (x : Behavior)
    (hh : 0 < out.height) :
    app (decorate ρ Γ out (.lam b) env) x =
      decorate ρ (Fin.cases out.left Γ) out.right b (Fin.cases x env) := by
  unfold decorate
  rw [out.type_arrow hh, probe_retract_at, Bohm.denote_lam_apply]
  congr 1
  apply congrArg (fun e => b.denote e)
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem decorate_kon_at {n : Nat} (ρ : List Bool → PairData) (Γ : Fin n → TypeTag)
    (out : TypeTag) (b : Bohm n) (env : Fin n → Behavior) (x : Behavior)
    (hh : 0 < out.height) :
    app (decorate ρ Γ out (.kon b) env) x =
      decorate ρ (Fin.cases out.left Γ) out.right (b.rename Fin.succ) (Fin.cases x env) := by
  unfold decorate
  rw [out.type_arrow hh, probe_retract_at, Bohm.denote_kon_apply, Bohm.denote_rename]
  rfl

theorem decorate_head {n : Nat} (ρ : List Bool → PairData) (Γ : Fin n → TypeTag)
    (out : TypeTag) (w : Fin n) (bs : BohmArgs n) (env : Fin n → Behavior)
    (hk : bs.elems.length ≤ (Γ w).height) :
    decorate ρ Γ out (.head w bs) env =
      app (probePair ρ out.type).1
        (app (probePair ρ ((Γ w).drop bs.elems.length).type).2
          (applyList (env w) (tagRetractArgs ρ (Γ w) (bs.values (decorateEnv ρ Γ env))))) := by
  rw [decorate, Bohm.denote_head_values]
  change app (probePair ρ out.type).1
    (applyList (app (probePair ρ (Γ w).type).2 (env w)) (bs.values (decorateEnv ρ Γ env))) = _
  rw [tag_section_applyList _ _ _ _ (by simpa only [BohmArgs.values_elems, List.length_map] using hk)]
  simp only [BohmArgs.values_elems, List.length_map]

private theorem bot_args (xs : List Behavior) : List.Forall₂ (· ≤ ·) (List.replicate xs.length ⊥) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons _root_.bot_le ih

theorem tagRetractArgs_argument_bound (ρ : List Bool → PairData) (t : TypeTag)
    (pre post : List Behavior) (x e f : Behavior)
    (he : e ≤ app (probePair ρ (t.domain pre.length).type).1 x) :
    applyList (app (applyList f (List.replicate pre.length ⊥)) e) (List.replicate post.length ⊥) ≤
      applyList f (tagRetractArgs ρ t (pre ++ x :: post)) := by
  rw [tagRetractArgs_split, applyList_append, applyList]
  have hp := applyList_mono₂ (le_rfl : f ≤ f) (bot_args (tagRetractArgs ρ t pre))
  simp only [tagRetractArgs_length] at hp
  apply applyList_mono₂ (app_mono hp he)
  simpa only [tagRetractArgs_length] using bot_args (tagRetractArgs ρ ((t.drop pre.length).right) post)

end Hstar.Observation.Behavior
