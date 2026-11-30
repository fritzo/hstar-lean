module

public import Hstar.Eta.Compare
import Mathlib.Order.Fin.Basic

/-!
# Finite variable application and eta expansion of normal trees

Application to a variable substitutes only variables, so it needs no
general beta-normalization procedure or termination assumption.
-/

@[expose] public section

namespace Hstar

mutual

theorem Bohm.rename_comp {n m l : Nat} (b : Bohm n)
    (ρ : Fin n → Fin m) (τ : Fin m → Fin l) :
    (b.rename ρ).rename τ = b.rename (fun i => τ (ρ i)) := by
  cases b with
  | bot => rfl
  | top => rfl
  | join a b =>
    change Bohm.join ((a.rename ρ).rename τ) ((b.rename ρ).rename τ) = _
    rw [Bohm.rename_comp a, Bohm.rename_comp b]
    rfl
  | kon b =>
    change Bohm.kon ((b.rename ρ).rename τ) = _
    rw [Bohm.rename_comp b]
    rfl
  | lam b =>
    change Bohm.lam ((b.rename (LambdaKappa.liftRen ρ)).rename (LambdaKappa.liftRen τ)) =
      Bohm.lam (b.rename (LambdaKappa.liftRen (fun i => τ (ρ i))))
    rw [Bohm.rename_comp b]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | head v bs =>
    change Bohm.head (τ (ρ v)) ((bs.rename ρ).rename τ) = _
    rw [BohmArgs.rename_comp bs]
    rfl

theorem BohmArgs.rename_comp {n m l : Nat} (bs : BohmArgs n)
    (ρ : Fin n → Fin m) (τ : Fin m → Fin l) :
    (bs.rename ρ).rename τ = bs.rename (fun i => τ (ρ i)) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    change BohmArgs.cons ((b.rename ρ).rename τ) ((bs.rename ρ).rename τ) = _
    rw [Bohm.rename_comp b, BohmArgs.rename_comp bs]
    rfl

end

theorem LambdaKappa.liftRen_injective {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) : Function.Injective (liftRen ρ) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hh := congrArg Fin.val hij
      change 0 = (ρ j).val + 1 at hh
      omega
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have hh := congrArg Fin.val hij
      change (ρ i).val + 1 = 0 at hh
      omega
    | succ j =>
      change (ρ i).succ = (ρ j).succ at hij
      exact congrArg Fin.succ (hρ (Fin.succ_injective _ hij))

private theorem args_test_rename {n m : Nat} (ρ : Fin n → Fin m)
    (check : Bohm n → Fin n → Bool) (check' : Bohm m → Fin m → Bool)
    (hc : ∀ b i, check' (b.rename ρ) (ρ i) = check b i)
    (bs : BohmArgs n) (vs : List (Fin n)) :
    (bs.rename ρ).test check' (vs.map ρ) = bs.test check vs := by
  cases bs with
  | nil => cases vs <;> rfl
  | cons b bs =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      change (check' (b.rename ρ) (ρ v) && (bs.rename ρ).test check' (vs.map ρ)) =
        (check b v && bs.test check vs)
      rw [hc, args_test_rename ρ check check' hc bs vs]

theorem etaCompare_rename (fuel : Nat) {n m : Nat} (b : Bohm n)
    (ρ : Fin n → Fin m) (hρ : Function.Injective ρ) (v : Fin n) (xs : List (Fin n)) :
    etaCompare fuel (b.rename ρ) (ρ v) (xs.map ρ) = etaCompare fuel b v xs := by
  induction fuel generalizing n m b ρ v xs with
  | zero => rfl
  | succ fuel ih =>
    cases b with
    | bot => rfl
    | top => rfl
    | join a b =>
      simp only [Bohm.rename, etaCompare, ih a ρ hρ, ih b ρ hρ]
    | head w bs =>
      have he : (ρ w == ρ v) = (w == v) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, hρ.eq_iff]
      simp only [Bohm.rename, etaCompare, he]
      rw [args_test_rename ρ _ _ (fun b i => ih b ρ hρ i []) bs xs]
    | lam b =>
      have hh := ih b (LambdaKappa.liftRen ρ) (LambdaKappa.liftRen_injective hρ)
        v.succ (xs.map Fin.succ ++ [0])
      unfold LambdaKappa.liftRen at hh
      simpa only [Bohm.rename, etaCompare,
        List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        Fin.cases_zero, Fin.cases_succ] using hh
    | kon b =>
      have hh := ih (b.rename Fin.succ) (LambdaKappa.liftRen ρ)
        (LambdaKappa.liftRen_injective hρ) v.succ (xs.map Fin.succ ++ [0])
      have he : (b.rename Fin.succ).rename (LambdaKappa.liftRen ρ) =
          (b.rename ρ).rename Fin.succ := by
        rw [Bohm.rename_comp, Bohm.rename_comp]
        rfl
      rw [he] at hh
      simpa only [Bohm.rename, etaCompare, LambdaKappa.liftRen,
        List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        Fin.cases_zero, Fin.cases_succ] using hh

def Bohm.appVar {n : Nat} : Bohm n → Fin n → Bohm n
  | .bot, _ => .bot
  | .top, _ => .top
  | .join a b, v => .join (a.appVar v) (b.appVar v)
  | .lam b, v => b.rename (Fin.cases v id)
  | .kon b, _ => b
  | .head w bs, v => .head w (bs.snoc (.head v .nil))

theorem Bohm.denote_appVar {n : Nat} (b : Bohm n) (v : Fin n)
    (env : Fin n → Observation.Behavior) :
    (b.appVar v).denote env = Observation.Behavior.app (b.denote env) (env v) := by
  cases b with
  | bot => rw [Bohm.appVar, Bohm.denote_bot, Observation.Behavior.bot_apply]
  | top => rw [Bohm.appVar, Bohm.denote_top, Observation.Behavior.top_apply]
  | join a b =>
    rw [Bohm.appVar, Bohm.denote_join, Bohm.denote_appVar a, Bohm.denote_appVar b,
      Bohm.denote_join, Observation.Behavior.sup_app]
  | kon b => exact (Bohm.denote_kon_apply env b (env v)).symm
  | lam b =>
    rw [Bohm.appVar, Bohm.denote_rename, Bohm.denote_lam_apply]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | head w bs =>
    rw [Bohm.appVar, Bohm.denote_head_append, Bohm.denote_head_values]
    rfl

def Bohm.etaBodyThree (b : Bohm 0) : Bohm 3 :=
  (((b.rename Fin.elim0).appVar 2).appVar 1).appVar 0

def Bohm.etaThree (b : Bohm 0) : Bohm 0 := .lam (.lam (.lam b.etaBodyThree))

theorem Bohm.denote_etaBodyThree (b : Bohm 0) (env : Fin 3 → Observation.Behavior) :
    b.etaBodyThree.denote env = Observation.Behavior.app
      (Observation.Behavior.app (Observation.Behavior.app (b.denote Fin.elim0) (env 2)) (env 1))
      (env 0) := by
  rw [Bohm.etaBodyThree, Bohm.denote_appVar, Bohm.denote_appVar, Bohm.denote_appVar,
    Bohm.denote_rename]
  have he : (fun i : Fin 0 => env (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → Observation.Behavior) :=
    funext (fun i => Fin.elim0 i)
  rw [he]

theorem Bohm.denote_etaThree (b : Bohm 0) :
    b.etaThree.denote Fin.elim0 = b.denote Fin.elim0 := by
  apply Observation.Behavior.ext
  intro f
  apply Observation.Behavior.ext
  intro x
  apply Observation.Behavior.ext
  intro y
  rw [Bohm.etaThree, Bohm.denote_lam_apply, Bohm.denote_lam_apply, Bohm.denote_lam_apply,
    Bohm.denote_etaBodyThree]
  rfl

end Hstar
