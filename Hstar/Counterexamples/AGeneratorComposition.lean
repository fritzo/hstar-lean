module

public import Hstar.Prod
import Hstar.A.Reduction
import Hstar.AdjointPairs
public import Hstar.A.Applications
public import Hstar.TypeClosure

/-!
# Pairwise absorption alone does not imply closure

Start by casting a product, then postcompose its first field by the
retraction and precompose its second field by the section. These
transformations compose exactly with the admissible pairs. Starting from
the pair of identities, A gives the join of the admissible pairs. A
second application can disambiguate that join to one product, losing
the correlation between the two fields.
-/

@[expose] public section

namespace Hstar.TypeConstruction.AGeneratorComposition

open Observation (Behavior)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "TOP" => (Top.top : Behavior)
local infixl:75 " @@ " => Expr.app

def handlerBody : Expr (Fin 6) :=
  .var 2 @@ (.const .b @@ .var 5 @@ .var 1) @@ (.const .b @@ .var 0 @@ .var 4)

def generatorBody : Expr (Fin 4) :=
  .const .prodCast @@ .var 1 @@ handlerBody.bindFin.bindFin

/-- `λr s x k. PROD x (λa b. k (r ∘ a) (b ∘ s))`. -/
def generatorTerm : Term := Expr.bindAll generatorBody

abbrev generator : Behavior := Algebra.denote generatorTerm

abbrev transform (r s x : Behavior) : Behavior := app (app (app generator r) s) x

private def env (r s x k : Behavior) : Fin 4 → Behavior :=
  Fin.cases k (Fin.cases x (Fin.cases s (Fin.cases r Fin.elim0)))

private def handler (r s x k : Behavior) : Behavior :=
  Algebra.eval (env r s x k) handlerBody.bindFin.bindFin

private theorem transform_apply (r s x k : Behavior) :
    app (transform r s x) k = app (app prodCast x) (handler r s x k) := by
  exact Expr.bindAll_apply generatorBody (env r s x k)

private theorem handler_apply (r s x k a b : Behavior) :
    app (app (handler r s x k) a) b = app (app k (Algebra.comp r a)) (Algebra.comp b s) := by
  rw [handler, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]
  rfl

private theorem transform_of_top (r s x : Behavior) (hx : app prodCast x = TOP) :
    transform r s x = TOP := by
  apply ext
  intro k
  rw [transform_apply, hx, top_apply, top_apply]

private theorem transform_of_pair (r s x a b : Behavior) (hx : app prodCast x = Algebra.pair a b) :
    transform r s x = Algebra.pair (Algebra.comp r a) (Algebra.comp b s) := by
  apply ext
  intro k
  rw [transform_apply, hx, Behavior.pair_apply, Behavior.pair_apply, handler_apply]

theorem transform_identity (x : Behavior) : transform I I x = app prodCast x := by
  rcases prodCast_range x with hx | hx
  · exact (transform_of_top _ _ _ hx).trans hx.symm
  · conv_lhs => rw [transform_of_pair _ _ _ _ _ hx, Algebra.identity_comp, Algebra.comp_identity]
    exact hx.symm

theorem generator_functorial (r s t u : Behavior) :
    Algebra.comp (app (app generator r) s) (app (app generator t) u) =
      app (app generator (Algebra.comp r t)) (Algebra.comp u s) := by
  apply ext
  intro x
  rw [Behavior.comp_apply]
  change transform r s (transform t u x) = transform (Algebra.comp r t) (Algebra.comp u s) x
  rcases prodCast_range x with hx | hx
  · rw [transform_of_top t u x hx, transform_of_top _ _ _ prodCast_top,
      transform_of_top _ _ _ hx]
  · rw [transform_of_pair t u x _ _ hx, transform_of_pair _ _ _ _ _ (prodCast_pair _ _),
      transform_of_pair _ _ _ _ _ hx, Algebra.comp_assoc, Algebra.comp_assoc]

theorem generator_extensive_instance : I ≤ app (app generator I) I := by
  apply Algebra.le_of_app_le
  intro x
  rw [Algebra.identity_apply]
  change x ≤ transform I I x
  rw [transform_identity]
  exact prodCast_extensive x

theorem generator_mixed_absorption (r s t u : Behavior)
    (hrs : Algebra.Admissible r s) (htu : Algebra.Admissible t u) :
    Algebra.comp (app (app generator r) s) (app (app generator t) u) ≤
      app aConstructor generator := by
  rw [generator_functorial]
  exact aBind_instance_le generator [] (Algebra.admissible_comp hrs htu)

theorem cast_pair_identity :
    app (app aConstructor generator) (Algebra.pair I I) = aConstructor := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff generator [_] _).mpr
    intro r s hrs
    change transform r s (Algebra.pair I I) ≤ aConstructor
    rw [transform_of_pair _ _ _ _ _ (prodCast_pair I I), Algebra.identity_comp, Algebra.comp_identity]
    exact pair_le_aConstructor hrs
  · apply (traces_le_iff _ _).mp
    intro args ha
    obtain ⟨r, s, hrs, hargs⟩ := (aConstructor_trace_iff args).mp ha
    have h := aBind_instance_le generator [Algebra.pair I I] hrs
    change transform r s (Algebra.pair I I) ≤ _ at h
    rw [transform_of_pair _ _ _ _ _ (prodCast_pair I I), Algebra.identity_comp, Algebra.comp_identity] at h
    exact (traces_le_iff _ _).mpr h hargs

private theorem pair_div_top_le_prod_a : Algebra.pair div TOP ≤ app prodCast aConstructor := by
  rcases prodCast_range aConstructor with ht | hp
  · rw [ht]
    exact le_top
  · have hr := app_mono ((pair_le_aConstructor strictness_generated.admissible).trans
      (prodCast_extensive aConstructor)) (le_refl K)
    have hs := app_mono ((pair_le_aConstructor safety_generated.admissible).trans
      (prodCast_extensive aConstructor)) (le_refl falseSelector)
    rw [pair_k_apply] at hr
    rw [pair_false_apply] at hs
    conv_rhs => rw [hp]
    exact pair_mono hr hs

theorem generator_not_closure : ¬ IsClosure (app aConstructor generator) := by
  intro hc
  have hi := hc.idempotent (Algebra.pair I I)
  rw [cast_pair_identity] at hi
  have h := aBind_instance_le generator [aConstructor] Algebra.admissible_identity
  change transform I I aConstructor ≤ app (app aConstructor generator) aConstructor at h
  rw [transform_identity, hi] at h
  have hprobe := app_mono (app_mono (pair_div_top_le_prod_a.trans h) (le_refl B))
    (le_refl (⊥ : Behavior))
  have hAB : app aConstructor B = I := by
    simpa only [Behavior.identity_apply] using
      aBind_fusion B I (fun _ _ => (Behavior.identity_apply _).symm)
  rw [Behavior.pair_apply, hAB, Behavior.identity_apply] at hprobe
  change app (Algebra.comp div TOP) ⊥ ≤ ⊥ at hprobe
  rw [Behavior.comp_apply, top_apply, div_top] at hprobe
  exact not_le_of_gt bot_lt_top hprobe

end Hstar.TypeConstruction.AGeneratorComposition
