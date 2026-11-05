module

public import Hstar.EtaCuts
public import Hstar.NormalComputation
import Hstar.BohmStrictness
import Hstar.DeflationJoin

/-!
# Effective normal forms after finite eta cuts

The input is a complete finite normal-order computation, plus projection
decorations on its source and stack. The output contains a computed finite
normal tree and equality under every environment. No decision procedure
for normalization of arbitrary untyped programs is assumed.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

/-- The normal syntax is data; the proof does not select that data. -/
structure NormalValue {n : Nat} (value : (Fin n → Behavior) → Behavior) where
  tree : Bohm n
  correct : ∀ env, tree.denote env = value env

namespace NormalValue

def cast {n : Nat} {f g : (Fin n → Behavior) → Behavior} (a : NormalValue f)
    (h : ∀ env, f env = g env) : NormalValue g := ⟨a.tree, fun env => (a.correct env).trans (h env)⟩

def bot {n : Nat} : NormalValue (fun _ : Fin n → Behavior => ⊥) := ⟨.bot, fun env => Bohm.denote_bot env⟩

def top {n : Nat} : NormalValue (fun _ : Fin n → Behavior => ⊤) := ⟨.top, fun env => Bohm.denote_top env⟩

def join {n : Nat} {f g : (Fin n → Behavior) → Behavior} (a : NormalValue f) (b : NormalValue g) :
    NormalValue (fun env => f env ⊔ g env) :=
  ⟨.join a.tree b.tree, fun env => by rw [Bohm.denote_join, a.correct, b.correct]⟩

/-- Projection syntax decides how a projected function consumes its next
argument. The resolver handles the strictly smaller source computation. -/
def projectedApplication {n : Nat} (p : EtaProjection)
    (f x : (Fin n → Behavior) → Behavior) (rest : (Fin n → Behavior) → List Behavior)
    (resolve : ∀ a b : EtaProjection, NormalValue (fun env =>
      Observation.Behavior.applyList
        (Observation.Behavior.app b.denote
          (Observation.Behavior.app (f env) (Observation.Behavior.app a.denote (x env)))) (rest env))) :
    NormalValue (fun env => Observation.Behavior.applyList
      (Observation.Behavior.app (Observation.Behavior.app p.denote (f env)) (x env)) (rest env)) :=
  match p with
  | .bot => bot.cast (fun env => by
      simp only [EtaProjection.denote, Observation.Behavior.bot_apply,
        Observation.Behavior.applyList_bot])
  | .identity => (resolve .identity .identity).cast (fun env => by
      simp only [EtaProjection.denote, Observation.Behavior.identity_apply])
  | .join a b => (join (projectedApplication a f x rest resolve)
      (projectedApplication b f x rest resolve)).cast (fun env => by
        simp only [EtaProjection.denote, Observation.Behavior.sup_app,
          Observation.Behavior.applyList_sup])
  | .arrow a b => (resolve a b).cast (fun env => by
      rw [EtaProjection.denote, Observation.Behavior.projectionArrow_apply])

end NormalValue

inductive EtaCutArgs : {n : Nat} → List (LambdaKappa n) → Type where
  | nil {n : Nat} : EtaCutArgs ([] : List (LambdaKappa n))
  | cons {n : Nat} {t : LambdaKappa n} {args : List (LambdaKappa n)} :
      EtaCut t → EtaCutArgs args → EtaCutArgs (t :: args)

namespace EtaCutArgs

def values {n : Nat} {args : List (LambdaKappa n)} (ds : EtaCutArgs args)
    (env : Fin n → Behavior) : List Behavior :=
  match ds with
  | .nil => []
  | .cons d ds => d.denote env :: ds.values env

end EtaCutArgs

structure NormalValues {n : Nat} (values : (Fin n → Behavior) → List Behavior) where
  trees : BohmArgs n
  correct : ∀ env, trees.values env = values env

mutual

def NormalComputation.etaCut {n : Nat} {t : LambdaKappa n} {args : List (LambdaKappa n)}
    {b : Bohm n} (h : NormalComputation t args b) :
    (d : EtaCut t) → (ds : EtaCutArgs args) → NormalValue (fun env =>
      Observation.Behavior.applyList (d.denote env) (ds.values env)) :=
  match h with
  | .bot _ => fun d ds => by
    cases d with
    | bot p => exact NormalValue.bot.cast (fun env => by
        rw [EtaCut.denote_bot, Observation.Behavior.applyList_bot])
  | .top _ => fun d ds => by
    cases d with
    | top p =>
      cases hp : p.topFlag with
      | false => exact NormalValue.bot.cast (fun env => by
          rw [EtaCut.denote_top, hp]
          exact (Observation.Behavior.applyList_bot _).symm)
      | true => exact NormalValue.top.cast (fun env => by
          rw [EtaCut.denote_top, hp]
          exact (Observation.Behavior.applyList_top _).symm)
  | .var v hs => fun d ds => by
    cases d with
    | var p _ =>
      let ns := NormalComputations.etaCut hs ds
      refine ⟨p.normalizer.spine v .nil ns.trees, fun env => ?_⟩
      rw [p.normalizer.spine_correct, EtaCut.denote_var, ns.correct]
      rfl
  | .app hf => fun d ds => by
    cases d with
    | app p df dx =>
      exact (NormalComputation.etaCut hf (df.mask (.arrow .identity p)) (.cons dx ds)).cast
        (fun env => by
          change Observation.Behavior.applyList
            (Observation.Behavior.app ((df.mask (.arrow .identity p)).denote env)
              (dx.denote env)) (ds.values env) = _
          rw [EtaCut.denote_mask, EtaProjection.denote,
            Observation.Behavior.projectionArrow_apply, EtaProjection.denote,
            Observation.Behavior.identity_apply, EtaCut.denote_app])
  | .lam hb => fun d ds => by
    cases d with
    | lam p db =>
      cases ds with
      | nil =>
        let nb := NormalComputation.etaCut hb db .nil
        refine ⟨p.normalizer.cut (.lam nb.tree), fun env => ?_⟩
        rw [p.normalizer.cut_correct]
        change Observation.Behavior.app p.denote ((Bohm.lam nb.tree).denote env) =
          (EtaCut.lam p db).denote env
        rw [EtaCut.denote_lam]
        congr 1
        apply Observation.Behavior.ext
        intro x
        rw [Bohm.denote_lam_apply, EtaCut.lambdaValue_apply]
        exact nb.correct (Fin.cases x env)
  | .beta hb => fun d ds => by
    cases d with
    | lam p db =>
      cases ds with
      | cons dx rest =>
        exact (NormalValue.projectedApplication p db.lambdaValue dx.denote rest.values
          (fun a c => (NormalComputation.etaCut hb
            ((db.substZero (dx.mask a)).mask c) rest).cast (fun env => by
              rw [EtaCut.denote_mask, EtaCut.denote_substZero, EtaCut.denote_mask,
                EtaCut.lambdaValue_apply]))).cast (fun env => by
                  rw [EtaCut.denote_lam]
                  rfl)
  | .kon hb => fun d ds => by
    cases d with
    | kon p db =>
      cases ds with
      | nil =>
        let nb := NormalComputation.etaCut hb db .nil
        refine ⟨p.normalizer.cut (.kon nb.tree), fun env => ?_⟩
        rw [p.normalizer.cut_correct]
        change Observation.Behavior.app p.denote ((Bohm.kon nb.tree).denote env) =
          (EtaCut.kon p db).denote env
        rw [EtaCut.denote_kon]
        congr 1
        apply Observation.Behavior.ext
        intro x
        rw [Bohm.denote_kon_apply]
        change nb.tree.denote env = Algebra.app (Algebra.app (Algebra.denote .k)
          (db.denote env)) x
        rw [Algebra.k_apply]
        exact nb.correct env
  | .drop hb => fun d ds => by
    cases d with
    | kon p db =>
      cases ds with
      | cons dx rest =>
        exact (NormalValue.projectedApplication p
          (fun env => Observation.Behavior.app (Algebra.denote .k) (db.denote env))
          dx.denote rest.values (fun _ c =>
            (NormalComputation.etaCut hb (db.mask c) rest).cast (fun env => by
              rw [EtaCut.denote_mask]
              change Observation.Behavior.applyList _ _ =
                Observation.Behavior.applyList
                  (Observation.Behavior.app c.denote (Algebra.app
                    (Algebra.app (Algebra.denote .k) (db.denote env)) _)) _
              rw [Algebra.k_apply]))).cast (fun env => by
                rw [EtaCut.denote_kon]
                rfl)
  | .join hf hg => fun d ds => by
    cases d with
    | join p df dg =>
      exact (NormalValue.join
        (NormalComputation.etaCut hf (df.mask p) ds)
        (NormalComputation.etaCut hg (dg.mask p) ds)).cast (fun env => by
          rw [EtaCut.denote_mask, EtaCut.denote_mask, EtaCut.denote_join,
            Observation.Behavior.EtaProjection_preservesJoin,
            Observation.Behavior.applyList_sup])

def NormalComputations.etaCut {n : Nat} {args : List (LambdaKappa n)} {bs : BohmArgs n}
    (h : NormalComputations args bs) :
    (ds : EtaCutArgs args) → NormalValues ds.values :=
  match h with
  | .nil => fun ds => by
    cases ds with
    | nil => exact ⟨.nil, fun _ => rfl⟩
  | .cons h hs => fun ds => by
    cases ds with
    | cons d ds =>
      let a := NormalComputation.etaCut h d .nil
      let rest := NormalComputations.etaCut hs ds
      exact ⟨.cons a.tree rest.trees, fun env =>
        congrArg₂ List.cons (a.correct env) (rest.correct env)⟩

end

/-- Every finite projection decoration of a normal source has a computed
normal representative, uniformly over all free-variable assignments. -/
def Bohm.normalizeEtaCut {n : Nat} (b : Bohm n) (d : EtaCut b.toLambda) :
    NormalValue d.denote := NormalComputation.etaCut b.normalComputation d .nil

end Hstar
