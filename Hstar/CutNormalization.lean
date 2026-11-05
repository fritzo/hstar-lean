module

public import Hstar.MaskChain
public import Hstar.EtaCutNormal
public import Hstar.IgnoredMasks
import Hstar.BohmStrictness
import Hstar.DeflationJoin

/-!
# Finite normalization certificates retaining projection refinements

The additional rules record the two head constructions used by adaptive
rank induction: an arrow consumes an argument, and a wide BOT mask ignores
its argument prefix. Projection refinements are retained as finite proof
data. Soundness constructs normal syntax, including for later refinements.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

mutual

inductive CutNormalization : {n : Nat} → CutProgram n → List (CutProgram n) → Type where
  | bot {n : Nat} (args : List (CutProgram n)) : CutNormalization .bot args
  | top {n : Nat} (args : List (CutProgram n)) : CutNormalization .top args
  | var {n : Nat} (v : Fin n) {args : List (CutProgram n)} :
      CutNormalizations args → CutNormalization (.var v) args
  | app {n : Nat} {f x : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization f (x :: args) → CutNormalization (.app f x) args
  | lam {n : Nat} {body : CutProgram (n + 1)} :
      CutNormalization body [] → CutNormalization (.lam body) []
  | beta {n : Nat} {body : CutProgram (n + 1)} {x : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization (body.substZero x) args → CutNormalization (.lam body) (x :: args)
  | kon {n : Nat} {body : CutProgram n} :
      CutNormalization body [] → CutNormalization (.kon body) []
  | drop {n : Nat} {body x : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization body args → CutNormalization (.kon body) (x :: args)
  | join {n : Nat} {f g : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization f args → CutNormalization g args → CutNormalization (.join f g) args
  | project {n : Nat} {t u : CutProgram n} {args rest : List (CutProgram n)} :
      CutNormalization t args → CutDecoration t u → CutDecorations args rest → CutNormalization u rest
  | arrowApply {n : Nat} (a : List EtaProjection) (b : EtaProjection) {f x : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization (.cut b (.app f (CutProgram.chain a x))) args →
        CutNormalization (.cut (.arrow (MaskChain.projection a) b) f) (x :: args)
  | ignorePartial {n : Nat} (zs : List (CutProgram n))
      (hz : ∀ z ∈ zs, z.isZero = true) {f : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization (f.apps zs) [] → args.length ≤ zs.length →
        CutNormalization (.cut (.botMask zs.length) f) args
  | ignoreFull {n : Nat} (zs front : List (CutProgram n))
      (hz : ∀ z ∈ zs, z.isZero = true) (hlen : front.length = zs.length)
      {f : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization (f.apps zs) args →
        CutNormalization (.cut (.botMask zs.length) f) (front ++ args)

inductive CutNormalizations : {n : Nat} → List (CutProgram n) → Type where
  | nil {n : Nat} : CutNormalizations ([] : List (CutProgram n))
  | cons {n : Nat} {t : CutProgram n} {args : List (CutProgram n)} :
      CutNormalization t [] → CutNormalizations args → CutNormalizations (t :: args)

end

mutual

def CutNormalization.decorate {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : (u : CutProgram n) → (rest : List (CutProgram n)) →
      CutDecoration t u → CutDecorations args rest → NormalValue (fun env =>
        Observation.Behavior.applyList (u.denote env) (rest.map (CutProgram.denote env))) :=
  match h with
  | .bot _ => fun u rest d _ => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | bot => exact NormalValue.bot.cast (fun env => by
        rw [hp, CutProgram.denote_bot, EtaProjection.strict, Observation.Behavior.applyList_bot])
  | .top _ => fun u rest d _ => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | top =>
      by_cases ht : p.topFlag = true
      · exact NormalValue.top.cast (fun env => by
          rw [hp, CutProgram.denote_top, EtaProjection.top_value, ht]
          exact (Observation.Behavior.applyList_top _).symm)
      · have hf : p.topFlag = false := by cases h : p.topFlag <;> simp_all
        exact NormalValue.bot.cast (fun env => by
          rw [hp, CutProgram.denote_top, EtaProjection.top_value, hf]
          exact (Observation.Behavior.applyList_bot _).symm)
  | .var v hs => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | var _ =>
      let ns := CutNormalizations.decorate hs rest ds
      refine ⟨p.normalizer.spine v .nil ns.trees, fun env => ?_⟩
      rw [hp, p.normalizer.spine_correct, ns.correct]
      rfl
  | .app hf => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | app df dx =>
      exact (CutNormalization.decorate hf _ _ (.mask (.arrow .identity p) df)
        (.cons dx ds)).cast (fun env => by
          rw [hp]
          change Observation.Behavior.applyList
            (Observation.Behavior.app ((CutProgram.cut (.arrow .identity p) _).denote env) _) _ = _
          rw [CutProgram.denote_cut, EtaProjection.denote,
            Observation.Behavior.projectionArrow_apply, EtaProjection.denote,
            Observation.Behavior.identity_apply]
          rfl)
  | .lam hb => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @lam _ _ newBody db =>
      cases ds with
      | nil =>
        let nb := CutNormalization.decorate hb _ [] db .nil
        refine ⟨p.normalizer.cut (.lam nb.tree), fun env => ?_⟩
        rw [p.normalizer.cut_correct, hp]
        change Observation.Behavior.app p.denote ((Bohm.lam nb.tree).denote env) =
          Observation.Behavior.app p.denote ((CutProgram.lam newBody).denote env)
        congr 1
        apply Observation.Behavior.ext
        intro x
        rw [Bohm.denote_lam_apply, CutProgram.denote_lam_apply]
        exact nb.correct (Fin.cases x env)
  | .beta hb => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @lam _ _ newBody db =>
      cases ds with
      | @cons _ newArgument _ newArguments dx dr =>
        exact (NormalValue.projectedApplication p
          (fun env => (CutProgram.lam newBody).denote env) (fun env => newArgument.denote env)
          (fun env => newArguments.map (CutProgram.denote env))
          (fun a b => (CutNormalization.decorate hb _ _
            (.mask b (db.substZero (.mask a dx))) dr).cast (fun env => by
              simp only [CutProgram.denote_cut, CutProgram.denote_substZero,
                CutProgram.denote_lam_apply]))).cast (fun env => by rw [hp]; rfl)
  | .kon hb => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @kon _ _ newBody db =>
      cases ds with
      | nil =>
        let nb := CutNormalization.decorate hb _ [] db .nil
        refine ⟨p.normalizer.cut (.kon nb.tree), fun env => ?_⟩
        rw [p.normalizer.cut_correct, hp]
        change Observation.Behavior.app p.denote ((Bohm.kon nb.tree).denote env) =
          Observation.Behavior.app p.denote ((CutProgram.kon newBody).denote env)
        congr 1
        apply Observation.Behavior.ext
        intro x
        rw [Bohm.denote_kon_apply, CutProgram.denote_kon_apply]
        exact nb.correct env
  | .drop hb => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @kon _ _ newBody db =>
      cases ds with
      | @cons _ newArgument _ newArguments dx dr =>
        exact (NormalValue.projectedApplication p
          (fun env => (CutProgram.kon newBody).denote env) (fun env => newArgument.denote env)
          (fun env => newArguments.map (CutProgram.denote env))
          (fun _ b => (CutNormalization.decorate hb _ _ (.mask b db) dr).cast (fun env => by
            simp only [CutProgram.denote_cut, CutProgram.denote_kon_apply]))).cast
              (fun env => by rw [hp]; rfl)
  | .join hf hg => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | join df dg =>
      exact (NormalValue.join
        (CutNormalization.decorate hf _ _ (.mask p df) ds)
        (CutNormalization.decorate hg _ _ (.mask p dg) ds)).cast (fun env => by
          rw [CutProgram.denote_cut, CutProgram.denote_cut, hp, CutProgram.denote_join,
            Observation.Behavior.EtaProjection_preservesJoin, Observation.Behavior.applyList_sup])
  | .project h d0 ds0 => fun u rest d ds =>
      CutNormalization.decorate h u rest (d0.trans d) (ds0.trans ds)
  | .arrowApply a b hc => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @cut _ _ _ newFunction df =>
      cases ds with
      | @cons _ newArgument _ newArguments dx dr =>
        exact (NormalValue.projectedApplication p
          (fun env => (CutProgram.cut (.arrow (MaskChain.projection a) b) newFunction).denote env)
          (fun env => newArgument.denote env)
          (fun env => newArguments.map (CutProgram.denote env))
          (fun c e => (CutNormalization.decorate hc _ _
            (.mask e (.cut b (.app df (CutDecoration.chain a (.mask c dx))))) dr).cast (fun env => by
              simp only [CutProgram.denote_cut, CutProgram.denote_app, CutProgram.denote_chain]
              rw [EtaProjection.denote, Observation.Behavior.projectionArrow_apply]))).cast
                (fun env => by rw [hp]; rfl)
  | .ignorePartial zs hz hc hargs => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @cut _ _ _ newFunction df =>
      let core := CutNormalization.decorate hc _ [] (df.apps (CutDecorations.refl zs)) .nil
      have hrest : rest.length ≤ zs.length := by rw [← ds.length]; exact hargs
      refine ⟨ignoredPrefixNormal p zs.length rest.length core.tree, fun env => ?_⟩
      have he : core.tree.denote env = Observation.Behavior.applyList
          (newFunction.denote env) (List.replicate zs.length ⊥) := by
        have h := core.correct env
        change core.tree.denote env = (CutProgram.apps _ zs).denote env at h
        rw [CutProgram.denote_apps, CutProgram.values_zero zs hz] at h
        exact h
      rw [hp, CutProgram.denote_cut, botMask_eq_ignore_normal zs.length _ core.tree env he]
      simpa only [List.length_map] using denote_ignoredPrefixNormal p zs.length core.tree
        (rest.map (CutProgram.denote env)) (by simpa only [List.length_map] using hrest) env
  | .ignoreFull zs front hz hlen hc => fun u rest d ds => by
    obtain ⟨_, p, dn, hp⟩ := d.root
    cases dn with
    | @cut _ _ _ newFunction df =>
      obtain ⟨front', back', he, dl, dr⟩ := ds.split front _
      subst rest
      have hfront : front'.length = zs.length := dl.length.symm.trans hlen
      exact (CutNormalization.decorate hc _ _
        (.mask (p.drop zs.length) (df.apps (CutDecorations.refl zs))) dr).cast (fun env => by
          have hd := p.drop_botMask (newFunction.denote env) (front'.map (CutProgram.denote env))
          simp only [List.length_map, hfront] at hd
          rw [CutProgram.denote_cut, CutProgram.denote_apps, CutProgram.values_zero zs hz,
            hp, CutProgram.denote_cut, List.map_append, Observation.Behavior.applyList_append, hd])

def CutNormalizations.decorate {n : Nat} {args : List (CutProgram n)}
    (h : CutNormalizations args) : (rest : List (CutProgram n)) →
      CutDecorations args rest → NormalValues (fun env => rest.map (CutProgram.denote env)) :=
  match h with
  | .nil => fun rest ds => by cases ds with | nil => exact ⟨.nil, fun _ => rfl⟩
  | .cons h hs => fun rest ds => by
    cases ds with
    | cons d ds =>
      let a := CutNormalization.decorate h _ [] d .nil
      let more := CutNormalizations.decorate hs _ ds
      exact ⟨.cons a.tree more.trees, fun env => congrArg₂ List.cons (a.correct env) (more.correct env)⟩

end

/-- Evaluate a finite certificate to normal syntax. The certificate remains
available for further `project` refinements; output syntax is never selected
by semantic choice. -/
def CutNormalization.normalize {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : NormalValue (fun env =>
      Observation.Behavior.applyList (t.denote env) (args.map (CutProgram.denote env))) :=
  h.decorate t args (CutDecoration.refl t) (CutDecorations.refl args)

end Hstar
