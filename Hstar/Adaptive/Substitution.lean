module

public import Hstar.Adaptive.Head

/-!
# One shared adaptive mask for all substituted head occurrences

The construction is over finite computation certificates. Existing
projection nodes and ignored arguments remain in that certificate language;
no replacement by a semantic normal representative is used.
-/

@[expose] public section

namespace Hstar

namespace CutProgram

def headSubst {n m : Nat} (ρ : Fin n → Option (Fin m)) (head : CutProgram m) :
    Fin n → CutProgram m := fun i => match ρ i with
  | none => head
  | some v => .var v

def liftHeads {n m : Nat} (ρ : Fin n → Option (Fin m)) :
    Fin (n + 1) → Option (Fin (m + 1)) :=
  Fin.cases (some 0) (fun i => (ρ i).map Fin.succ)

theorem lift_headSubst {n m : Nat} (ρ : Fin n → Option (Fin m)) (head : CutProgram m) :
    headSubst (liftHeads ρ) (head.rename Fin.succ) = liftSub (headSubst ρ head) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  cases hj : ρ j <;> simp only [headSubst, liftHeads, liftSub, Fin.cases_succ, hj,
    Option.map_none, Option.map_some, CutProgram.rename]

theorem lift_headSubst_chain {n m : Nat} (ρ : Fin n → Option (Fin m))
    (ps : List EtaProjection) (head : CutProgram m) :
    headSubst (liftHeads ρ) (chain ps (head.rename Fin.succ)) =
      liftSub (headSubst ρ (chain ps head)) := by
  rw [← rename_chain, lift_headSubst]

end CutProgram

namespace CutDecoration

def headSubst {n m : Nat} (t : CutProgram n) (ρ : Fin n → Option (Fin m))
    {head newHead : CutProgram m} (d : CutDecoration head newHead) :
    CutDecoration (t.subst (CutProgram.headSubst ρ head)) (t.subst (CutProgram.headSubst ρ newHead)) :=
  (refl t).subst _ _ (fun i => by cases hi : ρ i with
    | none => simpa only [CutProgram.headSubst, hi] using d
    | some v => simpa only [CutProgram.headSubst, hi] using CutDecoration.var v)

end CutDecoration

def CutDecorations.headSubst {n m : Nat} (ts : List (CutProgram n))
    (ρ : Fin n → Option (Fin m)) {head newHead : CutProgram m} (d : CutDecoration head newHead) :
    CutDecorations (ts.map (CutProgram.subst (CutProgram.headSubst ρ head)))
      (ts.map (CutProgram.subst (CutProgram.headSubst ρ newHead))) :=
  match ts with
  | [] => .nil
  | t :: ts => .cons (CutDecoration.headSubst t ρ d) (CutDecorations.headSubst ts ρ d)

def CutDecorations.subst {n m : Nat} {xs ys : List (CutProgram n)}
    (d : CutDecorations xs ys) (σ τ : Fin n → CutProgram m)
    (ds : ∀ i, CutDecoration (σ i) (τ i)) :
    CutDecorations (xs.map (CutProgram.subst σ)) (ys.map (CutProgram.subst τ)) :=
  match d with
  | .nil => .nil
  | .cons d dl => .cons (d.subst σ τ ds) (dl.subst σ τ ds)

structure SubMaskResult (depth : Nat) {n m : Nat} (ρ : Fin n → Option (Fin m))
    (head : CutProgram m) (t : CutProgram n) (args : List (CutProgram n)) where
  chain : List EtaProjection
  ranked : MaskChain.Ranked depth chain
  certificate : CutNormalization
    (t.subst (CutProgram.headSubst ρ (CutProgram.chain chain head)))
    (args.map (CutProgram.subst (CutProgram.headSubst ρ (CutProgram.chain chain head))))

structure SubMasksResult (depth : Nat) {n m : Nat} (ρ : Fin n → Option (Fin m))
    (head : CutProgram m) (args : List (CutProgram n)) where
  chain : List EtaProjection
  ranked : MaskChain.Ranked depth chain
  certificates : CutNormalizations
    (args.map (CutProgram.subst (CutProgram.headSubst ρ (CutProgram.chain chain head))))

structure SubMaskSolver (depth : Nat) where
  solve : ∀ {n : Nat} {t : CutProgram n} {args : List (CutProgram n)},
    CutNormalization t args → (m : Nat) → (ρ : Fin n → Option (Fin (m + 1))) →
      (head : CutProgram (m + 1)) → CutNormalization head [] → SubMaskResult depth ρ head t args

mutual

def adaptiveSubMask {depth n : Nat} (solver : HeadMaskSolver depth)
    {t : CutProgram n} {args : List (CutProgram n)} (h : CutNormalization t args) :
    (m : Nat) → (ρ : Fin n → Option (Fin (m + 1))) → (head : CutProgram (m + 1)) →
      CutNormalization head [] → SubMaskResult depth ρ head t args :=
  match h with
  | .bot oldArgs => fun _ _ _ _ =>
      ⟨[], MaskChain.Ranked.nil _, .bot _⟩
  | .top oldArgs => fun _ _ _ _ =>
      ⟨[], MaskChain.Ranked.nil _, .top _⟩
  | @CutNormalization.var k v oldArgs hs => fun m ρ head hh => by
    let rs := adaptiveSubMasks solver hs m ρ head hh
    let current := CutProgram.chain rs.chain head
    cases hv : ρ v with
    | some w =>
      refine ⟨rs.chain, rs.ranked, ?_⟩
      simpa only [CutProgram.subst, CutProgram.headSubst, hv] using
        CutNormalization.var w rs.certificates
    | none =>
      have hc : CutNormalization current [] := .project hh (CutDecoration.rootChain rs.chain head) .nil
      let answer := solver.solve m current
        (oldArgs.map (CutProgram.subst (CutProgram.headSubst ρ current))) hc rs.certificates
      refine ⟨answer.projection :: rs.chain, MaskChain.Ranked.cons answer.rank rs.ranked, ?_⟩
      have hfinal := CutNormalization.project answer.certificate
        (CutDecoration.refl (.cut answer.projection current))
        (CutDecorations.headSubst oldArgs ρ (.mask answer.projection (CutDecoration.refl current)))
      simpa only [CutProgram.subst, CutProgram.headSubst, hv, CutProgram.chain] using hfinal
  | .app hf => fun m ρ head hh => by
    let r := adaptiveSubMask solver hf m ρ head hh
    exact ⟨r.chain, r.ranked, .app r.certificate⟩
  | .lam hb => fun m ρ head hh => by
    let r := adaptiveSubMask solver hb (m + 1) (CutProgram.liftHeads ρ)
      (head.rename Fin.succ) (hh.rename (m + 2) Fin.succ)
    refine ⟨r.chain, r.ranked, ?_⟩
    change CutNormalization (.lam (CutProgram.subst _ _)) []
    rw [← CutProgram.lift_headSubst_chain]
    exact .lam r.certificate
  | .beta hb => fun m ρ head hh => by
    let r := adaptiveSubMask solver hb m ρ head hh
    refine ⟨r.chain, r.ranked, ?_⟩
    apply CutNormalization.beta
    rw [← CutProgram.subst_substZero]
    exact r.certificate
  | .kon hb => fun m ρ head hh => by
    let r := adaptiveSubMask solver hb m ρ head hh
    exact ⟨r.chain, r.ranked, .kon r.certificate⟩
  | .drop hb => fun m ρ head hh => by
    let r := adaptiveSubMask solver hb m ρ head hh
    exact ⟨r.chain, r.ranked, .drop r.certificate⟩
  | @CutNormalization.join _ f g oldArgs hf hg => fun m ρ head hh => by
    let rf := adaptiveSubMask solver hf m ρ head hh
    let current := CutProgram.chain rf.chain head
    have hc : CutNormalization current [] := .project hh (CutDecoration.rootChain rf.chain head) .nil
    let rg := adaptiveSubMask solver hg m ρ current hc
    let hd := CutDecoration.rootChain rg.chain current
    have hleft := CutNormalization.project rf.certificate
      (CutDecoration.headSubst f ρ hd) (CutDecorations.headSubst oldArgs ρ hd)
    refine ⟨rg.chain ++ rf.chain, rg.ranked.append rf.ranked, ?_⟩
    simp only [CutProgram.chain_append, CutProgram.subst]
    exact .join hleft rg.certificate
  | @CutNormalization.project _ oldTerm newTerm oldArgs newArgs hc d ds => fun m ρ head hh => by
    let r := adaptiveSubMask solver hc m ρ head hh
    let σ := CutProgram.headSubst ρ (CutProgram.chain r.chain head)
    refine ⟨r.chain, r.ranked, ?_⟩
    exact .project r.certificate (d.subst σ σ (fun i => CutDecoration.refl (σ i)))
      (ds.subst σ σ (fun i => CutDecoration.refl (σ i)))
  | .arrowApply a b hc => fun m ρ head hh => by
    let r := adaptiveSubMask solver hc m ρ head hh
    refine ⟨r.chain, r.ranked, ?_⟩
    apply CutNormalization.arrowApply a b
    simpa only [CutProgram.subst, CutProgram.subst_chain] using r.certificate
  | .ignorePartial zs hz hc hargs => fun m ρ head hh => by
    let r := adaptiveSubMask solver hc m ρ head hh
    let σ := CutProgram.headSubst ρ (CutProgram.chain r.chain head)
    have hz' : ∀ z ∈ zs.map (CutProgram.subst σ), z.isZero = true := by
      intro z hm
      obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hm
      exact CutProgram.isZero_subst z σ (hz z hmem)
    have hc' := r.certificate
    rw [CutProgram.subst_apps] at hc'
    refine ⟨r.chain, r.ranked, ?_⟩
    simpa only [CutProgram.subst, List.length_map] using
      CutNormalization.ignorePartial (zs.map (CutProgram.subst σ)) hz' hc'
        (by simpa only [List.length_map] using hargs)
  | .ignoreFull zs front hz hlen hc => fun m ρ head hh => by
    let r := adaptiveSubMask solver hc m ρ head hh
    let σ := CutProgram.headSubst ρ (CutProgram.chain r.chain head)
    have hz' : ∀ z ∈ zs.map (CutProgram.subst σ), z.isZero = true := by
      intro z hm
      obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hm
      exact CutProgram.isZero_subst z σ (hz z hmem)
    have hc' := r.certificate
    rw [CutProgram.subst_apps] at hc'
    refine ⟨r.chain, r.ranked, ?_⟩
    simpa only [CutProgram.subst, List.length_map, List.map_append] using
      CutNormalization.ignoreFull (zs.map (CutProgram.subst σ)) (front.map (CutProgram.subst σ))
        hz' (by simpa only [List.length_map] using hlen) hc'

def adaptiveSubMasks {depth n : Nat} (solver : HeadMaskSolver depth)
    {args : List (CutProgram n)} (h : CutNormalizations args) :
    (m : Nat) → (ρ : Fin n → Option (Fin (m + 1))) → (head : CutProgram (m + 1)) →
      CutNormalization head [] → SubMasksResult depth ρ head args :=
  match h with
  | .nil => fun _ _ _ _ => ⟨[], MaskChain.Ranked.nil _, .nil⟩
  | @CutNormalizations.cons k t oldArgs ht hs => fun m ρ head hh => by
    let rt := adaptiveSubMask solver ht m ρ head hh
    let current := CutProgram.chain rt.chain head
    have hc : CutNormalization current [] := .project hh (CutDecoration.rootChain rt.chain head) .nil
    let rs := adaptiveSubMasks solver hs m ρ current hc
    let hd := CutDecoration.rootChain rs.chain current
    have hfirst := CutNormalization.project rt.certificate (CutDecoration.headSubst t ρ hd) .nil
    refine ⟨rs.chain ++ rt.chain, rs.ranked.append rt.ranked, ?_⟩
    simp only [CutProgram.chain_append, List.map_cons]
    exact .cons hfirst rs.certificates

end

def SubMaskSolver.ofHead {depth : Nat} (solver : HeadMaskSolver depth) : SubMaskSolver depth :=
  ⟨adaptiveSubMask solver⟩

end Hstar
