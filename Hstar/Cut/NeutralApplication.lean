module

public import Hstar.Cut.Normalization
public import Hstar.Cut.SubstitutionLaws
public import Mathlib.Data.List.Basic

/-!
# Appending a fresh neutral argument to a finite certificate

The adaptive rank step uses a normalizing function applied to a fresh
variable, rather than substituting its semantic normal representative.
All scope changes and the new pending argument are retained in proof data.
-/

@[expose] public section

namespace Hstar

mutual

def CutNormalization.rename {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : (m : Nat) → (ρ : Fin n → Fin m) →
      CutNormalization (t.rename ρ) (args.map (CutProgram.rename ρ)) :=
  match h with
  | .bot _ => fun _ _ => .bot _
  | .top _ => fun _ _ => .top _
  | .var v hs => fun m ρ => .var (ρ v) (CutNormalizations.rename hs m ρ)
  | .app hf => fun m ρ => .app (CutNormalization.rename hf m ρ)
  | .lam hb => fun m ρ => .lam (CutNormalization.rename hb (m + 1) (LambdaKappa.liftRen ρ))
  | .beta hb => fun m ρ => by
    have hc := CutNormalization.rename hb m ρ
    rw [CutProgram.rename_substZero] at hc
    exact .beta hc
  | .kon hb => fun m ρ => .kon (CutNormalization.rename hb m ρ)
  | .drop hb => fun m ρ => .drop (CutNormalization.rename hb m ρ)
  | .join hf hg => fun m ρ => .join (CutNormalization.rename hf m ρ) (CutNormalization.rename hg m ρ)
  | .project hc d ds => fun m ρ => .project (CutNormalization.rename hc m ρ) (d.rename ρ) (ds.rename ρ)
  | .arrowApply a b hc => fun m ρ => by
    apply CutNormalization.arrowApply a b
    simpa only [CutProgram.rename, CutProgram.rename_chain] using CutNormalization.rename hc m ρ
  | .ignorePartial zs hz hc hargs => fun m ρ => by
    have hz' : ∀ z ∈ zs.map (CutProgram.rename ρ), z.isZero = true := by
      intro z h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact (CutProgram.isZero_rename v ρ).trans (hz v hv)
    have hc' := CutNormalization.rename hc m ρ
    rw [CutProgram.rename_apps] at hc'
    simpa only [CutProgram.rename, List.length_map] using
      CutNormalization.ignorePartial (zs.map (CutProgram.rename ρ)) hz' hc'
        (by simpa only [CutProgram.rename, List.length_map] using hargs)
  | .ignoreFull zs front hz hlen hc => fun m ρ => by
    have hz' : ∀ z ∈ zs.map (CutProgram.rename ρ), z.isZero = true := by
      intro z h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact (CutProgram.isZero_rename v ρ).trans (hz v hv)
    have hc' := CutNormalization.rename hc m ρ
    rw [CutProgram.rename_apps] at hc'
    simpa only [CutProgram.rename, List.length_map, List.map_append] using
      CutNormalization.ignoreFull (zs.map (CutProgram.rename ρ)) (front.map (CutProgram.rename ρ))
        hz' (by simpa only [CutProgram.rename, List.length_map] using hlen) hc'

def CutNormalizations.rename {n : Nat} {args : List (CutProgram n)} (h : CutNormalizations args) :
    (m : Nat) → (ρ : Fin n → Fin m) → CutNormalizations (args.map (CutProgram.rename ρ)) :=
  match h with
  | .nil => fun _ _ => .nil
  | .cons h hs => fun m ρ => .cons (CutNormalization.rename h m ρ) (CutNormalizations.rename hs m ρ)

end

def CutNormalizations.snocVar {n : Nat} {args : List (CutProgram n)} (h : CutNormalizations args)
    (v : Fin n) : CutNormalizations (args ++ [.var v]) :=
  match h with
  | .nil => .cons (.var v .nil) .nil
  | .cons h hs => .cons h (CutNormalizations.snocVar hs v)

def CutNormalization.applyVar {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : (m : Nat) → (ρ : Fin n → Fin m) → (v : Fin m) →
      CutNormalization (t.rename ρ) (args.map (CutProgram.rename ρ) ++ [.var v]) :=
  match h with
  | .bot _ => fun _ _ _ => .bot _
  | .top _ => fun _ _ _ => .top _
  | .var w hs => fun m ρ v => .var (ρ w) ((CutNormalizations.rename hs m ρ).snocVar v)
  | .app hf => fun m ρ v => .app (CutNormalization.applyVar hf m ρ v)
  | @CutNormalization.lam k body hb => fun m ρ v => by
    have he : (body.rename (LambdaKappa.liftRen ρ)).substZero (.var v) =
        body.rename (Fin.cases v ρ) := by
      rw [CutProgram.substZero_var, CutProgram.rename_comp]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    apply CutNormalization.beta
    rw [he]
    exact CutNormalization.rename hb m (Fin.cases v ρ)
  | .beta hb => fun m ρ v => by
    have hc := CutNormalization.applyVar hb m ρ v
    rw [CutProgram.rename_substZero] at hc
    exact .beta hc
  | .kon hb => fun m ρ _ => .drop (CutNormalization.rename hb m ρ)
  | .drop hb => fun m ρ v => .drop (CutNormalization.applyVar hb m ρ v)
  | .join hf hg => fun m ρ v =>
      .join (CutNormalization.applyVar hf m ρ v) (CutNormalization.applyVar hg m ρ v)
  | .project hc d ds => fun m ρ v =>
      .project (CutNormalization.applyVar hc m ρ v) (d.rename ρ)
        ((ds.rename ρ).append (.cons (.var v) .nil))
  | .arrowApply a b hc => fun m ρ v => by
    apply CutNormalization.arrowApply a b
    have hh := CutNormalization.applyVar hc m ρ v
    simp only [CutProgram.rename, CutProgram.rename_chain] at hh ⊢
    exact hh
  | .ignorePartial zs hz hc hargs => fun m ρ v => by
    have hz' : ∀ z ∈ zs.map (CutProgram.rename ρ), z.isZero = true := by
      intro z h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact (CutProgram.isZero_rename w ρ).trans (hz w hw)
    by_cases hs : (args.map (CutProgram.rename ρ) ++ [CutProgram.var v]).length ≤ zs.length
    · have hc' := CutNormalization.rename hc m ρ
      rw [CutProgram.rename_apps] at hc'
      simpa only [CutProgram.rename, List.length_map] using
        CutNormalization.ignorePartial (zs.map (CutProgram.rename ρ)) hz' hc'
          (by simpa only [CutProgram.rename, List.length_map] using hs)
    · have he : args.length = zs.length := by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hs
        omega
      have hc' := CutNormalization.applyVar hc m ρ v
      rw [CutProgram.rename_apps] at hc'
      simpa only [CutProgram.rename, List.length_map, List.map_nil, List.nil_append] using
        CutNormalization.ignoreFull (zs.map (CutProgram.rename ρ)) (args.map (CutProgram.rename ρ))
          hz' (by simpa only [CutProgram.rename, List.length_map] using he) hc'
  | .ignoreFull zs front hz hlen hc => fun m ρ v => by
    have hz' : ∀ z ∈ zs.map (CutProgram.rename ρ), z.isZero = true := by
      intro z h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact (CutProgram.isZero_rename w ρ).trans (hz w hw)
    have hc' := CutNormalization.applyVar hc m ρ v
    rw [CutProgram.rename_apps] at hc'
    simpa only [CutProgram.rename, List.length_map, List.map_append, List.append_assoc] using
      CutNormalization.ignoreFull (zs.map (CutProgram.rename ρ)) (front.map (CutProgram.rename ρ))
        hz' (by simpa only [CutProgram.rename, List.length_map] using hlen) hc'

def CutNormalization.apps {n : Nat} (xs : List (CutProgram n))
    {f : CutProgram n} {rest : List (CutProgram n)} (h : CutNormalization f (xs ++ rest)) :
    CutNormalization (f.apps xs) rest :=
  match xs with
  | [] => h
  | x :: xs => CutNormalization.apps xs (f := .app f x) (.app h)

/-- The new argument is a syntactic BOT cut of a neutral variable. It has
BOT denotation and remains a zero program after every substitution. -/
def CutNormalization.appendZero {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) (v : Fin n) :
    CutNormalization t (args ++ [.cut .bot (.var v)]) := by
  have hv := h.applyVar n id v
  have he : args.map (CutProgram.rename id) = args := by
    have hf : (CutProgram.rename id : CutProgram n → CutProgram n) = id :=
      funext CutProgram.rename_id
    rw [hf, List.map_id]
  rw [CutProgram.rename_id, he] at hv
  exact .project hv (CutDecoration.refl t)
    ((CutDecorations.refl args).append (.cons (.mask .bot (.var v)) .nil))

def CutNormalization.appendZeros {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) (v : Fin n) : (count : Nat) →
      CutNormalization t (args ++ List.replicate count (.cut .bot (.var v)))
  | 0 => by simpa only [List.replicate_zero, List.append_nil] using h
  | count + 1 => by
    have hc := (CutNormalization.appendZeros h v count).appendZero v
    simpa only [List.replicate_add, List.replicate_one, List.append_assoc] using hc

end Hstar
