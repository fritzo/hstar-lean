module

public import Hstar.Hereditary.CodeClosure
public import Hstar.Hereditary.CodeRepair
import Hstar.Hereditary.CodePayload
import Hstar.TopSplit
import Hstar.A.Applications

/-!
# Finite readback and closure for codes with positive payloads

For a code in which the payload type `any` occurs only positively, the
code cast of a finite Böhm tree is the code repair with both fill
variables set to TOP. The repair is code-typed and lies above the source,
which gives the upper bound by typed fixedness. For the lower bound, TOP
in the two fill places splits into a join (`app_top_top`):

* misuse at TOP and payload fills at BOT: the tagged ranked probe with the
  identity at `any` (`CodeMisuse.crepair_lower`);
* payload fills at TOP and misuse at BOT: exact pairs with TOP feeding, and
  exact-section density (`CodePayload.crepair_payload_lower`).

`codeRaw_of_readback` then gives closure, preservation of binary joins,
typed output coverage, and the classification of fixed points, for any
number of bound type variables.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open Forwarding
open CodeRepair

local notation "TOP" => (Top.top : Behavior)

variable {n : Nat}

/-- The two fill variables: index 0 fills payloads, index 1 fills misuse. -/
def fillTypes : Fin 2 → Code n := fun _ => Code.any

/-- The code repair with free fill variables. -/
def codeRepairBody (t : Code n) (b : Bohm 0) : LambdaKappa 2 :=
  crepair (b.weight + Tagged.typeSize t) b.weight fillTypes Fin.elim0 0 1 [] t b

/-- The finite code readback: both fills are TOP. -/
def codeRepair (t : Code n) (b : Bohm 0) : LambdaKappa 0 :=
  (codeRepairBody t b).subst (fun _ => fill true)

theorem codeRepair_typed (t : Code n) (b : Bohm 0) : CodeTyped Fin.elim0 (codeRepair t b) t := by
  have h := crepair_cform (b.weight + Tagged.typeSize t) b.weight fillTypes Fin.elim0 0 1
    (fun i => Fin.elim0 i) [] t b
  refine h.subst Fin.elim0 (fun _ => fill true) true true rfl rfl ?_
  intro j h0 h1
  exfalso
  match j with
  | 0 => exact h0 rfl
  | 1 => exact h1 rfl

theorem codeRepair_denote (t : Code n) (b : Bohm 0) :
    (codeRepair t b).denote Fin.elim0 = (codeRepairBody t b).denote (fun _ => TOP) := by
  rw [codeRepair, LambdaKappa.denote_subst]
  congr 1
  funext i
  rw [fill_denote]
  rfl

/-- The upper bound: the cast lies below the readback. -/
theorem codeRaw_le_codeRepair (t : Code n) (b : Bohm 0) :
    app (codeRaw t) (b.denote Fin.elim0) ≤ (codeRepair t b).denote Fin.elim0 := by
  have h := crepair_upper (b.weight + Tagged.typeSize t) b.weight fillTypes Fin.elim0 0 1 [] t b
    Fin.elim0 (fun _ => TOP) (fun i => Fin.elim0 i) rfl rfl (Or.inl rfl) le_rfl
  rw [List.map_nil, applyList] at h
  change _ ≤ (codeRepairBody t b).denote (fun _ => TOP) at h
  rw [← codeRepair_denote] at h
  exact (app_mono le_rfl h).trans_eq (codeRaw_fixes_typed (codeRepair_typed t b))

/-- The fill environment `[P, M]`. -/
def fillEnv (P M : Behavior) : Fin 2 → Behavior := Fin.cases P (fun _ => M)

/-- The misuse half of the lower bound. -/
theorem codeRepair_misuse_le (t : Code n) (ht : Code.Positive t) (b : Bohm 0) :
    (codeRepairBody t b).denote (fillEnv ⊥ TOP) ≤ app (codeRaw t) (b.denote Fin.elim0) := by
  let p : Layout := ⟨b.weight + Tagged.typeSize t, b.weight + 1⟩
  let w : Fin p.worlds := ⟨0, by simp [p]⟩
  let enc : Fin 0 → Encoded p := Fin.elim0
  have hf : Frame enc (Tagged.typeSize t) b.weight b.weight w [] :=
    Frame.start le_rfl (by simp [p]) le_rfl
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have h := (CodeMisuse.crepair_lower (b.weight + Tagged.typeSize t) b.weight fillTypes Fin.elim0
    0 1 [] t b enc (fillEnv ⊥ TOP) (Tagged.typeSize t) b.weight w hf (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) le_rfl ht rfl rfl (by omega) (Or.inl rfl) le_rfl).toProbe
  have he : (fun i => (enc i).value) = (Fin.elim0 : Fin 0 → Behavior) :=
    funext (fun i => Fin.elim0 i)
  rw [he] at h
  exact h.trans (transport_le_codeRaw t (ρ := Tagged.assign p b.weight)
    (fun i => Tagged.assign_admissible (by simp [p]) b.weight i) _)

/-- The payload half of the lower bound. -/
theorem codeRepair_payload_le (t : Code n) (ht : Code.Positive t) (b : Bohm 0) :
    (codeRepairBody t b).denote (fillEnv TOP ⊥) ≤ app (codeRaw t) (b.denote Fin.elim0) := by
  let G : Behavior := (LambdaKappa.lam (codeRepairBody t b)).denote (Fin.cases ⊥ Fin.elim0)
  have hG (P : Behavior) : app G P = (codeRepairBody t b).denote (fillEnv P ⊥) := by
    rw [LambdaKappa.denote_lam_apply]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  rw [← hG]
  apply le_of_exact_sections
  intro q hgen hq
  rw [hG]
  let N := b.weight + Tagged.typeSize t
  have h := (CodePayload.crepair_payload_lower hq N b.weight fillTypes Fin.elim0 0 1 [] t b
    Fin.elim0 (fillEnv q.2 ⊥) (Tagged.typeSize t) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    le_rfl ht rfl rfl (by simp [N]) (Or.inl rfl) le_rfl).toProbe
  exact h.trans (transport_le_codeRaw t (ρ := fun _ => CodePayload.qpair q N)
    (fun _ => (hgen.comp (lowerRaiseIter_generated N)).admissible) _)

/-- Finite readback for codes with positive payloads: the code cast of a
finite Böhm tree is its code repair. -/
theorem codeRaw_finite_eq_repair (t : Code n) (ht : Code.Positive t) (b : Bohm 0) :
    app (codeRaw t) (b.denote Fin.elim0) = (codeRepair t b).denote Fin.elim0 := by
  apply le_antisymm (codeRaw_le_codeRepair t b)
  rw [codeRepair_denote]
  let G : Behavior :=
    (LambdaKappa.lam (LambdaKappa.lam (codeRepairBody t b))).denote Fin.elim0
  have hG (M P : Behavior) : app (app G M) P = (codeRepairBody t b).denote (fillEnv P M) := by
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have htop : (fun _ : Fin 2 => TOP) = fillEnv TOP TOP := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  rw [htop, ← hG, app_top_top, hG, hG]
  exact sup_le (codeRepair_misuse_le t ht b) (codeRepair_payload_le t ht b)

theorem codeReadback (t : Code n) (ht : Code.Positive t) : CodeReadback t :=
  fun b => ⟨codeRepair t b, codeRepair_typed t b, codeRaw_finite_eq_repair t ht b⟩

/-- Closure of the code cast for every code with positive payloads, over
any number of bound type variables. -/
theorem codeRaw_isClosure (t : Code n) (ht : Code.Positive t) :
    TypeConstruction.IsClosure (codeRaw t) :=
  (codeRaw_of_readback (codeReadback t ht)).1

theorem codeRaw_preservesJoin (t : Code n) (ht : Code.Positive t) :
    PreservesJoin (codeRaw t) :=
  (codeRaw_of_readback (codeReadback t ht)).2.1

theorem codeRaw_typedCover (t : Code n) (ht : Code.Positive t) (f : Behavior) :
    CodeTypedCover t (app (codeRaw t) f) :=
  (codeRaw_of_readback (codeReadback t ht)).2.2.1 f

theorem codeRaw_fixed_iff (t : Code n) (ht : Code.Positive t) (f : Behavior) :
    app (codeRaw t) f = f ↔ CodeTypedCover t f :=
  (codeRaw_of_readback (codeReadback t ht)).2.2.2 f

/-! ## Church lists -/

/-- Church lists `(any -> a -> a) -> a -> a`. -/
def listCode : Code 1 :=
  .arrow (.arrow Code.any (.arrow (Code.var 0) (Code.var 0))) (.arrow (Code.var 0) (Code.var 0))

theorem listCode_positive : Code.Positive listCode := by
  simp [Code.Positive, Code.AnyAt, listCode]

theorem listCode_isClosure : TypeConstruction.IsClosure (codeRaw listCode) :=
  codeRaw_isClosure listCode listCode_positive

/-- `fun c n => c (fun k => k) (fun z => n)`. -/
def nestedMisuse : Bohm 0 :=
  .lam (.lam (.head 1 (.cons (.lam (.head 0 .nil)) (.cons (.lam (.head 1 .nil)) .nil))))

/-- At Church lists the nested misuse `fun z => n` is raised to TOP while
the closed payload `fun k => k` is kept. -/
theorem listCode_nestedMisuse :
    app (codeRaw listCode) (nestedMisuse.denote Fin.elim0) =
      (LambdaKappa.lam (.lam (.app (.app (.var 1) (.lam (.var 0))) .top)) :
        LambdaKappa 0).denote Fin.elim0 := by
  rw [codeRaw_finite_eq_repair listCode listCode_positive]
  congr 1
  cbv

end Hstar.Hereditary
