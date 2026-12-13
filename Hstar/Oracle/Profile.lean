module

public import Hstar.Oracle.Residual
import Hstar.Oracle.CompletedLimits

/-! # Coanalytic upper bound for semantic induction -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Arithmetical (asSet)

namespace Profile

def val (n : ℕ) : Behavior := Algebra.denote (decodeSyntax n)

theorem val_encode (t : Term) : val (encodeTerm t) = Algebra.denote t := by
  rw [val, decode_encodeSyntax]

theorem onto (b : Behavior) : ∃ n, val n = b :=
  ⟨encodeTerm (termOf b), by rw [val_encode, denote_termOf]⟩

theorem val_app (m n : ℕ) : val (appIndex m n) = Behavior.app (val m) (val n) := by
  have h : appIndex m n = encodeTerm (.app (decodeSyntax m) (decodeSyntax n)) := by
    rw [encodeTerm, encode_decodeSyntax, encode_decodeSyntax]
    rfl
  rw [h, val_encode]
  rfl

def stack (a : List ℕ) := a.map fun n => Code.ofTerm (decodeSyntax n)

def hit (m : ℕ) (a : List ℕ) := ∃ e, Found (applyListIndex m a) e

theorem hit_iff (m : ℕ) (a : List ℕ) : hit m a ↔ stack a ∈ (val m).traces := by
  have h := applyListIndex_encode (decodeSyntax m) (a.map decodeSyntax)
  simp only [List.map_map, Function.comp_def, encode_decodeSyntax, List.map_id_fun', id_eq] at h
  rw [hit, h, ← converges_iff_found, ← trace_denote_foldl]
  simp only [val, stack, List.map_map, Function.comp_def]

private theorem replace (b : Behavior) (args : List Code) :
    stack (args.map fun c => encodeTerm (termOf (Behavior.ofCode c))) ∈ b.traces ↔
      args ∈ b.traces := by
  induction args generalizing b with
  | nil => rfl
  | cons c cs ih =>
    simp only [stack, List.map_cons, decode_encodeSyntax, ← Behavior.mem_traces_app,
      ← Behavior.denote_eq, denote_termOf]
    exact ih _

theorem below_iff (b : Behavior) (x : Completion) :
    embed b ≤ x ↔ ∀ a, stack a ∈ b.traces → stack a ∈ x.carrier := by
  refine ⟨fun h _ ha => h ha, fun h args ha => ?_⟩
  obtain ⟨c, hc, hx⟩ := x.covered (h _ ((replace b args).mpr ha))
  exact hx ((replace c args).mp hc)

/-- Take the greatest union of pure profiles contained in arbitrary raw data. -/
def fits (R : Set ℕ) (m : ℕ) := ∀ a, hit m a → Encodable.encode a ∈ R

def realize (R : Set ℕ) := ⨆ m, ⨆ (_ : fits R m), embed (val m)

theorem fits_iff (R : Set ℕ) (m : ℕ) : fits R m ↔ embed (val m) ≤ realize R := by
  refine ⟨fun h => le_iSup_of_le m (le_iSup_of_le h le_rfl), fun h a ha => ?_⟩
  obtain ⟨i, hi⟩ := (mem_iSup _ _).mp (h ((hit_iff _ _).mp ha))
  obtain ⟨hf, hh⟩ := (mem_iSup _ _).mp hi
  exact hf a ((hit_iff _ _).mpr hh)

theorem realize_onto (x : Completion) : ∃ R, realize R = x := by
  let R := {n | ∃ a, Encodable.encode a = n ∧ stack a ∈ x.carrier}
  have he (m : ℕ) : fits R m ↔ embed (val m) ≤ x := by
    rw [below_iff]
    constructor
    · intro h a ha
      obtain ⟨b, hb, ht⟩ := h a ((hit_iff _ _).mpr ha)
      rwa [Encodable.encode_injective hb] at ht
    · exact fun h a ha => ⟨a, rfl, h a ((hit_iff _ _).mp ha)⟩
  refine ⟨R, le_antisymm (iSup_le fun m => iSup_le (he m).mp) ?_⟩
  refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
  obtain ⟨m, hm⟩ := onto b.val
  rw [← hm, ← fits_iff, he, hm]
  exact b.property

def sees (R : Set ℕ) (m : ℕ) (a : List ℕ) :=
  ∃ i, fits R i ∧ hit (appIndex m i) a

theorem sees_iff (R : Set ℕ) (m : ℕ) (a : List ℕ) :
    sees R m a ↔ stack a ∈ (app (embed (val m)) (realize R)).carrier := by
  constructor
  · rintro ⟨i, hi, ht⟩
    rw [hit_iff, val_app] at ht
    exact embed_app_le le_rfl ((fits_iff _ _).mp hi) ht
  · rw [app_right, mem_iSup]
    rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := onto b.val
    refine ⟨i, (fits_iff _ _).mpr (by rw [hi]; exact b.property), ?_⟩
    rw [hit_iff, val_app, hi]
    exact hb

def closed (f g : ℕ) (R : Set ℕ) :=
  ∀ i, (∀ a, hit (appIndex f i) a → sees R g a) → fits R i

theorem closed_iff (f g : ℕ) (R : Set ℕ) :
    closed f g R ↔ ∀ y, app (embed (val f)) y ≤ app (embed (val g)) (realize R) →
      y ≤ realize R := by
  simp only [closed, hit_iff, val_app, sees_iff, fits_iff, ← below_iff]
  constructor
  · intro h y hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    obtain ⟨i, hi⟩ := onto b.val
    rw [← hi]
    exact h i ((embed_app_le le_rfl (hi ▸ b.property)).trans hy)
  · intro h i hi
    exact h _ (by rw [app_embed]; exact hi)

variable {α : Type} [Primcodable α]

theorem hit_arith {m : α → ℕ} {a : α → List ℕ} (hm : Primrec m) (ha : Primrec a) :
    Arithmetical fun _ x => hit (m x) (a x) :=
  convergence_arith (primrec_applyListIndex.comp hm ha)

theorem fits_arith {m : α → ℕ} (hm : Primrec m) :
    Arithmetical fun r x => fits (asSet r) (m x) :=
  ((hit_arith (hm.comp Primrec.fst) Primrec.snd).imp
    (Arithmetical.query (Primrec.encode.comp Primrec.snd))).all

theorem sees_arith {m : α → ℕ} {a : α → List ℕ} (hm : Primrec m) (ha : Primrec a) :
    Arithmetical fun r x => sees (asSet r) (m x) (a x) :=
  ((fits_arith Primrec.snd).conj (hit_arith
    (primrec_appIndex.comp (hm.comp Primrec.fst) Primrec.snd) (ha.comp Primrec.fst))).ex

theorem closed_arith (f g : ℕ) :
    Arithmetical fun r (_ : ℕ) => closed f g (asSet r) :=
  (((hit_arith (primrec_appIndex.comp (Primrec.const f) (Primrec.snd.comp Primrec.fst))
    Primrec.snd).imp (sees_arith (Primrec.const g) Primrec.snd)).all.imp
    (fits_arith Primrec.snd)).all

theorem mem_iff (f g m : ℕ) (a : List ℕ) :
    stack a ∈ (app (embed (val m)) (covariantSup (embed (val f)) (embed (val g)))).carrier ↔
      ∀ R, closed f g R → sees R m a := by
  constructor
  · intro h R hr
    have hl : covariantSup (embed (val f)) (embed (val g)) ≤ realize R :=
      sInf_le ((closed_iff _ _ _).mp hr)
    exact (sees_iff _ _ _).mpr (app_mono le_rfl hl h)
  · intro h
    obtain ⟨R, he⟩ := realize_onto (covariantSup (embed (val f)) (embed (val g)))
    rw [← he, ← sees_iff]
    apply h
    rw [closed_iff, he]
    exact fun _ => covariantSup_closed

end Profile

open Profile

/-- All finite experiments on the same inductively generated constant.
The tested program may duplicate its oracle argument. -/
theorem covariantSup_coanalytic (f g : Behavior) {m : ℕ → Term}
    (hm : Primrec fun n => encodeTerm (m n)) {a : ℕ → List Term}
    (ha : Primrec fun n => (a n).map encodeTerm) :
    Coanalytic fun n => (a n).map Code.ofTerm ∈
      (app (embed (Algebra.denote (m n))) (covariantSup (embed f) (embed g))).carrier := by
  obtain ⟨i, rfl⟩ := onto f
  obtain ⟨j, rfl⟩ := onto g
  apply (((closed_arith i j).imp (sees_arith hm ha)).allSequences).congr
  intro n
  refine (forall_asSet_iff (p := fun R => closed i j R →
    sees R (encodeTerm (m n)) ((a n).map encodeTerm))).trans ?_
  exact (mem_iff i j (encodeTerm (m n)) ((a n).map encodeTerm)).symm.trans (by
    simp only [stack, List.map_map, Function.comp_def, decode_encodeSyntax, val_encode])

open Classical in
def Decides (w : Completion) (t : Term) (p : ℕ → Prop) : Prop :=
  ∀ n, app (embed (Algebra.denote (.app t (numTerm n)))) w =
    embed (if p n then Algebra.denote .k else Behavior.falseSelector)

theorem Decides.hyper {f g : Behavior} {t : Term} {p : ℕ → Prop}
    (h : Decides (covariantSup (embed f) (embed g)) t p) : Hyperarithmetical p := by
  classical
  have ht : Primrec fun n => encodeTerm (.app t (numTerm n)) :=
    primrec_appIndex.comp (Primrec.const _) primrec_encodeNum
  have obs (xs : List Term) := covariantSup_coanalytic f g ht (a := fun _ => xs) (Primrec.const _)
  let top := termOf (Top.top : Behavior)
  let bot := termOf (⊥ : Behavior)
  exact ⟨(obs [top, bot]).congr fun n => by rw [h n]; exact (selector_trace (p n)).1,
    (obs [bot, top]).congr fun n => by rw [h n]; exact (selector_trace (p n)).2⟩

end Hstar.Observation.Completion
