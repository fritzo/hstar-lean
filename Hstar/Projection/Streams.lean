module

public import Hstar.Projection.Translation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Pair-stream encodings for vectors and lists

Bare `PAIR` streams avoid the per-cell `K` wrapper of Scott lists and
make valid vector lookup literal application `v i`. Termination by `BOT`
or `TOP` cannot support general list operations (`append`, `length`) by
Scott monotonicity, whereas termination by `F = K I` separates empty from
nonempty streams in both order directions and supports full list folds,
`Vector` indexing, and trace-induction replays in the existing 17 rules.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work TraceTest
open DataTerms (value value_app value_comp)
open Cut (numeral)
open ScottData (vk vi vb vc)
open scoped Algebra
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "B" => Term.b
local notation "C" => Term.c
local notation "K" => Term.k
local notation "F" => (K ▹ I)
local notation "P" => Term.pair
local notation "R" => Term.inr
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

namespace Streams

/-! ## Pair-stream encoding and direct numeral indexing -/

def encode (nil : Completion) : List Completion → Completion
  | [] => nil
  | a :: l => pair a (encode nil l)

theorem read_get (nil : Completion) (xs : List Completion) (i : ℕ) (h : i < xs.length) :
    encode nil xs •ₐ numeral i = xs[i] := by
  induction xs generalizing i with
  | nil => cases h
  | cons a xs ih =>
    rw [encode,Horn.pair_at]
    cases i with
    | zero => exact vk _ _
    | succ i =>
      rw [select_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

theorem encode_vec_get (nil : Completion) {α : Type*} (a : α → Completion) {n : ℕ}
    (xs : Vector α n) (i : Fin n) :
    encode nil (xs.toList.map a) •ₐ numeral i.val = a (xs.get i) := by
  have h : i.val < (xs.toList.map a).length := by simp
  rw [read_get nil _ i.val h,List.getElem_map,Vector.getElem_toList]
  rfl

/-! ## Monotonicity obstructions for `BOT`- and `TOP`-terminated lists -/

private theorem value_top : value Term.top = embed (Top.top : Behavior) :=
  congrArg embed Behavior.denote_top

private theorem bot_ne_top_le (h : value Term.top ≤ embed ⊥) : False :=
  Behavior.bot_ne_top (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp (value_top ▸ h)))

private theorem not_f_le_k : ¬ value F ≤ value K := by
  intro h
  have h1 := app_mono (app_mono h (le_rfl : value .bottom ≤ value .bottom))
    (le_rfl : value Term.top ≤ value Term.top)
  rw [vk,value_app,vk,vi,DataTerms.value_bot] at h1
  exact bot_ne_top_le h1

private theorem not_zero_le_one : ¬ numeral 0 ≤ numeral 1 := by
  intro h
  have h1 := app_mono (app_mono h (le_rfl : value Term.top ≤ value Term.top))
    (le_rfl : value .bottom ≤ value .bottom)
  rw [show numeral 0 = value K from rfl,vk,select_succ,DataTerms.value_bot,bot_apply] at h1
  exact bot_ne_top_le h1

private theorem not_one_le_zero : ¬ numeral 1 ≤ numeral 0 := by
  intro h
  have h1 := app_mono (app_mono h (le_rfl : value .bottom ≤ value .bottom))
    (le_rfl : value (K ▹ Term.top) ≤ value (K ▹ Term.top))
  rw [show numeral 0 = value K from rfl,vk,select_succ,value_app,vk,DataTerms.value_bot] at h1
  exact bot_ne_top_le h1

theorem bot_stream_no_append :
    ¬ ∃ appFn : Completion,
      (∀ ys, appFn •ₐ encode (value .bottom) [] •ₐ ys = ys) ∧
      (∀ a t ys, appFn •ₐ encode (value .bottom) (a :: t) •ₐ ys =
        pair a (appFn •ₐ encode (value .bottom) t •ₐ ys)) := by
  rintro ⟨appFn,h0,h1⟩
  have hle : encode (value .bottom) [] ≤ encode (value .bottom) [value K] := by
    rw [encode,DataTerms.value_bot]
    exact embed_bot_le _
  let ys := encode (value .bottom) [value F]
  have hstep := app_mono (app_mono (le_rfl : appFn ≤ appFn) hle) (le_rfl : ys ≤ ys)
  rw [h0 ys,h1 (value K) [] ys,h0 ys] at hstep
  have hhd := app_mono hstep (le_rfl : value K ≤ value K)
  simp only [ys,encode,Horn.pair_at,vk] at hhd
  exact not_f_le_k hhd

theorem bot_stream_no_length :
    ¬ ∃ len : Completion,
      len •ₐ encode (value .bottom) [] = numeral 0 ∧
      (∀ a, len •ₐ encode (value .bottom) [a] = numeral 1) := by
  rintro ⟨len,h0,h1⟩
  have hle : encode (value .bottom) [] ≤ encode (value .bottom) [value K] := by
    rw [encode,DataTerms.value_bot]
    exact embed_bot_le _
  have hstep := app_mono (le_rfl : len ≤ len) hle
  rw [h0,h1 (value K)] at hstep
  exact not_zero_le_one hstep

theorem top_stream_no_length :
    ¬ ∃ len : Completion,
      len •ₐ encode (value Term.top) [] = numeral 0 ∧
      (∀ a, len •ₐ encode (value Term.top) [a] = numeral 1) := by
  rintro ⟨len,h0,h1⟩
  have hle : encode (value Term.top) [value K] ≤ encode (value Term.top) [] := by
    rw [encode,value_top]
    exact (iSup_embed_below _).ge.trans (iSup_le fun _ => (embed_le_iff _ _).mpr _root_.le_top)
  have hstep := app_mono (le_rfl : len ≤ len) hle
  rw [h1 (value K),h0] at hstep
  exact not_one_le_zero hstep

/-! ## `BOT`-terminated `PAIR` streams for vectors -/

/-- Minimal `PAIR`-stream map: `Y ((C I) ∘ (C B (PAIR ∘ f)) ∘ (C B))`. -/
def botMap (f : Term) : Term :=
  Term.leastFixedPoint ▹ ((C ▹ I) ◆ (C ▹ B ▹ (P ◆ f)) ◆ (C ▹ B))

def botStreams : Term := observe P .bottom
def overBotStreams : Domain := Domain.bind P .bottom .result

theorem botMap_unroll (f : Term) (xs : Audit.Open) :
    v(botMap f) ⬝ xs = xs ⬝ (v(B) ⬝ (v(C) ⬝ v(B) ⬝ v(botMap f)) ⬝ (v(B) ⬝ v(P) ⬝ v(f))) := by
  unfold botMap
  conv_lhs => rw [Audit.act,Audit.unfold_fixed]
  simp only [Audit.act,Audit.compose,Algebra.c_apply,Algebra.identity_apply]
  rfl

theorem botMap_nil (f : Term) : v(botMap f) ⬝ v(.bottom) = v(.bottom) := by
  rw [botMap_unroll,Audit.open_base.bot]

theorem botMap_cons (f : Term) (a t : Audit.Open) :
    v(botMap f) ⬝ (v(P) ⬝ a ⬝ t) = v(P) ⬝ (v(f) ⬝ a) ⬝ (v(botMap f) ⬝ t) := by
  rw [botMap_unroll,Algebra.pair_apply]
  simp only [Algebra.b_apply,Algebra.c_apply]

theorem read_botMap_unroll (f : Term) (xs : Completion) :
    value (botMap f) •ₐ xs =
      xs •ₐ (comp (value (C ▹ B) •ₐ value (botMap f)) (comp (value P) (value f))) := by
  have k : value (botMap f) =
      value ((C ▹ I) ◆ (C ▹ B ▹ (P ◆ f)) ◆ (C ▹ B)) •ₐ value (botMap f) := by
    rw [botMap,value_app]
    exact UniqueFix.unfold _
  conv_lhs => rw [k]
  simp only [value_comp,value_app,comp_apply,vc,vi]
  rfl

theorem read_botMap (f : Term) (xs : List Completion) :
    value (botMap f) •ₐ encode (value .bottom) xs =
      encode (value .bottom) (xs.map (app (value f))) := by
  induction xs with
  | nil =>
    rw [encode,read_botMap_unroll,DataTerms.value_bot,bot_apply]
    rfl
  | cons a t ih =>
    rw [encode,read_botMap_unroll,Horn.pair_at,comp_apply,comp_apply,value_app,vc,vb,ih]
    rfl

theorem read_bot_vec_get_map (f : Term) {α : Type*} (a : α → Completion) {n : ℕ}
    (xs : Vector α n) (i : Fin n) :
    (value (botMap f) •ₐ encode (value .bottom) (xs.toList.map a)) •ₐ numeral i.val =
      value f •ₐ (encode (value .bottom) (xs.toList.map a) •ₐ numeral i.val) := by
  have h : i.val < (xs.toList.map a).length := by simp
  rw [read_botMap,read_get _ _ i.val (by simp),List.getElem_map,read_get _ _ i.val h]

theorem botStreams_iff (f g : Completion) :
    value botStreams •ₐ f = value botStreams •ₐ g ↔
      ∀ xs, f •ₐ encode (value .bottom) xs = g •ₐ encode (value .bottom) xs := by
  have aux (xs ys : List Completion) :
      run (value P) (encode (value .bottom) ys) xs =
        encode (value .bottom) (xs.reverse ++ ys) := by
    induction xs generalizing ys with
    | nil => rfl
    | cons a xs ih =>
      rw [run,List.reverse_cons,List.append_assoc]
      exact ih (a :: ys)
  rw [botStreams,observe_value,test_eq]
  have k (l : List Completion) :
      run (value P) (value .bottom) l = encode (value .bottom) l.reverse := by
    simpa only [List.append_nil,encode] using aux l []
  simp only [k]
  exact ⟨fun h xs => by simpa only [List.reverse_reverse] using h xs.reverse,fun h l => h _⟩

def botMapComp (f g : Term) :
    Eqn (botStreams ▹ (botMap g ◆ botMap f)) (botStreams ▹ botMap (g ◆ f)) := by
  apply inductionStep (e := P ◆ (g ◆ f))
  · apply compute
    rw [Audit.act,Audit.act,Audit.compose,botMap_nil,botMap_nil,botMap_nil]
  · apply compute
    apply Audit.open_base.ext
    intro a
    apply Audit.open_base.ext
    intro t
    rw [change,after]
    simp only [Audit.compose,botMap_cons]
  apply compute
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro t
  rw [change,after]
  simp only [Audit.compose,botMap_cons]

def botMapQuery (f g : Term) : Query :=
  ⟨overBotStreams,botMap g ◆ botMap f,botMap (g ◆ f)⟩

theorem botMap_replay (f g : Term) : Proves theory (truth (botMapQuery f g).project) :=
  (botMapQuery f g).trace (botMapComp f g) |>.proves

theorem botMap_meaning (f g : Term) :
    Valid (value (botMapQuery f g).project) ↔
      ∀ xs, value (botMap g) •ₐ (value (botMap f) •ₐ encode (value .bottom) xs) =
        value (botMap (g ◆ f)) •ₐ encode (value .bottom) xs := by
  change Valid (value (Flat.Spell.atom (botStreams ▹ (botMap g ◆ botMap f))
    (botStreams ▹ botMap (g ◆ f)))) ↔ _
  rw [← validity,valid_atom,value_app,value_app,botStreams_iff]
  simp only [value_comp,comp_apply]

/-! ## Dependent observation at a position of a vector -/

section
variable {α β γ : Type*} {a : α → Completion} {b : β → Completion} {c : γ → Completion}
  {f : α → β} {g : β → γ}

def inputs (a : α → Completion) : Inputs (Position α) where
  domain := overBotStreams
  supply x u := u •ₐ encode (value .bottom) (x.2.1.toList.map a) •ₐ numeral x.2.2.val
  respect u v h x := congrArg (app · (numeral x.2.2.val))
    ((botStreams_iff u v).mp ((Domain.exact overBotStreams u v).mpr h) _)

theorem mapped (p : Realizer a b f) {n : ℕ} (xs : Vector α n) :
    value (botMap p.term) •ₐ encode (value .bottom) (xs.toList.map a) =
      encode (value .bottom) ((xs.map f).toList.map b) := by
  rw [read_botMap,Vector.toList_map,List.map_map,List.map_map]
  exact congrArg (fun t => encode (value .bottom) (xs.toList.map t)) (funext p.run)

/-- The mapped vector itself answers every in-bounds index. -/
def index (p : Realizer a b f) :
    Operation (inputs a) b (fun x => f (x.2.1.get x.2.2)) where
  term := botMap p.term
  run x := by
    change value (botMap p.term) •ₐ _ •ₐ _ = _
    rw [read_bot_vec_get_map p.term a x.2.1 x.2.2,encode_vec_get,p.run]

def afterMap (p : Realizer a b f) (q : Realizer b c g) :
    Operation (inputs a) c (fun x => g ((x.2.1.map f).get x.2.2)) where
  term := botMap q.term ◆ botMap p.term
  run x := by
    change value (botMap q.term ◆ botMap p.term) •ₐ _ •ₐ _ = _
    rw [value_comp,comp_apply,mapped p]
    exact (index q).run ⟨x.1,x.2.1.map f,x.2.2⟩

theorem position_result (p : Realizer a b f) (q : Realizer b c g) (hc : Function.Injective c)
    {n : ℕ} (xs : Vector α n) (i : Fin n) : g ((xs.map f).get i) = g (f (xs.get i)) :=
  (afterMap p q).conclude (index (q.comp p)) hc (botMap_replay p.term q.term) ⟨n,xs,i⟩

theorem vector_result (p : Realizer a b f) (hb : Function.Injective b)
    {n : ℕ} (xs : Vector α n) (i : Fin n) : (xs.map f).get i = f (xs.get i) :=
  position_result p (.id b) hb xs i

end

/-! ## `F`-terminated `PAIR` streams for general lists and vectors -/

theorem fStream_separated (a t : Completion) :
    ¬ value F ≤ pair a t ∧ ¬ pair a t ≤ value F := by
  constructor
  · intro h
    have h1 := app_mono (app_mono h (le_rfl : value (K ▹ (K ▹ (K ▹ Term.bottom))) ≤ _))
      (le_rfl : value Term.top ≤ _)
    simp only [value_app,vk,vi,Horn.pair_at,DataTerms.value_bot] at h1
    exact bot_ne_top_le h1
  · intro h
    have h1 := app_mono (app_mono h (le_rfl : value (K ▹ (K ▹ (K ▹ Term.top))) ≤ _))
      (le_rfl : value .bottom ≤ _)
    simp only [value_app,vk,vi,Horn.pair_at,DataTerms.value_bot] at h1
    exact bot_ne_top_le h1

/-- Fold on `F`-terminated `PAIR` streams:
`fFold z op F = z` and `fFold z op (PAIR a t) = op a (fFold z op t)`. -/
def fFold (z op : Term) : Term :=
  Term.leastFixedPoint ▹
    ((C ▹ C ▹ z) ◆ (C ▹ I) ◆ (C ▹ B ▹ ((B ▹ K) ◆ op)) ◆ (C ▹ B))

def fMap (f : Term) : Term := fFold F (P ◆ f)
def fLookup (f : Term) : Term := fFold .bottom (P ◆ f)
def fAppend (ys : Term) : Term := fFold ys P
def fLength : Term := fFold K (K ▹ R)
def fIsEmpty : Term := C ▹ (C ▹ I ▹ (K ▹ (K ▹ (K ▹ F)))) ▹ K
def fStreams : Term := observe P F
def overFStreams : Domain := Domain.bind P F .result

theorem fFold_unroll (z op : Term) (xs : Audit.Open) :
    v(fFold z op) ⬝ xs =
      xs ⬝ (v(B) ⬝ (v(C) ⬝ v(B) ⬝ v(fFold z op)) ⬝ (v(B) ⬝ (v(B) ⬝ v(K)) ⬝ v(op))) ⬝ v(z) := by
  unfold fFold
  conv_lhs => rw [Audit.act,Audit.unfold_fixed]
  simp only [Audit.act,Audit.compose,Algebra.c_apply,Algebra.identity_apply]
  rfl

theorem fFold_nil (z op : Term) : v(fFold z op) ⬝ v(F) = v(z) := by
  rw [fFold_unroll,Audit.act,Algebra.k_apply,Algebra.identity_apply]

theorem fFold_cons (z op : Term) (a t : Audit.Open) :
    v(fFold z op) ⬝ (v(P) ⬝ a ⬝ t) = v(op) ⬝ a ⬝ (v(fFold z op) ⬝ t) := by
  rw [fFold_unroll,Algebra.pair_apply]
  simp only [Algebra.b_apply,Algebra.c_apply,Algebra.k_apply]

theorem read_fFold_unroll (z op : Term) (xs : Completion) :
    value (fFold z op) •ₐ xs =
      xs •ₐ (comp (value (C ▹ B) •ₐ value (fFold z op))
        (comp (value (B ▹ K)) (value op))) •ₐ value z := by
  have k : value (fFold z op) =
      value ((C ▹ C ▹ z) ◆ (C ▹ I) ◆ (C ▹ B ▹ ((B ▹ K) ◆ op)) ◆ (C ▹ B)) •ₐ
        value (fFold z op) := by
    rw [fFold,value_app]
    exact UniqueFix.unfold _
  conv_lhs => rw [k]
  simp only [value_comp,value_app,comp_apply,vc,vi]
  rfl

theorem read_fFold_nil (z op : Term) : value (fFold z op) •ₐ value F = value z := by
  rw [read_fFold_unroll,value_app,vk,vi]

theorem read_fFold_cons (z op : Term) (a t : Completion) :
    value (fFold z op) •ₐ pair a t = value op •ₐ a •ₐ (value (fFold z op) •ₐ t) := by
  rw [read_fFold_unroll,Horn.pair_at,comp_apply,comp_apply,value_app,value_app,vc,vb,vb,vk]

theorem read_fMap (f : Term) (xs : List Completion) :
    value (fMap f) •ₐ encode (value F) xs =
      encode (value F) (xs.map (app (value f))) := by
  induction xs with
  | nil => rw [fMap,encode,read_fFold_nil]; rfl
  | cons a t ih =>
    rw [fMap,encode,read_fFold_cons,value_comp,comp_apply,← fMap,ih]
    rfl

theorem read_fLookup (f : Term) (xs : List Completion) (i : ℕ) (h : i < xs.length) :
    value (fLookup f) •ₐ encode (value F) xs •ₐ numeral i = value f •ₐ xs[i] := by
  induction xs generalizing i with
  | nil => cases h
  | cons a t ih =>
    rw [fLookup,encode,read_fFold_cons,value_comp,comp_apply,← fLookup]
    change pair _ _ •ₐ _ = _
    rw [Horn.pair_at]
    cases i with
    | zero => exact vk _ _
    | succ i =>
      rw [select_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

theorem read_fAppend (ys : Term) (xs : List Completion) (zs : List Completion)
    (hy : value ys = encode (value F) zs) :
    value (fAppend ys) •ₐ encode (value F) xs = encode (value F) (xs ++ zs) := by
  induction xs with
  | nil => rw [fAppend,encode,read_fFold_nil,hy]; rfl
  | cons a t ih =>
    rw [fAppend,encode,read_fFold_cons,← fAppend,ih]
    rfl

theorem read_fLength (xs : List Completion) :
    value fLength •ₐ encode (value F) xs = numeral xs.length := by
  induction xs with
  | nil => rw [fLength,encode,read_fFold_nil]; rfl
  | cons a t ih =>
    rw [fLength,encode,read_fFold_cons,value_app,vk,← fLength,ih,succ_at,List.length_cons]

theorem read_fIsEmpty_nil : value fIsEmpty •ₐ encode (value F) [] = value K := by
  rw [fIsEmpty,encode,value_app,value_app,vc,value_app,value_app,vc,vi,value_app,vk,vi]

theorem read_fIsEmpty_cons (a : Completion) (t : List Completion) :
    value fIsEmpty •ₐ encode (value F) (a :: t) = value F := by
  rw [fIsEmpty,encode,value_app,value_app,vc,value_app,value_app,vc,vi,Horn.pair_at,
    value_app,vk,value_app,vk,value_app,vk]

theorem fStreams_iff (f g : Completion) :
    value fStreams •ₐ f = value fStreams •ₐ g ↔
      ∀ xs, f •ₐ encode (value F) xs = g •ₐ encode (value F) xs := by
  have aux (xs ys : List Completion) :
      run (value P) (encode (value F) ys) xs =
        encode (value F) (xs.reverse ++ ys) := by
    induction xs generalizing ys with
    | nil => rfl
    | cons a xs ih =>
      rw [run,List.reverse_cons,List.append_assoc]
      exact ih (a :: ys)
  rw [fStreams,observe_value,test_eq]
  have k (l : List Completion) :
      run (value P) (value F) l = encode (value F) l.reverse := by
    simpa only [List.append_nil,encode] using aux l []
  simp only [k]
  exact ⟨fun h xs => by simpa only [List.reverse_reverse] using h xs.reverse,fun h l => h _⟩

def fFoldFusion (z op f : Term) :
    Eqn (fStreams ▹ (fFold z op ◆ fMap f)) (fStreams ▹ fFold z (op ◆ f)) := by
  apply inductionStep (e := op ◆ f)
  · apply compute
    rw [Audit.act,Audit.compose,fMap,fFold_nil,fFold_nil,Audit.act,fFold_nil]
  · apply compute
    apply Audit.open_base.ext
    intro a
    apply Audit.open_base.ext
    intro t
    rw [change,after,Audit.compose,fMap,fFold_cons,Audit.compose,fFold_cons,
      Audit.compose,Audit.compose]
  apply compute
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro t
  rw [change,after,fFold_cons]

def fFoldOp (z : Term) {f g : Term} (k : Eqn f g) : Eqn (fFold z f) (fFold z g) :=
  ((Deduction.refl (C ▹ C ▹ z)).comp ((Deduction.refl (C ▹ I)).comp
    ((((Deduction.refl (B ▹ K)).comp k).arg (C ▹ B)).comp (Deduction.refl (C ▹ B))))).arg
    Term.leastFixedPoint

def fMapComp (f g : Term) :
    Eqn (fStreams ▹ (fMap g ◆ fMap f)) (fStreams ▹ fMap (g ◆ f)) := by
  refine (fFoldFusion F (P ◆ g) f).trans ((fFoldOp F (compute ?_)).arg fStreams)
  apply Audit.open_base.ext
  intro a
  simp only [Audit.compose]

def fGetMap (f : Term) :
    Eqn (fStreams ▹ (fLookup I ◆ fMap f)) (fStreams ▹ fLookup f) := by
  refine (fFoldFusion .bottom (P ◆ I) f).trans ((fFoldOp .bottom (compute ?_)).arg fStreams)
  apply Audit.open_base.ext
  intro a
  simp only [Audit.compose,Algebra.identity_apply]

def fMapQuery (f g : Term) : Query := ⟨overFStreams,fMap g ◆ fMap f,fMap (g ◆ f)⟩
def fGetQuery (f : Term) : Query := ⟨overFStreams,fLookup I ◆ fMap f,fLookup f⟩

theorem fMap_replay (f g : Term) : Proves theory (truth (fMapQuery f g).project) :=
  (fMapQuery f g).trace (fMapComp f g) |>.proves

theorem fGet_replay (f : Term) : Proves theory (truth (fGetQuery f).project) :=
  (fGetQuery f).trace (fGetMap f) |>.proves

theorem fMap_meaning (f g : Term) :
    Valid (value (fMapQuery f g).project) ↔
      ∀ xs, value (fMap g) •ₐ (value (fMap f) •ₐ encode (value F) xs) =
        value (fMap (g ◆ f)) •ₐ encode (value F) xs := by
  change Valid (value (Flat.Spell.atom (fStreams ▹ (fMap g ◆ fMap f))
    (fStreams ▹ fMap (g ◆ f)))) ↔ _
  rw [← validity,valid_atom,value_app,value_app,fStreams_iff]
  simp only [value_comp,comp_apply]

theorem fGet_meaning (f : Term) :
    Valid (value (fGetQuery f).project) ↔
      ∀ xs, value (fLookup I) •ₐ (value (fMap f) •ₐ encode (value F) xs) =
        value (fLookup f) •ₐ encode (value F) xs := by
  change Valid (value (Flat.Spell.atom (fStreams ▹ (fLookup I ◆ fMap f))
    (fStreams ▹ fLookup f))) ↔ _
  rw [← validity,valid_atom,value_app,value_app,fStreams_iff]
  simp only [value_comp,comp_apply]

/-- Concrete 3-element list/stream terms for data-size comparison. -/
def scottData3 (a b c : Term) : Term :=
  ScottData.cons ▹ a ▹ (ScottData.cons ▹ b ▹ (ScottData.cons ▹ c ▹ K))

def streamData3 (nil a b c : Term) : Term :=
  P ▹ a ▹ (P ▹ b ▹ (P ▹ c ▹ nil))

end Streams
end Hstar.Observation.Completion.Projection
