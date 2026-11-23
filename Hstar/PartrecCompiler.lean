module

public import Hstar.PlotkinModel
public import Mathlib.Computability.PartrecCode
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# A compiler from partial recursive codes to SKJ

Every `Nat.Partrec.Code` compiles to a behavior acting on Scott numerals as the
code's partial function, with BOT where the function is undefined. Programs are
supercombinators: each lambda is closed, and captured values are passed as
arguments.
-/

@[expose] public noncomputable section

namespace Hstar.PartrecCompiler

open Observation Observation.Behavior Nat.Partrec
open Hstar.Plotkin (idB id_app num)
open Hstar.PlotkinNat (natCode strictSucc strictSucc_num strictSucc_bot natCode_val_none
  natCode_val_some part_cases app_fixed_le_iff)

/-! ## Closed lambdas over behaviors -/

/-- A closed term denoting `b`. -/
def termOf (b : Behavior) : Term := Classical.choose (exists_term b)

theorem denote_termOf (b : Behavior) : Algebra.denote (termOf b) = b :=
  Classical.choose_spec (exists_term b)

/-- A behavior used as a constant inside a lambda. -/
def cst {α : Type} (b : Behavior) : Expr α := .const (termOf b)

@[simp] theorem eval_cst {α : Type} (env : α → Behavior) (b : Behavior) :
    Algebra.eval env (cst b) = b :=
  denote_termOf b

def lam1 (e : Expr (Fin 1)) : Behavior := Algebra.denote (Expr.closeFin e.bindFin)
def lam2 (e : Expr (Fin 2)) : Behavior := Algebra.denote (Expr.closeFin e.bindFin.bindFin)
def lam3 (e : Expr (Fin 3)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin)
def lam4 (e : Expr (Fin 4)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin.bindFin)

theorem lam1_apply (e : Expr (Fin 1)) (x : Behavior) :
    app (lam1 e) x = Algebra.eval (Fin.cases x Fin.elim0) e := by
  rw [lam1, Expr.denote_closeFin, Expr.eval_bindFin_apply]

theorem lam2_apply (e : Expr (Fin 2)) (x y : Behavior) :
    app (app (lam2 e) x) y = Algebra.eval (Fin.cases y (Fin.cases x Fin.elim0)) e := by
  rw [lam2, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem lam3_apply (e : Expr (Fin 3)) (x y z : Behavior) :
    app (app (app (lam3 e) x) y) z =
      Algebra.eval (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0))) e := by
  rw [lam3, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply]

theorem lam4_apply (e : Expr (Fin 4)) (x y z w : Behavior) :
    app (app (app (app (lam4 e) x) y) z) w =
      Algebra.eval (Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0)))) e := by
  rw [lam4, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

local infixl:75 " ⋆ " => Expr.app
local notation "v0" => Expr.var 0
local notation "v1" => Expr.var 1
local notation "v2" => Expr.var 2
local notation "v3" => Expr.var 3

/-- Beta-reduces a closed lambda. -/
macro "beta" : tactic => `(tactic|
  (simp only [lam1_apply, lam2_apply, lam3_apply, lam4_apply, Algebra.eval, eval_cst]
   <;> try rfl))

def kB : Behavior := Algebra.denote .k

theorem kB_apply (x y : Behavior) : app (app kB x) y = x := k_apply x y

theorem num_zero : num 0 = kB := rfl

theorem num_succ_apply (m : ℕ) (x y : Behavior) :
    app (app (num (m + 1)) x) y = app y (num m) :=
  inr_apply _ _ _

/-! ## Strict evaluation -/

/-- `\x k. x (k x) (K (k x))` evaluates a numeral before passing it on. -/
def force : Behavior := lam2 (v1 ⋆ (v0 ⋆ v1) ⋆ (cst kB ⋆ (v0 ⋆ v1)))

theorem force_apply (x k : Behavior) :
    app (app force x) k = app (app x (app k x)) (app kB (app k x)) := by
  unfold force; beta

theorem force_bot (k : Behavior) : app (app force ⊥) k = ⊥ := by
  rw [force_apply, bot_apply, bot_apply]

theorem force_num (n : ℕ) (k : Behavior) : app (app force (num n)) k = app k (num n) := by
  rw [force_apply]
  cases n with
  | zero => exact kB_apply _ _
  | succ m => rw [num_succ_apply, kB_apply]

theorem force_val (p : Part ℕ) (g : ℕ → Part ℕ) (k : Behavior)
    (hk : ∀ v, app k (num v) = natCode.val (g v)) :
    app (app force (natCode.val p)) k = natCode.val (p.bind g) := by
  rcases part_cases p with rfl | ⟨m, rfl⟩
  · rw [natCode_val_none, force_bot, Part.bind_none, natCode_val_none]
  · rw [natCode_val_some, force_num, hk, Part.bind_some]

/-! ## Primitive recursion on numerals -/

/-- `\s r m. s m (r m)`. -/
def recK : Behavior := lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ v0))

/-- `\z s r n. n z (recK s r)`. -/
def recStep : Behavior := lam4 (v0 ⋆ v3 ⋆ (cst recK ⋆ v2 ⋆ v1))

def recF (z s : Behavior) : Behavior := fixed (app (app recStep z) s)

/-- `\z s n. (Y (recStep z s)) n`. -/
def recC : Behavior :=
  lam3 (cst (Algebra.denote .leastFixedPoint) ⋆ (cst recStep ⋆ v2 ⋆ v1) ⋆ v0)

theorem recC_apply (z s n : Behavior) : app (app (app recC z) s) n = app (recF z s) n := by
  unfold recC; simp only [lam3_apply, Algebra.eval, eval_cst]
  change app (app (Algebra.denote .leastFixedPoint) (app (app recStep z) s)) n = _
  rw [leastFixedPoint_apply]; rfl

theorem recF_unfold (z s n : Behavior) :
    app (recF z s) n = app (app n z) (app (app recK s) (recF z s)) := by
  have h : recF z s = app (app (app recStep z) s) (recF z s) := fixed_unfold _
  conv_lhs => rw [h]
  unfold recStep; beta

theorem rec_zero (z s : Behavior) : app (app (app recC z) s) (num 0) = z := by
  rw [recC_apply, recF_unfold]
  exact kB_apply _ _

theorem rec_succ (z s : Behavior) (m : ℕ) :
    app (app (app recC z) s) (num (m + 1)) =
      app (app s (num m)) (app (app (app recC z) s) (num m)) := by
  rw [recC_apply, recC_apply, recF_unfold, num_succ_apply]
  unfold recK; beta

/-! ## Arithmetic -/

def addC : Behavior := lam2 (cst recC ⋆ v0 ⋆ (cst kB ⋆ cst strictSucc) ⋆ v1)

theorem add_num (a b : ℕ) : app (app addC (num a)) (num b) = num (a + b) := by
  have h : app (app addC (num a)) (num b) =
      app (app (app recC (num b)) (app kB strictSucc)) (num a) := by
    unfold addC; beta
  rw [h]
  clear h
  induction a with
  | zero => rw [rec_zero, Nat.zero_add]
  | succ a ih =>
      rw [rec_succ, ih, kB_apply, strictSucc_num]
      congr 1
      omega

def mulC : Behavior := lam2 (cst recC ⋆ cst (num 0) ⋆ (cst kB ⋆ (cst addC ⋆ v0)) ⋆ v1)

theorem mul_num (a b : ℕ) : app (app mulC (num a)) (num b) = num (a * b) := by
  have h : app (app mulC (num a)) (num b) =
      app (app (app recC (num 0)) (app kB (app addC (num b)))) (num a) := by
    unfold mulC; beta
  rw [h]
  clear h
  induction a with
  | zero => rw [rec_zero, Nat.zero_mul]
  | succ a ih =>
      rw [rec_succ, ih, kB_apply, add_num]
      congr 1
      rw [Nat.succ_mul, Nat.add_comm]

def ltZ : Behavior := lam1 (v0 ⋆ cst falseSelector ⋆ (cst kB ⋆ cst kB))
def ltS : Behavior := lam3 (v0 ⋆ cst falseSelector ⋆ v1)
def ltC : Behavior := lam1 (cst recC ⋆ cst ltZ ⋆ cst ltS ⋆ v0)

theorem lt_num (a b : ℕ) :
    app (app ltC (num a)) (num b) = if a < b then kB else falseSelector := by
  have h : app ltC (num a) = app (app (app recC ltZ) ltS) (num a) := by
    unfold ltC; beta
  rw [h]
  clear h
  induction a generalizing b with
  | zero =>
      rw [rec_zero]
      have hz : app ltZ (num b) =
          app (app (num b) falseSelector) (app kB kB) := by
        unfold ltZ; beta
      rw [hz]
      cases b with
      | zero => simp only [lt_self_iff_false, ite_false]; exact kB_apply _ _
      | succ b => rw [num_succ_apply, kB_apply]; simp
  | succ a ih =>
      rw [rec_succ]
      have hs (y : Behavior) : app (app (app ltS (num a)) y) (num b) =
          app (app (num b) falseSelector) y := by
        unfold ltS; beta
      rw [hs]
      cases b with
      | zero => simp only [Nat.not_lt_zero, ite_false]; exact kB_apply _ _
      | succ b =>
          rw [num_succ_apply, ih]
          simp

/-- `\a b. a = b` as a semiboolean test. -/
def eqZ : Behavior := lam1 (v0 ⋆ cst idB ⋆ (cst kB ⋆ cst ⊥))
def eqS : Behavior := lam3 (v0 ⋆ cst ⊥ ⋆ v1)
def eqC : Behavior := lam1 (cst recC ⋆ cst eqZ ⋆ cst eqS ⋆ v0)

theorem eq_num (a b : ℕ) :
    app (app eqC (num a)) (num b) = if a = b then idB else ⊥ := by
  have h : app eqC (num a) = app (app (app recC eqZ) eqS) (num a) := by
    unfold eqC; beta
  rw [h]
  clear h
  induction a generalizing b with
  | zero =>
      rw [rec_zero]
      have hz : app eqZ (num b) = app (app (num b) idB) (app kB ⊥) := by
        unfold eqZ; beta
      rw [hz]
      cases b with
      | zero => simp only [ite_true]; exact kB_apply _ _
      | succ b => rw [num_succ_apply, kB_apply]; simp
  | succ a ih =>
      rw [rec_succ]
      have hs (y : Behavior) : app (app (app eqS (num a)) y) (num b) =
          app (app (num b) ⊥) y := by
        unfold eqS; beta
      rw [hs]
      cases b with
      | zero => rw [num_zero, kB_apply]; simp
      | succ b =>
          rw [num_succ_apply, ih]
          simp

/-! ## Cantor pairing -/

/-- Mathlib's `Nat.pair`. -/
def pairC : Behavior := lam2 (cst ltC ⋆ v1 ⋆ v0
  ⋆ (cst addC ⋆ (cst mulC ⋆ v0 ⋆ v0) ⋆ v1)
  ⋆ (cst addC ⋆ (cst addC ⋆ (cst mulC ⋆ v1 ⋆ v1) ⋆ v1) ⋆ v0))

theorem pair_num (a b : ℕ) : app (app pairC (num a)) (num b) = num (Nat.pair a b) := by
  have h : app (app pairC (num a)) (num b) =
      app (app (app (app ltC (num a)) (num b))
        (app (app addC (app (app mulC (num b)) (num b))) (num a)))
        (app (app addC (app (app addC (app (app mulC (num a)) (num a))) (num a))) (num b)) := by
    unfold pairC; beta
  rw [h, lt_num]
  simp only [mul_num, add_num, Nat.pair]
  by_cases hab : a < b
  · simp only [hab, ite_true]; exact kB_apply _ _
  · simp only [hab, ite_false]; exact falseSelector_apply _ _

/-- `\a b f. f a b`. -/
def tup : Behavior := lam3 (v0 ⋆ v2 ⋆ v1)

theorem tup_apply (a b f : Behavior) : app (app (app tup a) b) f = app (app f a) b := by
  unfold tup; beta

/-- The successor of `(a, b)` in the order of `Nat.pair`. -/
def nextAB : Behavior := lam2 (cst ltC ⋆ v1 ⋆ v0
  ⋆ (cst ltC ⋆ (cst strictSucc ⋆ v1) ⋆ v0
      ⋆ (cst tup ⋆ (cst strictSucc ⋆ v1) ⋆ v0)
      ⋆ (cst tup ⋆ v0 ⋆ cst (num 0)))
  ⋆ (cst ltC ⋆ v0 ⋆ v1
      ⋆ (cst tup ⋆ v1 ⋆ (cst strictSucc ⋆ v0))
      ⋆ (cst tup ⋆ cst (num 0) ⋆ (cst strictSucc ⋆ v1))))

def nextPair (a b : ℕ) : ℕ × ℕ :=
  if a < b then (if a + 1 < b then (a + 1, b) else (b, 0))
  else (if b < a then (a, b + 1) else (0, a + 1))

theorem nextAB_num (a b : ℕ) :
    app (app nextAB (num a)) (num b) =
      app (app tup (num (nextPair a b).1)) (num (nextPair a b).2) := by
  have h : app (app nextAB (num a)) (num b) =
      app (app (app (app ltC (num a)) (num b))
        (app (app (app (app ltC (app strictSucc (num a))) (num b))
          (app (app tup (app strictSucc (num a))) (num b)))
          (app (app tup (num b)) (num 0))))
        (app (app (app (app ltC (num b)) (num a))
          (app (app tup (num a)) (app strictSucc (num b))))
          (app (app tup (num 0)) (app strictSucc (num a)))) := by
    unfold nextAB; beta
  rw [h]
  simp only [strictSucc_num, lt_num, nextPair]
  by_cases h1 : a < b
  · by_cases h2 : a + 1 < b
    · simp only [h1, h2, ite_true]; rw [kB_apply, kB_apply]
    · simp only [h1, h2, ite_true, ite_false]; rw [kB_apply, falseSelector_apply]
  · by_cases h2 : b < a
    · simp only [h1, h2, ite_true, ite_false]; rw [falseSelector_apply, kB_apply]
    · simp only [h1, h2, ite_false]; rw [falseSelector_apply, falseSelector_apply]

theorem pair_nextPair (a b : ℕ) :
    Nat.pair (nextPair a b).1 (nextPair a b).2 = Nat.pair a b + 1 := by
  unfold nextPair
  by_cases h1 : a < b
  · by_cases h2 : a + 1 < b
    · simp [h1, h2, Nat.pair]; omega
    · have hb : b = a + 1 := by omega
      subst hb
      simp [Nat.pair]
      ring
  · by_cases h2 : b < a
    · have h3 : ¬ a < b + 1 := by omega
      simp [h1, h2, h3, Nat.pair]; omega
    · have hb : b = a := by omega
      subst hb
      simp [Nat.pair]
      ring

theorem unpair_succ (n : ℕ) :
    Nat.unpair (n + 1) = nextPair n.unpair.1 n.unpair.2 := by
  have h := pair_nextPair n.unpair.1 n.unpair.2
  rw [Nat.pair_unpair] at h
  rw [← h, Nat.unpair_pair]

def nextS : Behavior := lam1 (v0 ⋆ cst nextAB)

/-- Computes `Nat.unpair` as a Church pair. -/
def unpairC : Behavior :=
  lam1 (cst recC ⋆ cst (app (app tup (num 0)) (num 0)) ⋆ (cst kB ⋆ cst nextS) ⋆ v0)

theorem unpair_num (n : ℕ) :
    app unpairC (num n) = app (app tup (num n.unpair.1)) (num n.unpair.2) := by
  have h : app unpairC (num n) =
      app (app (app recC (app (app tup (num 0)) (num 0))) (app kB nextS)) (num n) := by
    unfold unpairC; beta
  rw [h]
  clear h
  induction n with
  | zero => rw [rec_zero]; simp [Nat.unpair]
  | succ n ih =>
      rw [rec_succ, ih, kB_apply]
      have hs (x : Behavior) : app nextS x = app x nextAB := by unfold nextS; beta
      rw [hs, tup_apply, nextAB_num, unpair_succ]

def leftC : Behavior := lam1 (cst unpairC ⋆ v0 ⋆ cst kB)
def rightC : Behavior := lam1 (cst unpairC ⋆ v0 ⋆ cst falseSelector)

theorem left_num (n : ℕ) : app leftC (num n) = num n.unpair.1 := by
  have h : app leftC (num n) = app (app unpairC (num n)) kB := by unfold leftC; beta
  rw [h, unpair_num, tup_apply, kB_apply]

theorem right_num (n : ℕ) : app rightC (num n) = num n.unpair.2 := by
  have h : app rightC (num n) = app (app unpairC (num n)) falseSelector := by
    unfold rightC; beta
  rw [h, unpair_num, tup_apply, falseSelector_apply]

/-! ## The compiler -/

/-- `\g n a. force (g n) (pair a)`. -/
def pairK : Behavior := lam3 (cst force ⋆ (v2 ⋆ v1) ⋆ (cst pairC ⋆ v0))

/-- `\f g n. force (f n) (pairK g n)`. -/
def pairP : Behavior := lam3 (cst force ⋆ (v2 ⋆ v0) ⋆ (cst pairK ⋆ v1 ⋆ v0))

/-- `\f g n. force (g n) f`. -/
def compP : Behavior := lam3 (cst force ⋆ (v1 ⋆ v0) ⋆ v2)

/-- `\g a y i. g (pair a (pair y i))`. -/
def precK : Behavior := lam4 (v3 ⋆ (cst pairC ⋆ v2 ⋆ (cst pairC ⋆ v1 ⋆ v0)))

/-- `\g a y ih. force ih (precK g a y)`. -/
def precS : Behavior := lam4 (cst force ⋆ v0 ⋆ (cst precK ⋆ v3 ⋆ v2 ⋆ v1))

/-- `\f g p. rec (f (left p)) (precS g (left p)) (right p)`. -/
def precP : Behavior := lam3 (cst recC ⋆ (v2 ⋆ (cst leftC ⋆ v0))
  ⋆ (cst precS ⋆ v1 ⋆ (cst leftC ⋆ v0)) ⋆ (cst rightC ⋆ v0))

/-- `\r k v. v k (K (r (k+1)))`. -/
def searchK : Behavior :=
  lam3 (v0 ⋆ v1 ⋆ (cst kB ⋆ (v2 ⋆ (cst strictSucc ⋆ v1))))

/-- `\f a r k. force (f (pair a k)) (searchK r k)`. -/
def searchStep : Behavior :=
  lam4 (cst force ⋆ (v3 ⋆ (cst pairC ⋆ v2 ⋆ v0)) ⋆ (cst searchK ⋆ v1 ⋆ v0))

def searchF (f a : Behavior) : Behavior := fixed (app (app searchStep f) a)

/-- `\f p. Y (searchStep f (left p)) (right p)`. -/
def searchP : Behavior := lam2 (cst (Algebra.denote .leastFixedPoint)
  ⋆ (cst searchStep ⋆ v1 ⋆ (cst leftC ⋆ v0)) ⋆ (cst rightC ⋆ v0))

/-- Compiles a partial recursive code to SKJ. -/
def compile : Nat.Partrec.Code → Behavior
  | .zero => app kB (num 0)
  | .succ => strictSucc
  | .left => leftC
  | .right => rightC
  | .pair f g => app (app pairP (compile f)) (compile g)
  | .comp f g => app (app compP (compile f)) (compile g)
  | .prec f g => app (app precP (compile f)) (compile g)
  | .rfind' f => app searchP (compile f)

/-! ## Correctness -/

/-- Membership in `rfind'`, without Mathlib's boolean wrapper. -/
theorem mem_rfind' (cf : Nat.Partrec.Code) (a k r : ℕ) :
    r ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k) ↔
      ∃ n, 0 ∈ cf.eval (Nat.pair a (n + k)) ∧
        (∀ m, m < n → ∃ v, v ∈ cf.eval (Nat.pair a (m + k)) ∧ v ≠ 0) ∧ n + k = r := by
  simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair]
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨ht, hmin⟩ := Nat.mem_rfind.mp hn
    obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp ht
    have hv0' : v = 0 := by simpa using hv0
    refine ⟨n, hv0' ▸ hv, fun m hm => ?_, rfl⟩
    obtain ⟨w, hw, hw0⟩ := (Part.mem_map_iff _).mp (hmin hm)
    exact ⟨w, hw, by simpa using hw0⟩
  · rintro ⟨n, h0, hmin, rfl⟩
    refine ⟨n, Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0, h0, by simp⟩, fun {m} hm => ?_⟩, rfl⟩
    obtain ⟨w, hw, hw0⟩ := hmin m hm
    exact (Part.mem_map_iff _).mpr ⟨w, hw, by simpa using hw0⟩

theorem rfind_step (cf : Nat.Partrec.Code) (a k : ℕ) :
    Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k) =
      (Nat.Partrec.Code.eval cf (Nat.pair a k)).bind fun v =>
        if v = 0 then Part.some k
        else Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a (k + 1)) := by
  ext r
  rw [mem_rfind', Part.mem_bind_iff]
  constructor
  · rintro ⟨n, h0, hmin, rfl⟩
    cases n with
    | zero =>
        refine ⟨0, by simpa using h0, ?_⟩
        simp
    | succ n =>
        obtain ⟨w, hw, hw0⟩ := hmin 0 (Nat.succ_pos n)
        rw [Nat.zero_add] at hw
        refine ⟨w, hw, ?_⟩
        simp only [hw0, ite_false]
        refine (mem_rfind' cf a (k + 1) _).mpr ⟨n, ?_, fun m hm => ?_, by omega⟩
        · rwa [show n + (k + 1) = n + 1 + k by omega]
        · obtain ⟨u, hu, hu0⟩ := hmin (m + 1) (Nat.succ_lt_succ hm)
          exact ⟨u, by rwa [show m + (k + 1) = m + 1 + k by omega], hu0⟩
  · rintro ⟨v, hv, hr⟩
    by_cases hv0 : v = 0
    · subst hv0
      simp only [ite_true, Part.mem_some_iff] at hr
      subst hr
      exact ⟨0, by simpa using hv, fun m hm => absurd hm (Nat.not_lt_zero m), by simp⟩
    · simp only [hv0, ite_false] at hr
      obtain ⟨n, h0, hmin, rfl⟩ := (mem_rfind' cf a (k + 1) r).mp hr
      refine ⟨n + 1, by rwa [show n + 1 + k = n + (k + 1) by omega], fun m hm => ?_, by omega⟩
      cases m with
      | zero => exact ⟨v, by simpa using hv, hv0⟩
      | succ m =>
          obtain ⟨w, hw, hw0⟩ := hmin m (Nat.lt_of_succ_lt_succ hm)
          exact ⟨w, by rwa [show m + 1 + k = m + (k + 1) by omega], hw0⟩

theorem rfind_le (cf : Nat.Partrec.Code) (a k r : ℕ)
    (h : r ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)) : k ≤ r := by
  obtain ⟨n, _, _, rfl⟩ := (mem_rfind' cf a k r).mp h
  omega

theorem searchK_num (r : Behavior) (k v : ℕ) :
    app (app (app searchK r) (num k)) (num v) =
      if v = 0 then num k else app r (num (k + 1)) := by
  have h : app (app (app searchK r) (num k)) (num v) =
      app (app (num v) (num k)) (app kB (app r (app strictSucc (num k)))) := by
    unfold searchK; beta
  rw [h, strictSucc_num]
  cases v with
  | zero => simp only [ite_true]; exact kB_apply _ _
  | succ v => rw [num_succ_apply, kB_apply]; simp

theorem searchStep_apply (f a r k : Behavior) :
    app (app (app (app searchStep f) a) r) k =
      app (app force (app f (app (app pairC a) k))) (app (app searchK r) k) := by
  unfold searchStep; beta

section Search

variable {cf : Nat.Partrec.Code} {f : Behavior} (hf : ∀ n, app f (num n) = natCode.val (Nat.Partrec.Code.eval cf n))
  (a : ℕ)

include hf

theorem searchStep_num (r : Behavior) (k : ℕ)
    (hr : app r (num (k + 1)) = natCode.val (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a (k + 1)))) :
    app (app (app (app searchStep f) (num a)) r) (num k) =
      natCode.val (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)) := by
  rw [searchStep_apply, pair_num, hf, rfind_step]
  apply force_val
  intro v
  rw [searchK_num]
  by_cases hv : v = 0
  · simp only [hv, ite_true]; exact (natCode_val_some k).symm
  · simp only [hv, ite_false]; exact hr

theorem search_of_mem (k r : ℕ) (hm : r ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)) :
    app (searchF f (num a)) (num k) = num r := by
  have hle := rfind_le cf a k r hm
  obtain ⟨d, rfl⟩ : ∃ d, r = k + d := ⟨r - k, by omega⟩
  induction d generalizing k with
  | zero =>
      have h := fixed_unfold (app (app searchStep f) (num a))
      change app (searchF f (num a)) (num k) = _
      have hunf : app (searchF f (num a)) (num k) =
          app (app (app (app searchStep f) (num a)) (searchF f (num a))) (num k) :=
        congrArg (fun x => app x (num k)) h
      rw [hunf, searchStep_apply, pair_num, hf]
      rw [rfind_step] at hm
      obtain ⟨v, hv, hr⟩ := Part.mem_bind_iff.mp hm
      rw [natCode.val_of_mem hv]
      change app (app force (num v)) _ = _
      rw [force_num, searchK_num]
      by_cases hv0 : v = 0
      · simp [hv0]
      · simp only [hv0, ite_false] at hr
        have := rfind_le cf a (k + 1) _ hr
        omega
  | succ d ih =>
      have h := fixed_unfold (app (app searchStep f) (num a))
      have hunf : app (searchF f (num a)) (num k) =
          app (app (app (app searchStep f) (num a)) (searchF f (num a))) (num k) :=
        congrArg (fun x => app x (num k)) h
      rw [hunf, searchStep_apply, pair_num, hf]
      rw [rfind_step] at hm
      obtain ⟨v, hv, hr⟩ := Part.mem_bind_iff.mp hm
      rw [natCode.val_of_mem hv]
      change app (app force (num v)) _ = _
      rw [force_num, searchK_num]
      by_cases hv0 : v = 0
      · simp only [hv0, ite_true, Part.mem_some_iff] at hr
        omega
      · simp only [hv0, ite_false] at hr ⊢
        have hk : k + (d + 1) = k + 1 + d := by omega
        rw [hk] at hr ⊢
        exact ih (k + 1) hr (rfind_le cf a (k + 1) _ hr)

theorem search_unfold_bot (t : ℕ) : ∀ k, ¬ (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)).Dom →
    app (unfold (app (app searchStep f) (num a)) t) (num k) = ⊥ := by
  induction t with
  | zero => intro k _; exact bot_apply _
  | succ t ih =>
      intro k hk
      change app (app (app (app searchStep f) (num a)) _) (num k) = ⊥
      rw [searchStep_apply, pair_num, hf]
      rcases part_cases (Nat.Partrec.Code.eval cf (Nat.pair a k)) with hc | ⟨v, hc⟩
      · rw [hc, natCode_val_none, force_bot]
      · rw [hc, natCode_val_some, force_num, searchK_num]
        rw [rfind_step, hc, Part.bind_some] at hk
        by_cases hv : v = 0
        · simp [hv] at hk
        · simp only [hv, ite_false] at hk ⊢
          exact ih _ hk

theorem search_spec (k : ℕ) :
    app (searchF f (num a)) (num k) =
      natCode.val (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)) := by
  by_cases hd : (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a k)).Dom
  · have hm := Part.get_mem hd
    rw [search_of_mem hf a k _ hm, natCode.val_of_mem hm]
    rfl
  · rw [natCode.val_of_not_dom hd]
    apply le_bot_iff.mp
    have hbox (r : Behavior) : app (box (num k)) r = app r (num k) := box_apply _ _
    rw [← hbox, searchF, app_fixed_le_iff]
    intro t
    rw [hbox, search_unfold_bot hf a t k hd]

end Search

theorem prec_spec {cf cg : Nat.Partrec.Code} {f g : Behavior}
    (hf : ∀ n, app f (num n) = natCode.val (Nat.Partrec.Code.eval cf n))
    (hg : ∀ n, app g (num n) = natCode.val (Nat.Partrec.Code.eval cg n)) (a k : ℕ) :
    app (app (app recC (app f (num a))) (app (app precS g) (num a))) (num k) =
      natCode.val (Nat.Partrec.Code.eval (.prec cf cg) (Nat.pair a k)) := by
  induction k with
  | zero => rw [rec_zero, hf, Nat.Partrec.Code.eval_prec_zero]
  | succ k ih =>
      rw [rec_succ, Nat.Partrec.Code.eval_prec_succ, ih]
      have hs (y z : Behavior) : app (app (app (app precS g) (num a)) y) z =
          app (app force z) (app (app (app precK g) (num a)) y) := by
        unfold precS; beta
      rw [hs]
      apply force_val
      intro i
      have hk : app (app (app (app precK g) (num a)) (num k)) (num i) =
          app g (app (app pairC (num a)) (app (app pairC (num k)) (num i))) := by
        unfold precK; beta
      rw [hk, pair_num, pair_num, hg]

/-- PL6a: the compiled program computes the code's partial function on numerals. -/
theorem compile_spec : ∀ (c : Nat.Partrec.Code) (n : ℕ), app (compile c) (num n) = natCode.val (c.eval n)
  | .zero, n => by
      rw [compile, kB_apply]
      exact (natCode_val_some 0).symm
  | .succ, n => by
      rw [compile, strictSucc_num]
      exact (natCode_val_some (n + 1)).symm
  | .left, n => by
      rw [compile, left_num]
      exact (natCode_val_some _).symm
  | .right, n => by
      rw [compile, right_num]
      exact (natCode_val_some _).symm
  | .pair cf cg, n => by
      have h : app (compile (.pair cf cg)) (num n) =
          app (app force (app (compile cf) (num n)))
            (app (app pairK (compile cg)) (num n)) := by
        rw [compile]; unfold pairP; beta
      rw [h, compile_spec cf n]
      have he : Nat.Partrec.Code.eval (.pair cf cg) n = (Nat.Partrec.Code.eval cf n).bind fun a =>
          (Nat.Partrec.Code.eval cg n).bind fun b => Part.some (Nat.pair a b) := by
        simp only [Nat.Partrec.Code.eval, Seq.seq, Functor.map]
        simp [Part.bind_some_eq_map]
      rw [he]
      apply force_val
      intro a
      have hk : app (app (app pairK (compile cg)) (num n)) (num a) =
          app (app force (app (compile cg) (num n))) (app pairC (num a)) := by
        unfold pairK; beta
      rw [hk, compile_spec cg n]
      apply force_val
      intro b
      rw [pair_num]
      exact (natCode_val_some _).symm
  | .comp cf cg, n => by
      have h : app (compile (.comp cf cg)) (num n) =
          app (app force (app (compile cg) (num n))) (compile cf) := by
        rw [compile]; unfold compP; beta
      rw [h, compile_spec cg n]
      exact force_val _ _ _ (compile_spec cf)
  | .prec cf cg, n => by
      have h : app (compile (.prec cf cg)) (num n) =
          app (app (app recC (app (compile cf) (app leftC (num n))))
            (app (app precS (compile cg)) (app leftC (num n)))) (app rightC (num n)) := by
        rw [compile]; unfold precP; beta
      rw [h, left_num, right_num,
        prec_spec (compile_spec cf) (compile_spec cg), Nat.pair_unpair]
  | .rfind' cf, n => by
      have h : app (compile (.rfind' cf)) (num n) =
          app (app (Algebra.denote .leastFixedPoint)
            (app (app searchStep (compile cf)) (app leftC (num n)))) (app rightC (num n)) := by
        rw [compile]; unfold searchP; beta
      rw [h, leastFixedPoint_apply, left_num, right_num]
      have := search_spec (compile_spec cf) n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at this
      exact this

/-- Every partial recursive function has a closed SKJ program. -/
theorem exists_program (c : Nat.Partrec.Code) :
    ∃ t : Term, ∀ n, app (Algebra.denote t) (num n) = natCode.val (c.eval n) :=
  ⟨termOf (compile c), fun n => by rw [denote_termOf]; exact compile_spec c n⟩

end Hstar.PartrecCompiler
