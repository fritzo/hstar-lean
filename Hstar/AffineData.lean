module

public import Hstar.AffineData.Basis
public import Hstar.Church.NumeralCast
public import Hstar.TestableList
import Hstar.CombinatorEquations

/-!
# Affine data, observations, and the limits of Boolean list sorting

An affine observation asks its input at most one question. This separates
the Church numerals from two onward and bounds how far an observation can
look down a Scott list of true bits. Every fixed input length admits an
affine sorting program, but no single affine program sorts every length.
See `doc/data-as-affine-terms.md`.
-/

@[expose] public section

namespace Hstar.AffineData

open Observation (Behavior)
open Observation.Behavior

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local infixl:70 " ⬝ " => Behavior.app

local notation "F" => falseSelector

/-! ## Total values -/

theorem Affine.boxed {x : Behavior} (hx : Affine x) : Affine (box x) :=
  (affineC.ap affineI).ap hx

theorem Affine.paired {x y : Behavior} (hx : Affine x) (hy : Affine y) :
    Affine (Algebra.pair x y) := by
  have e : Algebra.pair x y = C ⬝ box x ⬝ y := by
    apply Observation.Behavior.ext
    intro f
    rw [Observation.Behavior.pair_apply, tran_apply, box_apply]
  rw [e]
  exact (affineC.ap hx.boxed).ap hy

theorem Affine.right {x : Behavior} (hx : Affine x) : Affine (inr x) := by
  have e : inr x = K ⬝ box x := by
    apply Observation.Behavior.ext
    intro a
    apply Observation.Behavior.ext
    intro b
    rw [inr_apply, k_apply, box_apply]
  rw [e]
  exact affineK.ap hx.boxed

theorem Affine.left {x : Behavior} (hx : Affine x) : Affine (inl x) := by
  have e : inl x = B ⬝ K ⬝ box x := by
    apply Observation.Behavior.ext
    intro a
    apply Observation.Behavior.ext
    intro b
    rw [inl_apply, b_eval, k_apply, box_apply]
  rw [e]
  exact (affineB.ap affineK).ap hx.boxed

open TestingLogic (Testable)
open TestingLogic.Testable

variable {α β : Type} {a : Testable α} {b : Testable β}

/-- Every encoded value has an affine representative. -/
def AffineEncoding (a : Testable α) := ∀ x, Affine (a.encode x)

/-- The cast and test together recover an encoded value, even for an
arbitrary untyped input. -/
theorem AffineEncoding.total (ha : AffineEncoding a) {x : Behavior} (hx : a.Total x) :
    Affine x := by
  obtain ⟨v, rfl⟩ := (a.total_iff x).mp hx
  exact ha v

theorem affine_unit : AffineEncoding unit := fun _ => affineI

theorem affine_bool : AffineEncoding bool := by
  rintro (_ | _)
  · exact affineK.ap affineI
  · exact affineK

theorem affine_nat : AffineEncoding nat := by
  intro n
  change Affine (numeral n)
  induction n with
  | zero => exact affineK
  | succ n ih => exact ih.right

theorem AffineEncoding.prod (ha : AffineEncoding a) (hb : AffineEncoding b) :
    AffineEncoding (a.prod b) := fun (x, y) => (ha x).paired (hb y)

theorem AffineEncoding.sum (ha : AffineEncoding a) (hb : AffineEncoding b) :
    AffineEncoding (a.sum b) := by
  rintro (x | y)
  · exact (ha x).left
  · exact (hb y).right

theorem AffineEncoding.maybe (ha : AffineEncoding a) : AffineEncoding a.maybe := by
  rintro (_ | x)
  · exact affineK
  · exact (ha x).right

theorem AffineEncoding.list (ha : AffineEncoding a) : AffineEncoding a.list := by
  intro xs
  change Affine (encodeList a xs)
  induction xs with
  | nil => exact affineK
  | cons x xs ih => exact ((ha x).paired ih).right

local notation "bits" => encodeList bool

/-! ## Addresses and fixed input lengths -/

/-- A list address is a sequence of projections, with BOT for out of bounds. -/
noncomputable def address : Nat → Behavior
  | 0 => C ⬝ Algebra.pair BOT I ⬝ K
  | n + 1 => B ⬝ address n ⬝ (C ⬝ Algebra.pair BOT I ⬝ F)

theorem affine_address (n : Nat) : Affine (address n) := by
  have ae := affineBot.paired affineI
  induction n with
  | zero => exact (affineC.ap ae).ap affineK
  | succ n ih => exact (affineB.ap ih).ap ((affineC.ap ae).ap (affineK.ap affineI))

private theorem address_bot (n : Nat) : address n ⬝ BOT = BOT := by
  induction n with
  | zero => rw [address, tran_apply, Observation.Behavior.pair_apply, bot_apply, bot_apply, bot_apply]
  | succ n ih => rw [address, b_eval, tran_apply, Observation.Behavior.pair_apply, bot_apply, bot_apply, bot_apply, ih]

theorem address_apply (a : Testable α) (n : Nat) (xs : List α) :
    address n ⬝ a.encodeList xs = xs[n]?.elim BOT a.encode := by
  induction n generalizing xs with
  | zero =>
    rw [address, tran_apply, Observation.Behavior.pair_apply]
    cases xs with
    | nil => rw [encodeList, k_apply, bot_apply]; rfl
    | cons x xs =>
      rw [encodeList, inr_apply, Observation.Behavior.identity_apply,
        Observation.Behavior.pair_apply, k_apply]
      rfl
  | succ n ih =>
    rw [address, b_eval, tran_apply, Observation.Behavior.pair_apply]
    cases xs with
    | nil => rw [encodeList, k_apply, bot_apply, address_bot]; rfl
    | cons x xs =>
      rw [encodeList, inr_apply, Observation.Behavior.identity_apply,
        Observation.Behavior.pair_apply, falseSelector_apply, ih]
      rfl

/-- For each fixed length, even an arbitrary table of affine answers on
Boolean lists can be implemented by a single affine behavior. -/
theorem finite_table (n : Nat) (answer : List Bool → Behavior)
    (ha : ∀ xs, xs.length = n → Affine (answer xs)) :
    ∃ f, Affine f ∧ ∀ xs : List Bool, xs.length = n → f ⬝ bits xs = answer xs := by
  induction n generalizing answer with
  | zero =>
    refine ⟨K ⬝ answer [], affineK.ap (ha [] rfl), fun xs h => ?_⟩
    rw [List.length_eq_zero_iff.mp h, k_apply]
  | succ n ih =>
    obtain ⟨t, ht, et⟩ := ih (fun xs => answer (true :: xs))
      (fun xs h => ha _ (by simp [h]))
    obtain ⟨f, hf, ef⟩ := ih (fun xs => answer (false :: xs))
      (fun xs h => ha _ (by simp [h]))
    refine ⟨C ⬝ Algebra.pair BOT I ⬝ Algebra.pair t f,
      (affineC.ap (affineBot.paired affineI)).ap (ht.paired hf), ?_⟩
    rintro (_ | ⟨b, xs⟩) h
    · contradiction
    have hx := Nat.succ.inj h
    rw [tran_apply, Observation.Behavior.pair_apply, encodeList, inr_apply, Observation.Behavior.identity_apply,
      Observation.Behavior.pair_apply, Observation.Behavior.pair_apply]
    cases b
    · exact (congrArg (fun a => a ⬝ bits xs) (falseSelector_apply t f)).trans (ef xs hx)
    · exact (congrArg (fun a => a ⬝ bits xs) (k_apply t f)).trans (et xs hx)

/-- The witnessing behavior may depend on the input length. -/
theorem fixed_length (n : Nat) (g : List Bool → List Bool) :
    ∃ f, Affine f ∧ ∀ xs : List Bool, xs.length = n → f ⬝ bits xs = bits (g xs) :=
  finite_table n (fun xs => bits (g xs)) fun xs _ => affine_bool.list (g xs)

/-! ## Single observations -/

-- A stack tests whether its head applied to the pending arguments is BOT.
-- Both indices add over the arguments, omitting the applications to the head.
private inductive Stack : Nat → Nat → (Behavior → Behavior → Prop) → Prop
  | nil : Stack 0 0 (fun _ f => f = BOT)
  | push {m n i j a p} : Built m i a → Stack n j p →
      Stack (m + n) (i + j) (fun x f => p x (f ⬝ a x))

/-- An empty stack can supply TOP for free since a behavior is BOT exactly
when its application to TOP is BOT. -/
private theorem Stack.pop {n j p} (s : Stack n j p) :
    ∃ m r i k a q, Built m i a ∧ Stack r k q ∧ n = m + r ∧ j = i + k ∧
      p = fun x f => q x (f ⬝ a x) := by
  cases s with
  | push h t => exact ⟨_, _, _, _, _, _, h, t, rfl, rfl, rfl⟩
  | nil =>
    refine ⟨_, _, _, _, _, _, .top, .nil, rfl, rfl, ?_⟩
    funext _ f
    apply propext
    constructor
    · rintro rfl
      exact bot_apply _
    · intro h
      refine le_antisymm (le_of_app_le fun y => ?_) _root_.bot_le
      rw [bot_apply]
      exact (app_mono le_rfl (_root_.le_top : y ≤ TOP)).trans_eq h

private theorem Stack.const {n j p} (s : Stack n j p) (z : Behavior)
    (hz : ∀ a, z ⬝ a = z) (x : Behavior) : p x z ↔ z = BOT := by
  induction s with
  | nil => rfl
  | push _ _ ih => simp only [hz, ih]

private theorem Built.fixed {m i f} (u : Built m i f) (hi : i = 0) (x y : Behavior) :
    f x = f y := by
  induction u with
  | hole => contradiction
  | ap _ _ hf ha => exact congrArg₂ app (hf (by omega)) (ha (by omega))
  | _ => rfl

private theorem Stack.split {n j p} (s : Stack n j p) (hj : j = 0)
    (x y a b : Behavior) : p (x ⊔ y) (a ⊔ b) ↔ p x a ∧ p y b := by
  induction s generalizing a b with
  | nil =>
    exact ⟨fun h => ⟨le_bot_iff.mp (le_sup_left.trans_eq h),
      le_bot_iff.mp (le_sup_right.trans_eq h)⟩, fun ⟨h, k⟩ => by rw [h, k, sup_idem]⟩
  | push u _ ih =>
    dsimp only
    rw [sup_app, ih (by omega), u.fixed (by omega) (x ⊔ y) x, u.fixed (by omega) y x]

/-- The observation is constant, or it asks the hole one fixed question
with a stack of closed arguments of smaller weight than the bound. -/
private def Resolved (bound : Nat) (test : Behavior → Prop) :=
  (∀ x y, test x ↔ test y) ∨
    ∃ n p, Stack n 0 p ∧ n < bound ∧ ∀ x, test x ↔ p x x

private theorem Resolved.weaken {a b test} (h : Resolved a test) (hab : a ≤ b) :
    Resolved b test := by
  rcases h with h | ⟨n, p, t, hn, he⟩
  · exact .inl h
  · exact .inr ⟨n, p, t, by omega, he⟩

/-- Reduce until the hole is exposed. When the head is closed (i = 0),
exposing a hole from the stack strictly reduces the total weight. -/
private theorem experiment {m n i j f p} (u : Built m i f) (s : Stack n j p)
    (h : i + j ≤ 1) : Resolved (m + n + i) (fun x => p x (f x)) := by
  cases u with
  | hole =>
    obtain rfl : j = 0 := by omega
    exact .inr ⟨_, _, s, by omega, fun _ => .rfl⟩
  | top => exact .inl fun x y => (s.const TOP top_apply x).trans (s.const TOP top_apply y).symm
  | bot => exact .inl fun x y => (s.const BOT bot_apply x).trans (s.const BOT bot_apply y).symm
  | ap g a => exact (experiment g (.push a s) (by omega)).weaken (by omega)
  | i =>
    obtain ⟨_, _, _, _, _, _, a, t, rfl, rfl, rfl⟩ := s.pop
    simp only [Observation.Behavior.identity_apply]
    exact (experiment a t (by omega)).weaken (by omega)
  | k =>
    obtain ⟨_, _, _, _, _, _, a, t, rfl, rfl, rfl⟩ := s.pop
    obtain ⟨_, _, _, _, _, _, _, v, rfl, rfl, rfl⟩ := t.pop
    simp only [k_apply]
    exact (experiment a v (by omega)).weaken (by omega)
  | b =>
    obtain ⟨_, _, _, _, _, _, g, t, rfl, rfl, rfl⟩ := s.pop
    obtain ⟨_, _, _, _, _, _, d, v, rfl, rfl, rfl⟩ := t.pop
    obtain ⟨_, _, _, _, _, _, a, w, rfl, rfl, rfl⟩ := v.pop
    simp only [b_eval]
    exact (experiment g (.push (.ap d a) w) (by omega)).weaken (by omega)
  | c =>
    obtain ⟨_, _, _, _, _, _, g, t, rfl, rfl, rfl⟩ := s.pop
    obtain ⟨_, _, _, _, _, _, d, v, rfl, rfl, rfl⟩ := t.pop
    obtain ⟨_, _, _, _, _, _, a, w, rfl, rfl, rfl⟩ := v.pop
    simp only [tran_apply]
    exact (experiment g (.push a (.push d w)) (by omega)).weaken (by omega)
termination_by m + n
decreasing_by all_goals omega

/-- A single observation, possibly with pending arguments, splits over the
hole. This claims no equality of the returned behaviors. -/
theorem observation {m i f} (u : Built m i f) (hi : i ≤ 1) (x y : Behavior) :
    f (x ⊔ y) = BOT ↔ f x = BOT ∧ f y = BOT := by
  rcases experiment u .nil hi with h | ⟨n, p, t, _, he⟩
  · exact ⟨fun e => ⟨(h _ x).mp e, (h _ y).mp e⟩, fun e => (h x _).mp e.left⟩
  · exact (he _).trans ((t.split rfl x y x y).trans (and_congr (he x).symm (he y).symm))

/-- An affine lambda-kappa context has the same observation law. -/
theorem observation_of_isAffine {t : LambdaKappa 1} (ht : t.IsAffine) (x y : Behavior) :
    let eval := fun z => LambdaKappa.denote (Fin.cases z Fin.elim0) t
    eval (x ⊔ y) = BOT ↔ eval x = BOT ∧ eval y = BOT := by
  obtain ⟨_, u⟩ := affine_denote (t := .lam t) ht Fin.elim0 (fun i => Fin.elim0 i)
  simpa only [id_eq, LambdaKappa.denote_lam_apply] using
    observation (u.ap .hole) (by decide) x y

private theorem Stack.fixed {n j p} (t : Stack n j p) (hj : j = 0) (x : Behavior) :
    p x = p BOT := by
  induction t with
  | nil => rfl
  | push a _ ih =>
    dsimp only
    rw [ih (by omega), a.fixed (by omega) x BOT]

private theorem Stack.closedPop {n p} (s : Stack n 0 p) :
    ∃ m r a q, Built m 0 (fun _ => a) ∧ Stack r 0 q ∧ n = m + r ∧
      p BOT = fun f => q BOT (f ⬝ a) := by
  obtain ⟨m, r, i, j, a, q, u, t, hn, hj, he⟩ := s.pop
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  have ha : a = fun _ => a BOT := funext fun x => u.fixed rfl x BOT
  exact ⟨m, r, a BOT, q, ha ▸ u, t, hn, by rw [he]⟩

private theorem Resolved.compare {n test} (h : Resolved n test) (x y : Behavior)
    (hyp : ∀ k, k < n → ∀ p, Stack k 0 p → (p BOT x ↔ p BOT y)) :
    test x ↔ test y := by
  rcases h with h | ⟨k, p, s, hk, he⟩
  · exact h x y
  rw [he, he, s.fixed rfl x, s.fixed rfl y]
  exact hyp k hk p s

/-! ## Church numerals -/

local notation "T" => (Algebra.denote Term.k : Behavior)
-- Each instruction is a pair of next states indexed by a Boolean.
local notation "L" => Algebra.pair F BOT
local notation "R" => Algebra.pair BOT T

private noncomputable def run (n : Nat) (f : Behavior) :=
  Algebra.denote (ChurchNumeral.numeral n).compile ⬝ f ⬝ T

private theorem start (f : Behavior) : run 0 f = T := by
  rw [run, ChurchNumeral.Tree.compile, LambdaKappa.denote_compile, ChurchNumeral.Tree.term_apply]
  rfl

private theorem step (n : Nat) (f : Behavior) : run (n + 1) f = f ⬝ run n f := by
  simp only [run, ChurchNumeral.Tree.compile, LambdaKappa.denote_compile, ChurchNumeral.Tree.term_apply]
  rfl

private theorem dead (n : Nat) : run (n + 2) L = BOT ∧ run (n + 2) R = BOT := by
  induction n with
  | zero =>
    simp only [step, start, Observation.Behavior.pair_apply, k_apply, falseSelector_apply, bot_apply, and_self]
  | succ n ih =>
    rw [step (n + 2), step (n + 2) R, ih.1, ih.2]
    simp only [Observation.Behavior.pair_apply, bot_apply, and_self]

private theorem alive (n : Nat) : run n (L ⊔ R) = T ∨ run n (L ⊔ R) = F := by
  induction n with
  | zero => exact .inl (start _)
  | succ n ih =>
    rw [step, sup_app, Observation.Behavior.pair_apply, Observation.Behavior.pair_apply]
    rcases ih with he | he
    · right
      rw [he, k_apply, k_apply, sup_bot_eq]
    · left
      rw [he, falseSelector_apply, falseSelector_apply, bot_sup_eq]

private theorem joined_ne_bot (n : Nat) : run n (L ⊔ R) ≠ BOT := by
  intro h
  have e := congrArg (fun a => a ⬝ TOP ⬝ TOP) h
  rcases alive n with he | he <;>
    simp only [he, k_apply, falseSelector_apply, bot_apply] at e <;> exact _root_.top_ne_bot e

/-- A nonlinear reader can distinguish a box containing a join from a
join of boxes. Thus the single-observation theorem cannot be strengthened
to an equality of behaviors. -/
theorem affine_box_not_preservesJoin :
    Affine (Algebra.denote .box) ∧ ¬ PreservesJoin (Algebra.denote .box) := by
  refine ⟨affineC.ap affineI, fun h => ?_⟩
  let reader := C ⬝ Algebra.denote (ChurchNumeral.numeral 2).compile ⬝ T
  have read (x : Behavior) : box x ⬝ reader = run 2 x := by
    rw [box_apply]
    exact tran_apply _ _ _
  have e := congrArg (fun a => a ⬝ reader) (h L R)
  change box (L ⊔ R) ⬝ reader = (box L ⊔ box R) ⬝ reader at e
  rw [sup_app, read, read, read, (dead 0).1, (dead 0).2, sup_idem] at e
  exact joined_ne_bot 2 e

theorem church_not_affine (n : Nat) :
    ¬ Affine (Algebra.denote (ChurchNumeral.numeral (n + 2)).compile) := by
  rintro ⟨_, u⟩
  exact joined_ne_bot (n + 2) ((observation ((u.ap .hole).ap .k) (by decide) L R).mpr (dead n))

/-- Among Church iterators, precisely zero and one admit affine representatives. -/
theorem church_affine_iff (n : Nat) :
    Affine (Algebra.denote (ChurchNumeral.numeral n).compile) ↔ n ≤ 1 := by
  match n with
  | 0 =>
    have h : (Algebra.denote (ChurchNumeral.numeral 0).compile : Behavior) = F := by
      apply Observation.Behavior.ext
      intro f
      apply Observation.Behavior.ext
      intro x
      rw [ChurchNumeral.Tree.compile, LambdaKappa.denote_compile, ChurchNumeral.Tree.term_apply,
        falseSelector_apply]
      rfl
    rw [h]
    exact iff_of_true (affineK.ap affineI) (by decide)
  | 1 =>
    have h : (Algebra.denote (ChurchNumeral.numeral 1).compile : Behavior) = I := by
      apply Observation.Behavior.ext
      intro f
      apply Observation.Behavior.ext
      intro x
      rw [ChurchNumeral.Tree.compile, LambdaKappa.denote_compile, ChurchNumeral.Tree.term_apply,
        Observation.Behavior.identity_apply]
      rfl
    rw [h]
    exact iff_of_true affineI (by decide)
  | n + 2 => exact iff_of_false (church_not_affine n) (by omega)

/-! ## Uniform sorting -/

private noncomputable def ones : Nat → Behavior → Behavior
  | 0, x => x
  | n + 1, x => inr (Algebra.pair K (ones n x))

/-- Each list constructor passes a pair to a closed handler. The pair in
turn passes K and the tail to another closed handler. Each handoff spends at
least one unit if the answer depends on the argument. K returns one unit. -/
private theorem cutoff (d : Nat) {n p} (s : Stack n 0 p) (hn : n < d) (x y : Behavior) :
    p BOT (ones d x) ↔ p BOT (ones d y) := by
  induction d generalizing n p with
  | zero => omega
  | succ d ih =>
    obtain ⟨_, _, _, _, _, t, rfl, he⟩ := s.closedPop
    obtain ⟨_, _, _, _, hc, v, rfl, he'⟩ := t.closedPop
    rw [he]
    dsimp only
    rw [he', ones, ones]
    dsimp only
    rw [inr_apply, inr_apply]
    have h := experiment hc (.push .hole v) (by decide)
    simp only [v.fixed rfl] at h
    apply h.compare
    intro k hk q w
    obtain ⟨_, _, selector, rest, f, z, rfl, hq⟩ := w.closedPop
    rw [hq]
    change rest BOT (Algebra.pair K (ones d x) ⬝ selector) ↔
      rest BOT (Algebra.pair K (ones d y) ⬝ selector)
    rw [Observation.Behavior.pair_apply, Observation.Behavior.pair_apply]
    have g := experiment f (.push .k (.push .hole z)) (by decide)
    simp only [z.fixed rfl] at g
    exact g.compare _ _ fun l hl _ u => ih u (by omega)

private theorem ones_bits (d : Nat) (xs : List Bool) :
    bits (List.replicate d true ++ xs) = ones d (bits xs) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, encodeList, ih, ones]
    rfl

/-- After a finite prefix of true bits, every suffix gives the same verdict. -/
theorem bounded_lookahead {m i f} (u : Built m i f) (hi : i ≤ 1) :
    ∃ d, ∀ xs ys : List Bool,
      f (bits (List.replicate d true ++ xs)) = BOT ↔
      f (bits (List.replicate d true ++ ys)) = BOT := by
  refine ⟨m + i, fun xs ys => ?_⟩
  rw [ones_bits, ones_bits]
  exact (experiment u .nil hi).compare _ _ fun _ hk _ t => cutoff _ t hk _ _

/-- These two equations alone are required by ascending Boolean sorting.
The two inputs have equal length. -/
theorem no_affine_sort {sort : Behavior} (hs : Affine sort)
    (allTrue : ∀ d, sort ⬝ bits (List.replicate d true ++ [true]) =
      bits (true :: List.replicate d true))
    (lastFalse : ∀ d, sort ⬝ bits (List.replicate d true ++ [false]) =
      bits (false :: List.replicate d true)) : False := by
  obtain ⟨_, u⟩ := hs
  -- Read the first bit with BOT for true and TOP for false.
  obtain ⟨d, hd⟩ := bounded_lookahead
    ((((((u.ap .hole).ap .bot).ap .i).ap .k).ap .bot).ap .top) (by decide)
  have h := hd [true] [false]
  simp only [id_eq] at h
  rw [allTrue, lastFalse, encodeList, encodeList, inr_apply, inr_apply,
    Observation.Behavior.identity_apply, Observation.Behavior.identity_apply,
    Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply, k_apply] at h
  change K ⬝ BOT ⬝ TOP = BOT ↔ falseSelector ⬝ BOT ⬝ TOP = BOT at h
  rw [k_apply, falseSelector_apply] at h
  exact _root_.top_ne_bot (h.mp rfl)

end Hstar.AffineData
