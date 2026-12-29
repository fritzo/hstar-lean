module

public import Hstar.Oracle.ScottCases
import Hstar.Oracle.CompletedOrder

/-! # Semantic faithfulness for every pair of case equations

The n-th iterate of the constructor represents n. Every subset of the
iterates has a zero-set representative. Formula evaluation therefore agrees
with full second-order semantics, including in open environments.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.Splits
open Basis Generation Power

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Hstar.Term.identity)
local notation "K" => embed (Algebra.denote Hstar.Term.k)

variable {z s k : Completion}
local notation "L" => Enumerated.language z s (fold k)
local notation "valAt" => run z s

theorem injective (h : Splits z s k) : Function.Injective (run z s) := by
  intro n m eq
  by_contra ne
  have t := h.probe_run n n
  rw [ite_eq_left rfl, eq, h.probe_run, ite_eq_right ne] at t
  exact Plotkin.idB_ne_bot (embedding.injective t.symm)

theorem represent (h : Splits z s k) (P : ℕ → Prop) :
    ∃ p, (fun n => app p (valAt n) = BOT) = P := by
  obtain ⟨p, hp⟩ := hasKernels_iff.mpr h.selectable.isolated (fun x => ∃ m, valAt m = x ∧ P m)
  refine ⟨p, funext fun n => propext ?_⟩
  rw [hp _ ⟨n, rfl⟩]
  exact ⟨by rintro ⟨m, he, hm⟩; exact h.injective he ▸ hm, fun hn => ⟨n, rfl, hn⟩⟩

theorem add_at (h : Splits z s k) (m n : ℕ) :
    app (app (L).add (valAt m)) (valAt n) = valAt (m + n) := by
  change app (app (concrete.foldWith (fold k) I (comp K s)) (valAt m)) (valAt n) = _
  induction n with
  | zero => rw [run, h.isFold.seed, identity_apply, Nat.add_zero]
  | succ n ih => rw [run, h.isFold.next, comp_apply, k_apply, ih, Nat.add_succ, run]

theorem mul_at (h : Splits z s k) (m n : ℕ) :
    app (app (L).mul (valAt m)) (valAt n) = valAt (m * n) := by
  change app (app (concrete.foldWith (fold k) (app K z) (L).add) (valAt m)) (valAt n) = _
  induction n with
  | zero => rw [run, h.isFold.seed, k_apply, Nat.mul_zero, run]
  | succ n ih => rw [run, h.isFold.next, ih, h.add_at, Nat.mul_succ]

/-- Match every variable, including arbitrary sets given by their extents. -/
structure Matches (z s k e : Completion) {Γ : Ctx} (ρ : Env Γ) : Prop where
  numbers : ∀ i : Var Γ .num, app (proj (Enumerated.language z s (fold k)) i) e = run z s (ρ i)
  sets : ∀ (i : Var Γ .sets) (n : ℕ),
    app (app (proj (Enumerated.language z s (fold k)) i) e) (run z s n) = BOT ↔ ρ i n

variable {Γ : Ctx} {e : Completion} {ρ : Env Γ}

theorem Matches.num (he : Matches z s k e ρ) (n : ℕ) :
    Matches z s k (pair (valAt n) e) (Power.push (s := .num) ρ n) := by
  constructor
  · intro i
    cases i with
    | here => exact hd_pair _ _
    | there i =>
      change app (comp (proj L i) concrete.tl) (pair _ _) = _
      rw [comp_apply, tl_pair]
      exact he.numbers i
  intro i m
  cases i with
  | there i =>
    change app (app (comp (proj L i) concrete.tl) (pair _ _)) _ = _ ↔ _
    rw [comp_apply, tl_pair]
    exact he.sets i m

theorem Matches.set (he : Matches z s k e ρ) (p : Completion) :
    Matches z s k (pair p e) (Power.push (s := .sets) ρ (fun n => app p (valAt n) = BOT)) := by
  constructor
  · intro i
    cases i with
    | there i =>
      change app (comp (proj L i) concrete.tl) (pair _ _) = _
      rw [comp_apply, tl_pair]
      exact he.numbers i
  intro i m
  cases i with
  | here =>
    change app (app concrete.hd (pair p e)) _ = _ ↔ _
    rw [hd_pair]
    rfl
  | there i =>
    change app (app (comp (proj L i) concrete.tl) (pair _ _)) _ = _ ↔ _
    rw [comp_apply, tl_pair]
    exact he.sets i m

theorem eval_term (h : Splits z s k) (he : Matches z s k e ρ) :
    (t : Power.Term Γ .num) → app (transNum L t) e = valAt (Power.eval ρ t)
  | .var i => by simp only [transNum, Power.eval]; exact he.numbers i
  | .zero => by simp only [transNum, Power.eval]; exact k_apply z e
  | .succ a => by
    simp only [transNum, Power.eval]
    change app (comp s (transNum L a)) e = _
    rw [comp_apply, h.eval_term he a]
    rfl
  | .add a b => by
    simp only [transNum, Power.eval]
    change app (concrete.bin (L).add (transNum L a) (transNum L b)) e = _
    rw [bin_at, h.eval_term he a, h.eval_term he b, h.add_at]
    rfl
  | .mul a b => by
    simp only [transNum, Power.eval]
    change app (concrete.bin (L).mul (transNum L a) (transNum L b)) e = _
    rw [bin_at, h.eval_term he a, h.eval_term he b, h.mul_at]
    rfl

private theorem all_numbers (h : Splits z s k) {φ : Completion} {P : Completion → Prop}
    (hp : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app ((L).allN φ) e) (∀ n, P (valAt n)) := by
  have hd := decodes_over (member_decodes (orbit_enumerates z s) h.selectable) hp
  have eq : (∀ x, (∃ n, valAt n = x) → P x) = (∀ n, P (valAt n)) := by
    apply propext
    exact ⟨fun f n => f _ ⟨n, rfl⟩, by rintro f _ ⟨n, rfl⟩; exact f n⟩
  rw [eq] at hd
  exact hd

theorem decode (h : Splits z s k) {Δ : Ctx} : (p : Pred Δ) → {a : Completion} → {σ : Env Δ} →
    Matches z s k a σ → Decodes (app (transPred L p) a) (Power.eval σ p)
  | .eq a b, e, ρ, he => by
    simp only [transPred, Power.eval]
    have hd := decodes_eq (transNum L a) (transNum L b) e
    rw [h.eval_term he a, h.eval_term he b, h.injective.eq_iff] at hd
    exact hd
  | .mem a (.var i), e, ρ, he => by
    simp only [transPred, Power.eval]
    have hd := decodes_mem (transNum L a) (proj L i) e
    rw [h.eval_term he a, he.sets] at hd
    exact hd
  | .mem a (.name q), e, ρ, he => by
    simp only [transPred, Power.eval]
    change Decodes (app (comp (transPred L q) (concrete.plug (transNum L a))) e) _
    rw [comp_apply, Basis.plug, push_at, h.eval_term he a, show app concrete.i e = e from identity_apply e]
    exact h.decode q (he.num _)
  | .bot, e, _, _ => by simp only [transPred, Power.eval]; exact decodes_fls e
  | .meet p q, _, _, he => by
    simp only [transPred, Power.eval]
    exact decodes_conj (h.decode p he) (h.decode q he)
  | .imp p q, e, _, he => by
    simp only [transPred, Power.eval]
    change Decodes (app (concrete.imp (transPred L p) (transPred L q)) e) _
    rw [imp_at]
    exact .imp (h.decode p he) (h.decode q he)
  | .all .num p, e, ρ, he => by
    simp only [transPred, Power.eval]
    have hf : concrete.Form Valid (transPred L p) := form_transPred h.closed p
    choose P hp using fun x => (form_iff _).mp hf (pair x e)
    have agree (n : ℕ) : P (valAt n) = Power.eval (Power.push (s := .num) ρ n) p :=
      Decodes.unique (hp _) (h.decode p (he.num n))
    have hd := h.all_numbers hp
    simp only [agree] at hd
    exact hd
  | .all .sets p, e, ρ, he => by
    simp only [transPred, Power.eval]
    let read := fun x n => app x (valAt n) = BOT
    have eq : (∀ x : Completion, Power.eval (Power.push (s := .sets) ρ (read x)) p) =
        (∀ t : ℕ → Prop, Power.eval (Power.push (s := .sets) ρ t) p) := by
      apply propext
      refine ⟨fun allSets t => ?_, fun allSets x => allSets (read x)⟩
      obtain ⟨x, hx⟩ := h.represent t
      rw [← hx]
      exact allSets x
    change Decodes (app (concrete.all (transPred L p)) e)
      (∀ t : ℕ → Prop, Power.eval (Power.push (s := .sets) ρ t) p)
    rw [all_at, ← eq]
    refine .all fun x => ?_
    rw [Cut.OpenModel.body_at]
    exact h.decode p (he.set x)

/-- Exact standard truth for closed sentences, with the full power set. -/
theorem faithful (h : Splits z s k) (q : Pred []) :
    Valid (transPred L q) ↔ Holds (Γ := []) (fun v => nomatch v) q := by
  apply valid_const_decode
  intro e
  exact h.decode q ⟨(fun v => nomatch v), (fun v => nomatch v)⟩

end Hstar.Observation.Completion.Shallow.Splits
