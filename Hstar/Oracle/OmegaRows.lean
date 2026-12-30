module

public import Hstar.Oracle.OmegaSemantics
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TablePrograms
import Hstar.Oracle.QueryPrograms

/-! # A finite list of conditions ensuring an omega-model of second-order arithmetic

A countable family of rows records predicates on a subalgebra of programs.
Truth at the selected programs is all that matters. The last condition
requires slices of the rows to have names in that same subalgebra.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega
open Generation Shallow
open Power (Ctx Pred Env)
open Shallow.Basis (concrete push_at)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "S" => embed (Algebra.denote Term.s)
local notation "I" => embed (Algebra.denote Term.identity)

def read (z s p : Completion) (n : ℕ) := app p (run z s n) = BOT

def sets (M : Completion → Prop) (z s : Completion) : Power.Omega.Domain :=
  fun X => ∃ p, M p ∧ read z s p = X

abbrev Rows := ℕ → Completion → Prop

def Has (M : Completion → Prop) (R : Rows) (P : Completion → Prop) :=
  ∃ i, ∀ e, M e → (R i e ↔ P e)

structure Closed (M : Completion → Prop) (z s : Completion) (R : Rows) : Prop where
  atom : ∀ f g, M f → M g → Has M R (fun e => app f e = app g e)
  pull : ∀ i f, M f → Has M R (fun e => R i (app f e))
  meet : ∀ i j, Has M R (fun e => R i e ∧ R j e)
  imply : ∀ i j, Has M R (fun e => R i e → R j e)
  numbers : ∀ i, Has M R (fun e => ∀ n, R i (pair (run z s n) e))
  programs : ∀ i, Has M R (fun e => ∀ x, M x → R i (pair x e))
  collect : ∀ i e, M e → ∃ p, M p ∧ ∀ n, read z s p n ↔ R i (pair (run z s n) e)

variable {M : Completion → Prop} {z s k : Completion} {R : Rows}
  {Γ : Ctx} {ρ : Env Γ}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "A" => sets M z s

theorem environment (m : ClosedPrograms M) (hz : M z) (hs : M s) (k : Completion)
    (hρ : Power.Omega.Assignment A ρ) :
    ∃ e, M e ∧ Splits.Matches z s k e ρ := by
  induction Γ with
  | nil => exact ⟨_,m.finite ⊥,⟨(fun i => nomatch i),(fun i => nomatch i)⟩⟩
  | cons b Γ ih =>
    let tail : Env Γ := fun i => ρ (.there i)
    obtain ⟨e,me,he⟩ := ih (ρ := tail) (fun i => hρ (.there i))
    have eq : (fun {_} i => Power.push tail (ρ (.here (s := b))) i) =
        (fun {t} (i : Power.Var (b :: Γ) t) => ρ i) := by
      funext t i
      cases i <;> rfl
    rw [← eq]
    cases b with
    | num =>
      exact ⟨_,m.pairing (run_mem hz (fun _ => m.ap hs) _) me,he.num _⟩
    | sets =>
      obtain ⟨p,mp,hp⟩ : A (ρ .here) := hρ .here
      rw [← hp]
      exact ⟨_,m.pairing mp me,he.set p⟩

variable (m : ClosedPrograms M) (hz : M z) (hs : M s) (hk : M k) (h : Splits z s k)
  (r : Closed M z s R)
include m hz hs hk h r

theorem represented {Δ : Ctx} : (p : Pred Δ) → ∃ i, ∀ e, M e → ∀ σ : Env Δ,
    Splits.Matches z s k e σ → (R i e ↔ Power.Omega.Holds A σ p)
  | .eq a b => by
    obtain ⟨i,hi⟩ := r.atom _ _ (m.datumTerm_mem hz hs hk a) (m.datumTerm_mem hz hs hk b)
    refine ⟨i,fun e me σ u => ?_⟩
    refine (hi _ me).trans ?_
    dsimp only
    rw [h.eval_term u,h.eval_term u,h.injective.eq_iff]
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num]
  | .mem a (.var j) => by
    obtain ⟨i,hi⟩ := r.atom _ _ (m.ap (m.ap (m.finite (Algebra.denote Term.s))
      (m.field (z := z) (s := s) (k := k) (fieldProj j))) (m.datumTerm_mem hz hs hk a))
      (m.finite ⊥)
    refine ⟨i,fun e me σ u => ?_⟩
    refine (hi _ me).trans ?_
    dsimp only
    rw [subs_apply,bot_apply,h.eval_term u,u.sets]
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num]
  | .mem a (.name q) => by
    obtain ⟨i,hi⟩ := represented q
    have mp := m.push (m.datumTerm_mem hz hs hk a) (m.finite (Algebra.denote Term.identity))
    obtain ⟨j,hj⟩ := r.pull i _ mp
    refine ⟨j,fun e me σ u => ?_⟩
    refine (hj _ me).trans ((hi _ (m.ap mp me)
      (Power.push (s := .num) σ (Power.eval σ a)) ?_).trans ?_)
    · rw [push_at,identity_apply,h.eval_term u]
      exact u.num _
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num]
  | .bot => by
    obtain ⟨i,hi⟩ := r.atom _ _ (m.finite ⊥) (m.finite (Top.top : Behavior))
    refine ⟨i,fun e me σ _ => ?_⟩
    refine (hi _ me).trans ?_
    dsimp only
    rw [bot_apply,top_apply]
    exact iff_of_false (fun eq => Behavior.bot_ne_top (embedding.injective eq)) id
  | .meet p q => by
    obtain ⟨i,hi⟩ := represented p
    obtain ⟨j,hj⟩ := represented q
    obtain ⟨k,hk⟩ := r.meet i j
    exact ⟨k,fun e me σ u => (hk e me).trans (and_congr (hi e me σ u) (hj e me σ u))⟩
  | .imp p q => by
    obtain ⟨i,hi⟩ := represented p
    obtain ⟨j,hj⟩ := represented q
    obtain ⟨k,hk⟩ := r.imply i j
    exact ⟨k,fun e me σ u => (hk e me).trans (imp_congr (hi e me σ u) (hj e me σ u))⟩
  | .all .num p => by
    obtain ⟨i,hi⟩ := represented p
    obtain ⟨j,hj⟩ := r.numbers i
    refine ⟨j,fun e me σ u => (hj e me).trans ?_⟩
    constructor
    · exact fun t n _ => (hi _ (m.pairing (run_mem hz (fun _ => m.ap hs) n) me) _
        (u.num n)).mp (t n)
    exact fun t n => (hi _ (m.pairing (run_mem hz (fun _ => m.ap hs) n) me) _
      (u.num n)).mpr (t n trivial)
  | .all .sets p => by
    obtain ⟨i,hi⟩ := represented p
    obtain ⟨j,hj⟩ := r.programs i
    refine ⟨j,fun e me σ u => (hj e me).trans ?_⟩
    constructor
    · intro t
      change ∀ X : ℕ → Prop, A X → Power.Omega.Holds A (Power.push (s := .sets) σ X) p
      rintro X ⟨x,mx,hx⟩
      subst X
      exact (hi _ (m.pairing mx me) _ (u.set x)).mp (t x mx)
    exact fun t x mx => (hi _ (m.pairing mx me) _ (u.set x)).mpr (t (read z s x) ⟨x,mx,rfl⟩)

theorem comprehension : Power.Omega.Comprehension A := by
  intro Δ p σ hσ
  obtain ⟨i,hi⟩ := represented m hz hs hk h r p
  obtain ⟨e,me,he⟩ := environment m hz hs k hσ
  obtain ⟨q,mq,hq⟩ := r.collect i e me
  exact ⟨q,mq,funext fun n => propext ((hq n).trans
    (hi _ (m.pairing (run_mem hz (fun _ => m.ap hs) n) me) _ (he.num n)))⟩

theorem source {p : Power.Source.Formula Γ} (d : Power.Source.Proof [] p)
    (hρ : Power.Omega.Assignment A ρ) : Power.Omega.Holds A ρ p.encode :=
  Power.Omega.source A (comprehension m hz hs hk h r) d ρ hρ

end Hstar.Observation.Completion.Reflection.Omega
