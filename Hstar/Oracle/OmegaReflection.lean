module

public import Hstar.Oracle.OmegaRows
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.QueryPrograms
public import Hstar.Oracle.LocalReflection
import Hstar.Oracle.ReflectedCollection

/-! # Countable models correct for every finite arithmetic formula

A subalgebra that retains witnesses to all finite exclusions supports a
countable family of truth rows satisfying the finite closure conditions.
For these examples the restricted set quantifiers agree with the full ones.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega

open Generation Shallow
open Shallow.Basis (concrete push_at)
open Power (Ctx Pred Env)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

def Elementary (M : Completion → Prop) (z s : Completion) :=
  ∀ {Γ : Ctx} (p : Pred Γ) (ρ : Env Γ), Power.Omega.Assignment (sets M z s) ρ →
    (Power.Omega.Holds (sets M z s) ρ p ↔ Power.Holds ρ p)

variable {M : Completion → Prop} {z s k : Completion} {Γ : Ctx}
local notation "A" => sets M z s

variable (m : ClosedPrograms M) (a : ∀ n, AccurateAt M n)
include m a

theorem internal_all {p : Query} {e : Completion} (mp : M p.body) (me : M e) :
    p.all.Accepts e ↔ ∀ y, M y → p.Accepts (pair y e) := by
  rw [Query.all_at]
  refine ⟨fun h y _ => h y,?_⟩
  intro v y
  by_contra hy
  let f := comp p.neg.body (concrete.push I (app K e))
  have mf : M f := m.compose (m.neg_mem mp) (m.push (m.finite _) (m.ap (m.finite _) me))
  have test (x : Completion) : Holds p.neg.rank (app f x) ↔ ¬ p.Accepts (pair x e) := by
    rw [show app f x = app p.neg.body (pair x e) by
      unfold f
      rw [comp_apply,push_at,identity_apply,k_apply]]
    exact Query.neg_at _ _
  obtain ⟨b,mb,hb⟩ := (accurate_iff m).mp a _ _ mf ⟨y,(test _).mpr hy⟩
  exact (test _).mp hb (v b mb)

variable (h : Splits z s k) (hz : M z) (hs : M s)
include h hz hs

theorem closed_rows (hc : Set.Countable (Set.ofPred M)) : ∃ R, Closed M z s R := by
  obtain ⟨table,onto⟩ := hc.exists_surjective ⟨BOT,m.finite _⟩
  let q : ℕ → Query := fun i => ⟨i.unpair.1,(table i.unpair.2).val⟩
  have inside (i : ℕ) : M (q i).body := (table _).property
  have index (p : Query) (hp : M p.body) : ∃ i, q i = p := by
    obtain ⟨j,hj⟩ := onto ⟨_,hp⟩
    exact ⟨Nat.pair p.rank j,by simp only [q,Nat.unpair_pair,hj]⟩
  refine ⟨fun i => (q i).Accepts,?_⟩
  constructor
  · intro f g mf mg
    obtain ⟨i,hi⟩ := index (.eq f g) (m.push mf mg)
    exact ⟨i,fun e _ => by simp only [hi,Query.eq_at]⟩
  · intro i f mf
    obtain ⟨j,hj⟩ := index ((q i).pull f) (m.pull_mem (inside i) mf)
    exact ⟨j,fun e _ => by simp only [hj,Query.pull_at]⟩
  · intro i j
    obtain ⟨k,hk⟩ := index ((q i).meet (q j)) (m.meet_mem (inside i) (inside j))
    exact ⟨k,fun e _ => by simp only [hk,Query.meet_at]⟩
  · intro i j
    obtain ⟨k,hk⟩ := index ((q i).imp (q j)) (m.imp_mem (inside i) (inside j))
    exact ⟨k,fun e _ => by simp only [hk,Query.imp_at]⟩
  · intro i
    obtain ⟨j,hj⟩ := index ((q i).over (orbit z s)) (m.over_mem (inside i) (m.enumeration hz hs))
    refine ⟨j,fun e _ => ?_⟩
    dsimp only
    rw [hj,Query.over_at _ (orbit_enumerates z s) h.selectable]
    exact ⟨fun u n => u _ ⟨n,rfl⟩,by rintro u _ ⟨n,rfl⟩; exact u n⟩
  · intro i
    obtain ⟨j,hj⟩ := index (q i).all (m.all_mem (inside i))
    refine ⟨j,fun e me => ?_⟩
    dsimp only
    rw [hj]
    exact internal_all m a (inside i) me
  intro i e me
  obtain ⟨p,mp,hp⟩ := reflected_collection h m hz hs (inside i) me ((accurate_iff m).mp a _)
  exact ⟨p,mp,fun n => hp _ ⟨n,rfl⟩⟩

variable (hk : M k)
include hk

theorem accurate_lower {Δ : Ctx} : (p : Pred Δ) → ∀ {e : Completion}, M e → ∀ {σ : Env Δ},
    Splits.Matches z s k e σ → ((lower z s k p).Accepts e ↔ Power.Omega.Holds A σ p)
  | .eq u v, _, _, _, he => by
    rw [lower_at h _ he]
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num,Power.eval]
  | .mem u (.var i), _, _, _, he => by
    rw [lower_at h _ he]
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num,Power.eval]
  | .mem u (.name p), _, me, _, he => by
    rw [lower,Query.pull_at,push_at,identity_apply,h.eval_term he]
    simp only [Power.Omega.Holds,Power.Omega.eval,Power.Omega.eval_num]
    exact accurate_lower p (m.pairing (run_mem hz (fun _ => m.ap hs) _) me) (he.num _)
  | .bot, _, _, _, he => lower_at h _ he
  | .meet p q, _, me, _, he => by
    rw [lower,Query.meet_at,accurate_lower p me he,accurate_lower q me he]
    rfl
  | .imp p q, _, me, _, he => by
    rw [lower,Query.imp_at,accurate_lower p me he,accurate_lower q me he]
    rfl
  | .all .num p, _, me, _, he => by
    rw [lower,Query.over_at _ (orbit_enumerates z s) h.selectable]
    constructor
    · exact fun t n _ => (accurate_lower p (m.pairing (run_mem hz (fun _ => m.ap hs) n) me)
        (he.num n)).mp (t _ ⟨n,rfl⟩)
    rintro t _ ⟨n,rfl⟩
    exact (accurate_lower p (m.pairing (run_mem hz (fun _ => m.ap hs) n) me)
      (he.num n)).mpr (t n trivial)
  | .all .sets p, _, me, σ, he => by
    rw [lower,internal_all m a (m.lower_mem hz hs hk p) me]
    change _ ↔ ∀ X : ℕ → Prop, A X → Power.Omega.Holds A (Power.push (s := .sets) σ X) p
    constructor
    · rintro t X ⟨x,mx,hx⟩
      subst X
      exact (accurate_lower p (m.pairing mx me) (he.set x)).mp (t _ mx)
    exact fun t x mx => (accurate_lower p (m.pairing mx me) (he.set x)).mpr
      (t (read z s x) ⟨x,mx,rfl⟩)

theorem elementary : Elementary M z s := by
  intro Δ p σ hσ
  obtain ⟨e,me,he⟩ := environment m hz hs k hσ
  exact (accurate_lower m a h hz hs hk p me he).symm.trans (lower_at h p he)

omit m a hz hs hk in
theorem reflect (b : ℕ → Completion) :
    ∃ (M : Set Completion) (R : Rows), M.Countable ∧ ClosedPrograms M ∧
      M z ∧ M s ∧ M k ∧ (∀ i, M (b i)) ∧ Closed M z s R ∧ Elementary M z s := by
  obtain ⟨N,hc,n,nb,nz,ns,nk,acc,_⟩ := small_collection h b
  obtain ⟨R,r⟩ := closed_rows n acc h nz ns hc
  exact ⟨N,R,hc,n,nz,ns,nk,nb,r,elementary n acc h nz ns nk⟩

end Hstar.Observation.Completion.Reflection.Omega
