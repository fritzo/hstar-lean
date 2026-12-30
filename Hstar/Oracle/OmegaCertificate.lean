module

public import Hstar.Oracle.OmegaReflection
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower

/-! # One completed witness to a countable model with truth rows

The first field enumerates the subalgebra. The second is a binary table
of observations on its indices. Their existential quantification is
non-uniform. Neither field needs a finite spelling.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega
open Generation Shallow
open Shallow.Basis (concrete hd_pair tl_pair)
open ClosedLambda (termOf denote_termOf)
local notation "Z" => embed (Algebra.denote Term.k)
local notation "N" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)
local notation "S" => embed (Algebra.denote Term.s)
local notation "J" => embed (Algebra.denote Term.j)

def digit := run Z N

theorem digit_eq (i : ℕ) : digit i = embed (PartrecCompiler.num i) := by
  unfold digit
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih,app_embed]; rfl

def number (x : Completion) := ∃ i, digit i = x

def entry (p j : Completion) := app (app concrete.hd p) j

def inside (p x : Completion) := ∃ j, number j ∧ entry p j = x

def lookup (p i x : Completion) :=
  ∃ j, number j ∧ entry p j = x ∧ app (app (app concrete.tl p) i) j = BOT

def rows (p : Completion) : Rows := fun i => lookup p (digit i)

def BaseClosed (p : Completion) :=
  inside p S ∧ inside p Z ∧ inside p J ∧ ∀ f x, inside p f → inside p x → inside p (app f x)

def Certificate (p : Completion) := BaseClosed p ∧ Closed (inside p) Z N (rows p)

def domain (p : Completion) := sets (inside p) Z N

variable {p : Completion}

theorem BaseClosed.terms (h : BaseClosed p) : ClosedPrograms (inside p) := by
  refine ⟨fun b => ?_,fun {_ _} => h.2.2.2 _ _⟩
  rw [← denote_termOf b]
  induction termOf b with
  | s => exact h.1
  | k => exact h.2.1
  | j => exact h.2.2.1
  | app x y i j =>
    change inside p (embed (Behavior.app (Algebra.denote x) (Algebra.denote y)))
    rw [← app_embed]
    exact h.2.2.2 _ _ i j

theorem inside_iff (p x : Completion) :
    inside p x ↔ ∃ j, entry p (digit j) = x := by
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem countable (p : Completion) : Set.Countable (Set.ofPred (domain p)) := by
  apply (Set.countable_range (fun n => read Z N (entry p (digit n)))).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,rfl⟩ := (inside_iff p x).mp hx
  exact ⟨n,rfl⟩

theorem Certificate.comprehension (h : Certificate p) : Power.Omega.Comprehension (domain p) :=
  let m := h.1.terms
  Omega.comprehension m (m.finite _) (m.finite _) (m.finite _) Splits.identity h.2

theorem Certificate.source (h : Certificate p) {Γ : Power.Ctx} {f : Power.Source.Formula Γ}
    (d : Power.Source.Proof [] f) (ρ : Power.Env Γ) (u : Power.Omega.Assignment (domain p) ρ) :
    Power.Omega.Holds (domain p) ρ f.encode :=
  Power.Omega.source _ h.comprehension d ρ u

theorem Closed.congr {M : Completion → Prop} {R T : Rows} (h : Closed M Z N R)
    (m : ClosedPrograms M) (e : ∀ i x, M x → (R i x ↔ T i x)) : Closed M Z N T := by
  have lift {P Q : Completion → Prop} (v : Has M R P) (a : ∀ x, M x → (P x ↔ Q x)) :
      Has M T Q := by
    obtain ⟨i,u⟩ := v
    exact ⟨i,fun x mx => ((e i x mx).symm.trans (u x mx)).trans (a x mx)⟩
  have md (n : ℕ) : M (run Z N n) := run_mem (m.finite _) (fun _ => m.ap (m.finite _)) _
  constructor
  · exact fun f g mf mg => lift (h.atom f g mf mg) (fun _ _ => .rfl)
  · exact fun i f mf => lift (h.pull i f mf) (fun _ mx => e i _ (m.ap mf mx))
  · exact fun i j => lift (h.meet i j) fun x mx => and_congr (e i x mx) (e j x mx)
  · exact fun i j => lift (h.imply i j) fun x mx => imp_congr (e i x mx) (e j x mx)
  · exact fun i => lift (h.numbers i) fun _ mx =>
      forall_congr' fun n => e i _ (m.pairing (md n) mx)
  · exact fun i => lift (h.programs i) fun _ mx =>
      forall_congr' fun _ => forall_congr' fun my => e i _ (m.pairing my mx)
  intro i x mx
  obtain ⟨q,mq,hq⟩ := h.collect i x mx
  exact ⟨q,mq,fun n => (hq n).trans (e i _ (m.pairing (md n) mx))⟩

/-- Assemble arbitrary countable data into one program by a shared table. -/
theorem tabulate (f : ℕ → Completion) : ∃ t, ∀ n, app t (digit n) = f n := by
  let row (i : ℕ) := app (app (embed (Algebra.denote Term.c))
    (Splits.probe (embed (Algebra.denote Term.identity)) i)) (f i)
  refine ⟨⨆ i, row i,fun n => ?_⟩
  rw [iSup_app_left]
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le n ?_)
  · unfold row
    rw [digit,tran_apply,Splits.identity.probe_run]
    split
    · subst i
      exact (identity_apply _).le
    rw [bot_apply]
    exact embed_bot_le _
  unfold row
  rw [digit,tran_apply,Splits.identity.probe_run,ite_eq_left rfl,identity_apply]

theorem pack {M : Set Completion} {R : Rows} (hc : M.Countable) (m : ClosedPrograms M)
    (r : Closed M Z N R) : ∃ p, Certificate p ∧ inside p = M := by
  obtain ⟨a,ha⟩ := hc.exists_surjective ⟨BOT,m.finite _⟩
  obtain ⟨t,ht⟩ := tabulate fun n => (a n).val
  obtain ⟨u,hu⟩ := tabulate fun i => Kernel.reprSet {j | R i (a j).val}
  let q := pair t u
  have at_q (n : ℕ) : entry q (digit n) = (a n).val := by
    rw [entry,hd_pair,ht]
  have eq : inside q = M := by
    funext x
    apply propext
    rw [inside_iff]
    constructor
    · rintro ⟨n,rfl⟩
      rw [at_q]
      exact (a n).property
    intro mx
    obtain ⟨n,hn⟩ := ha ⟨x,mx⟩
    exact ⟨n,by rw [at_q,hn]⟩
  refine ⟨q,⟨?_,?_⟩,eq⟩
  · rw [BaseClosed,eq]
    exact ⟨m.finite _,m.finite _,m.finite _,fun _ _ => m.ap⟩
  rw [eq]
  apply r.congr m
  intro i x mx
  have obs (j : ℕ) :
      app (app (app concrete.tl q) (digit i)) (digit j) = BOT ↔ R i (a j).val := by
    rw [tl_pair,hu,digit_eq j]
    change j ∈ Kernel.extent (Kernel.reprSet {j | R i (a j).val}) ↔ _
    rw [Kernel.extent_repr]
    rfl
  constructor
  · intro h
    obtain ⟨j,hj⟩ := ha ⟨x,mx⟩
    exact ⟨_,⟨j,rfl⟩,by rw [at_q,hj],(obs j).mpr (by rw [hj]; exact h)⟩
  rintro ⟨_,⟨j,rfl⟩,rfl,hj⟩
  rw [at_q]
  exact (obs j).mp hj

theorem exists_elementary (x : Completion) :
    ∃ p, Certificate p ∧ inside p x ∧ Elementary (inside p) Z N := by
  obtain ⟨M,R,hc,m,_,_,_,b,r,a⟩ := reflect Splits.identity (fun _ => x)
  obtain ⟨p,hp,eq⟩ := pack hc m r
  exact ⟨p,hp,by rw [eq]; exact b 0,eq.symm ▸ a⟩

end Hstar.Observation.Completion.Reflection.Omega
