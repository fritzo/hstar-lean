module

public import Hstar.Oracle.OrderTests
public import Hstar.Oracle.ChurchReadback
import Hstar.Oracle.Total
import Hstar.Oracle.HornDetachment
import Hstar.Oracle.CompletedOrder

/-! # Impredicative quantification over single order comparisons -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.OrderTests
open SystemF
open SystemF.Certificate (Rel Derives project val church run run_zero run_succ natTy)
open ClosedLambda

local notation "ap" => Behavior.app
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "R" => (Algebra.denote Term.inr : Behavior)

/-- Variables range over pairs of completed terms. All operations on programs
inside a test are ordinary applications. -/
def interp {n : ℕ} (ρ : Fin n → Test) : Ty n → Rel
  | .var i => (ρ i).holds
  | .arr a b => Certificate.arrow (interp ρ a) (interp ρ b)
  | .all b => fun f g => ∀ p : Test, interp (Fin.cases p ρ) b f g

theorem named {n : ℕ} (ρ : Fin n → Test) (a : Ty n) : Named (interp ρ a) := by
  induction a with
  | var i => exact ⟨ρ i, fun _ _ => Iff.rfl⟩
  | arr _ _ _ ih => exact arrow _ (ih ρ)
  | all _ ih => exact intersection _ fun p => ih (Fin.cases p ρ)

theorem rename {n m : ℕ} (a : Ty n) (σ : Fin n → Fin m) (ρ : Fin m → Test) :
    interp ρ (a.rename σ) = interp (fun i => ρ (σ i)) a := by
  induction a generalizing m with
  | var i => rfl
  | arr _ _ ha hb => simp only [Ty.rename, interp, ha, hb]
  | all b ih =>
    funext f g
    simp only [Ty.rename, interp, ih]
    apply propext
    apply forall_congr'
    intro r
    have he : (fun i => Fin.cases r ρ (liftRenaming σ i)) =
        Fin.cases r (fun i => ρ (σ i)) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i
    rw [he]

theorem subst {n m : ℕ} (a : Ty n) (σ : Fin n → Ty m) (ρ : Fin m → Test)
    (δ : Fin n → Test) (hd : ∀ i, (δ i).holds = interp ρ (σ i)) :
    interp ρ (a.subst σ) = interp δ a := by
  induction a generalizing m with
  | var i => exact (hd i).symm
  | arr _ _ ha hb => simp only [Ty.subst, interp, ha σ ρ δ hd, hb σ ρ δ hd]
  | all b ih =>
    funext f g
    simp only [Ty.subst, interp]
    apply propext
    apply forall_congr'
    intro r
    have e := ih (Ty.liftSubst σ) (Fin.cases r ρ) (Fin.cases r δ) (by
      intro i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Ty.liftSubst, Fin.cases_succ, rename, hd])
    rw [e]

/-- Instantiate with any type, including the universal type being eliminated. -/
theorem specialize {n : ℕ} (b : Ty (n + 1)) (a : Ty n) (ρ : Fin n → Test)
    {f g : Behavior} (h : interp ρ (.all b) f g) : interp ρ (b.instantiate a) f g := by
  obtain ⟨p,hp⟩ := named ρ a
  rw [Ty.instantiate, subst b _ ρ (Fin.cases p ρ) (by
    intro i
    refine Fin.cases (funext fun x => funext fun y => propext (hp x y)) (fun j => ?_) i
    simp only [Fin.cases_succ, interp])]
  exact h p

def Related {n m : ℕ} (Γ : Fin m → Ty n) (ρ : Fin n → Test) (e d : Behavior) : Prop :=
  ∀ i, interp ρ (Γ i) (ap (val (project i)) e) (ap (val (project i)) d)

theorem fundamental {n m : ℕ} {Γ : Fin m → Ty n} {p : Behavior} {a : Ty n}
    (h : Derives Γ p a) (ρ : Fin n → Test) (e d : Behavior) (he : Related Γ ρ e d) :
    interp ρ a (ap p e) (ap p d) := by
  induction h generalizing e d with
  | head => exact he 0
  | drop _ ih =>
    rw [Behavior.comp_apply, Behavior.comp_apply]
    apply ih
    intro i
    have hi := he i.succ
    simp only [Fin.cases_succ, Certificate.project_succ] at hi
    exact hi
  | bind _ ih =>
    intro x y hxy
    rw [Certificate.bind_apply, Certificate.bind_apply]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [project, Fin.cases_zero, Certificate.head_pair]
      exact hxy
    simp only [Fin.cases_succ, Certificate.project_succ, Certificate.tail_pair]
    exact he j
  | apply _ _ hf hx =>
    have hs (f g x : Behavior) : ap (ap (ap S f) g) x =
        ap (ap f x) (ap g x) := Algebra.s_apply _ _ _
    rw [hs, hs]
    exact hf ρ e d he _ _ (hx ρ e d he)
  | generalize _ ih =>
    intro r
    apply ih
    intro i
    simp only [rename, Fin.cases_succ]
    exact he i
  | specialize a _ ih => exact specialize _ a ρ (ih ρ e d he)

theorem empty (f g : Behavior) : ¬ interp Fin.elim0 (.all (.var 0)) f g := by
  intro h
  have he := (gate_iff _ _ _).mp (h (gate (embed ⊥)))
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) he))

open PartrecCompiler (num)
open TestingLogic.Testable (natType natTest)
local notation "P" => (Algebra.denote Term.pair : Behavior)

/-- Equality as a single order test, with no loss of correlation. -/
def both (p q : Behavior) : Behavior :=
  lam2 (cst P ⋆ (cst p ⋆ v1 ⋆ v0) ⋆ (cst q ⋆ v1 ⋆ v0))

theorem both_apply (p q x y : Behavior) :
    read (embed (both p q)) x y = pair (embed (ap (ap p x) y)) (embed (ap (ap q x) y)) := by
  simp only [read, pair, app_embed]
  unfold both
  beta

def equalizer (p q : Behavior) : Test := ⟨embed (both p q), embed (both q p)⟩

theorem equalizer_iff (p q x y : Behavior) :
    (equalizer p q).holds x y ↔ ap (ap p x) y = ap (ap q x) y := by
  simp only [Test.holds, equalizer, both_apply, Horn.pair_order, embed_le_iff, le_antisymm_iff]

def converse (p : Test) : Test :=
  ⟨app (embed (Algebra.denote Term.c)) p.lhs, app (embed (Algebra.denote Term.c)) p.rhs⟩

theorem converse_iff (p : Test) (x y : Behavior) : (converse p).holds x y ↔ p.holds y x := by
  simp only [Test.holds, converse, read, tran_apply]

/-- The right experiment supplies the count. The left experiment can be arbitrary. -/
def record : Behavior := lam2 (cst P ⋆ (cst P ⋆ v0 ⋆ cst I) ⋆ v1)

def replay (f z : Behavior) : Behavior :=
  lam2 (cst P ⋆ (cst P ⋆ (cst natType ⋆ v0) ⋆ (cst natTest ⋆ v0)) ⋆
    (cst Certificate.toChurch ⋆ v0 ⋆ cst f ⋆ cst z))

def graph (f z : Behavior) := equalizer record (replay f z)

private theorem pair_eq (x y u v : Behavior) :
    ap (ap P x) y = ap (ap P u) v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have he : pair (embed x) (embed y) = pair (embed u) (embed v) := by
      simp only [pair, app_embed, h]
    have e := (Horn.pair_order _ _ _ _).mp he.le
    have d := (Horn.pair_order _ _ _ _).mp he.ge
    exact ⟨embedding.injective (le_antisymm e.1 d.1), embedding.injective (le_antisymm e.2 d.2)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem graph_iff (f z x y : Behavior) :
    (graph f z).holds x y ↔ ∃ n, x = run (church n) f z ∧ y = num n := by
  rw [graph, equalizer_iff]
  have h1 : ap (ap record x) y = ap (ap P (ap (ap P y) I)) x := by unfold record; beta
  have h2 : ap (ap (replay f z) x) y =
      ap (ap P (ap (ap P (ap natType y)) (ap natTest y))) (run (ap Certificate.toChurch y) f z) := by
    unfold replay run
    beta
  rw [h1, h2, pair_eq, pair_eq]
  have ht : (y = ap natType y ∧ I = ap natTest y) ↔ ∃ n, y = num n := by
    simp only [← Reach.numeral_eq]
    exact (and_congr eq_comm eq_comm).trans (TestingLogic.Testable.nat_total_iff y)
  rw [ht]
  constructor
  · rintro ⟨⟨n,rfl⟩,rfl⟩
    exact ⟨n, by rw [Certificate.toChurch_num], rfl⟩
  rintro ⟨n,rfl,rfl⟩
  exact ⟨⟨n,rfl⟩, by rw [Certificate.toChurch_num]⟩

theorem graph_step (f z : Behavior) :
    Certificate.arrow (graph f z).holds (graph f z).holds f R := by
  intro x y h
  obtain ⟨n,rfl,rfl⟩ := (graph_iff _ _ _ _).mp h
  exact (graph_iff _ _ _ _).mpr ⟨n+1, (run_succ n f z).symm, rfl⟩

theorem graph_base (f z : Behavior) : (graph f z).holds z K :=
  (graph_iff _ _ _ _).mpr ⟨0,(run_zero f z).symm,rfl⟩

theorem orbit {a b : Behavior} (h : interp Fin.elim0 natTy a b) (f z : Behavior) :
    ∃ n, run a f z = run (church n) f z ∧ run b R K = num n :=
  (graph_iff _ _ _ _).mp (h (graph f z) f R (graph_step f z) z K (graph_base f z))

theorem symmetric {a b : Behavior} (h : interp Fin.elim0 natTy a b) :
    interp Fin.elim0 natTy b a := by
  intro p f g hfg x y hxy
  exact (converse_iff p _ _).mp (h (converse p) g f
    (fun u v hv => (converse_iff p _ _).mpr (hfg v u ((converse_iff p _ _).mp hv)))
    y x ((converse_iff p _ _).mpr hxy))

private theorem uniq {m n : ℕ} (h : num m = num n) : m = n := by
  have e : TestingLogic.Testable.numeral m = TestingLogic.Testable.numeral n := by
    rwa [Reach.numeral_eq, Reach.numeral_eq]
  exact GuardedExport.Ty.encode_discrete .nat m n e.le

theorem exact_left {a b : Behavior} (h : interp Fin.elim0 natTy a b) {n : ℕ}
    (hb : run b R K = num n) : a = church n := by
  apply Behavior.ext
  intro f
  apply Behavior.ext
  intro x
  obtain ⟨m,he,hn⟩ := orbit h f x
  rw [uniq (hn.symm.trans hb)] at he
  exact he

theorem natural_iff (a b : Behavior) :
    interp Fin.elim0 natTy a b ↔ ∃ n, a = church n ∧ b = church n := by
  constructor
  · intro h
    obtain ⟨n,ha,hb⟩ := orbit h R K
    exact ⟨n,exact_left h hb,exact_left (symmetric h) (ha.trans (Certificate.decode n))⟩
  rintro ⟨n,rfl,rfl⟩ p
  exact Certificate.church_related n p.holds

theorem endo_iff (f : Behavior) :
    interp Fin.elim0 (.arr natTy natTy) f f ↔ Church.Total (embed f) := by
  rw [Church.total_iff]
  constructor
  · intro h n
    obtain ⟨m,e,_⟩ := (natural_iff _ _).mp
      (h _ _ ((natural_iff _ _).mpr ⟨n,rfl,rfl⟩))
    exact ⟨m,(app_embed _ _).trans (congrArg embed e)⟩
  rintro h x y he
  obtain ⟨n,rfl,rfl⟩ := (natural_iff _ _).mp he
  obtain ⟨m,hm⟩ := h n
  have e := embedding.injective ((app_embed _ _).symm.trans hm)
  exact (natural_iff _ _).mpr ⟨m,e,e⟩

theorem canary {t : Tm 0 0} (h : HasType Fin.elim0 t (.arr natTy natTy)) :
    Church.Total (embed (Certificate.close (val (Certificate.erase t)))) :=
  (endo_iff _).mp (fundamental (Certificate.translate h) Fin.elim0 I I (fun i => Fin.elim0 i))

end Hstar.Observation.Completion.OrderTests
