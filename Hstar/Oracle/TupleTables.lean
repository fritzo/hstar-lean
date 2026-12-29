module

public import Hstar.Oracle.TablePrograms
import Hstar.Oracle.CompletedOrder

/-! # Table coordinates and universal projection

The table has a fixed parameter environment and a varying tuple of
generated data. Scanning one coordinate uses exactly the orbit enumerator.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Power (Ctx)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)

/-- A right-nested tuple ending in the least behavior. -/
def Tuples (z s : Completion) : ℕ → Completion → Prop
  | 0, x => x = BOT
  | n+1, x => ∃ y t, Data z s y ∧ Tuples z s n t ∧ x = pair y t

/-- Append the parameter environment. -/
def splice : ℕ → Completion → Completion
  | 0, e => app K e
  | n+1, e => concrete.push concrete.hd (comp (splice n e) concrete.tl)

theorem splice_cons (n : ℕ) (x t e : Completion) :
    app (splice (n+1) e) (pair x t) = pair x (app (splice n e) t) := by
  rw [splice, push_at, hd_pair, comp_apply, tl_pair]

variable {M : Completion → Prop} {z s k x e t : Completion} {Γ : Ctx} {n : ℕ}

theorem ClosedPrograms.splice_mem (m : ClosedPrograms M) (he : M e) (n : ℕ) :
    M (splice n e) := by
  induction n with
  | zero => exact m.ap (m.finite _) he
  | succ n ih => exact m.push m.hd (m.compose ih m.tl)

theorem Tuples.fits (ht : Tuples z s n t) (he : Fits z s Γ e) :
    Fits z s (List.replicate n .num ++ Γ) (app (splice n e) t) := by
  induction n generalizing t with
  | zero => simpa only [List.replicate_zero, List.nil_append, splice, k_apply] using he
  | succ n ih =>
    obtain ⟨y,u,hy,hu,rfl⟩ := ht
    rw [List.replicate_succ, List.cons_append, splice_cons]
    exact (ih hu).push hy

theorem tuples_selectable (h : Splits z s k) (n : ℕ) : Selectable (Tuples z s n) := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨app K I, k_apply _ _, fun y hy ne => ?_⟩
    exact (ne ((show y = BOT from hy).trans (show x = BOT from hx).symm)).elim
  | succ n ih =>
    rintro _ ⟨x,t,hx,ht,rfl⟩
    obtain ⟨a,ha,offa⟩ := h.selectable x hx
    obtain ⟨b,hb,offb⟩ := ih t ht
    refine ⟨app (app S (comp a concrete.hd)) (comp b concrete.tl), ?_, ?_⟩
    · rw [subs_apply, comp_apply, comp_apply, hd_pair, tl_pair, ha, identity_apply, hb]
    rintro _ ⟨y,u,hy,hu,rfl⟩ ne
    rw [subs_apply, comp_apply, comp_apply, hd_pair, tl_pair]
    by_cases eq : y = x
    · subst y
      rw [ha, identity_apply, offb u hu (fun h => ne (h ▸ rfl))]
    rw [offa _ hy eq, bot_apply]

def scan (z s f : Completion) := comp (orbit z s) (app C (app Horn.curryConsumer f))

theorem scan_at (z s f t : Completion) :
    app (scan z s f) t = BOT ↔ ∀ x, Data z s x → app f (pair x t) = BOT := by
  rw [scan, comp_apply, orbit_at]
  simp only [tran_apply, Horn.curry_at]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact le_antisymm ((le_iSup _ i).trans_eq h) (embed_bot_le _)
  intro h
  exact le_antisymm (iSup_le fun i => (h _ ⟨i,rfl⟩).le) (embed_bot_le _)

theorem ClosedPrograms.scan_mem (m : ClosedPrograms M) (hz : M z) (hs : M s) (hx : M x) :
    M (scan z s x) := by
  have c : M Horn.curryConsumer :=
    m.ap (m.ap (m.finite _) (m.compose (m.finite _) (m.finite _))) (m.finite _)
  exact m.compose (m.enumeration hz hs) (m.ap (m.finite _) (m.ap c hx))

/-- One witness complements the entire relation on a finite product. -/
def TableComplements (M : Completion → Prop) (z s : Completion) :=
  ∀ (n : ℕ) (p : Completion), M p → ∃ q, M q ∧ ∀ t, Tuples z s n t →
    (app q t = BOT ↔ app p t ≠ BOT)

end Hstar.Observation.Completion.Reflection
