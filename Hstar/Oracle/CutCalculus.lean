module

public import Hstar.Oracle.CutArithmetic
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Finite rules for zero implications in the untyped language

A context records which slots must be numbers (true) or merely nonzero
(false). The cut rules concern a single application at any operand.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Cut
open Raw
local notation "BOT" => embed (⊥ : Behavior)

abbrev Context := List Bool

def Slot (b : Bool) (x : Completion) := if b then number x else x ≠ BOT

def Admits (Γ : Context) (ρ : Store) := ∀ i b, Γ[i]? = some b → Slot b (ρ i)

theorem Admits.consHead {Γ : Context} {ρ : Store} (h : Admits Γ ρ)
    {x : Completion} {b : Bool} (hx : Slot b x) : Admits (b :: Γ) (cons x ρ) := by
  rintro (_ | n) t ht
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
    exact ht ▸ hx
  · exact h n t ht

variable {Γ : Context} {b : Bool} {p q r a : Raw} {ρ : Store}

theorem quant_iff (ρ : Store) (b : Bool) (p : Raw) :
    run ρ (quant b p) = BOT ↔ ∀ x, Slot b x → run (cons x ρ) p = BOT := by
  cases b
  · exact all_iff _ _
  rw [show quant true p = p.allNat from rfl, allNat_iff]
  simp only [Slot, ↓reduceIte, number_iff]
  exact ⟨fun h _ ⟨n,e⟩ => e.symm ▸ h n, fun h n => h _ ⟨n,rfl⟩⟩

def row (a : Raw) := ap (.lit .row) a
def ins (p : Raw) := p.ren (up Nat.succ)
def diff (a b : Raw) := ap (row a) b
def deny (p : Raw) := p.imp .absurd
def ext (a : Raw) := a.shift.ap (.var 0)

theorem run_ins (p : Raw) (x y : Completion) (ρ : Store) :
    run (cons x (cons y ρ)) (ins p) = run (cons x ρ) p := by
  rw [ins, run_ren]
  congr 1
  funext i; cases i <;> rfl

theorem run_row {a : Raw} {n : ℕ} (h : run ρ a = numeral n) (m : ℕ) :
    app (run ρ (row a)) (numeral m) = BOT ↔ n ≠ m := by
  rw [row, run, h, run, numeral, numeral, app_embed, app_embed]
  change embed (Behavior.app (Behavior.app PartrecCompiler.eqC _) _) = BOT ↔ _
  rw [PartrecCompiler.eq_num]
  split
  · exact iff_of_false (fun e => Plotkin.idB_ne_bot (embedding.injective e)) (by simp_all)
  · exact iff_of_true rfl (by assumption)

inductive Fits (Γ : Context) : Bool → Raw → Type where
  | var (n : ℕ) (b : Bool) : Γ[n]? = some b → Fits Γ b (.var n)
  | zero : Fits Γ true .zero
  | succ {a : Raw} : Fits Γ true a → Fits Γ true a.succ
  | add {a b : Raw} : Fits Γ true a → Fits Γ true b → Fits Γ true (a.add b)
  | mul {a b : Raw} : Fits Γ true a → Fits Γ true b → Fits Γ true (a.mul b)
  | collect (p : Raw) : Fits Γ false p.collect
  | row {a : Raw} : Fits Γ true a → Fits Γ false (Cut.row a)

theorem Fits.sound (d : Fits Γ b a) (h : Admits Γ ρ) : Slot b (run ρ a) := by
  induction d with
  | var n b hv => exact h n b hv
  | zero => exact (number_iff _).mpr ⟨0,rfl⟩
  | succ _ i =>
    obtain ⟨n,hn⟩ := (number_iff _).mp i
    exact (number_iff _).mpr ⟨_,run_succ hn⟩
  | add _ _ i j =>
    obtain ⟨m,hm⟩ := (number_iff _).mp i
    obtain ⟨n,hn⟩ := (number_iff _).mp j
    exact (number_iff _).mpr ⟨_,run_add hm hn⟩
  | mul _ _ i j =>
    obtain ⟨m,hm⟩ := (number_iff _).mp i
    obtain ⟨n,hn⟩ := (number_iff _).mp j
    exact (number_iff _).mpr ⟨_,run_mul hm hn⟩
  | collect p => rw [run_collect]; exact name_ne _
  | row _ i =>
    obtain ⟨n,hn⟩ := (number_iff _).mp i
    intro he
    exact (run_row hn n).mp (by rw [he, bot_apply]) rfl

theorem Fits.natural (d : Fits Γ true a) (h : Admits Γ ρ) :
    ∃ n, run ρ a = numeral n := (number_iff _).mp (d.sound h)

def progress (a : Raw) :=
  (a.ap .zero).imp ((allNat ((ext a).imp (a.shift.ap (.succ (.var 0))))).imp (allNat (ext a)))

inductive Seq : Context → Raw → Raw → Type where
  | refl {Γ : Context} (p : Raw) : Seq Γ p p
  | trans {Γ : Context} {p q r : Raw} : Seq Γ p q → Seq Γ q r → Seq Γ p r
  | high {Γ : Context} (p : Raw) : Seq Γ p .unit
  | low {Γ : Context} (p : Raw) : Seq Γ .absurd p
  | left {Γ : Context} (p q : Raw) : Seq Γ (p.both q) p
  | right {Γ : Context} (p q : Raw) : Seq Γ (p.both q) q
  | join {Γ : Context} {p q r : Raw} : Seq Γ p q → Seq Γ p r → Seq Γ p (q.both r)
  | curry {Γ : Context} {p q r : Raw} : Seq Γ (p.both q) r → Seq Γ p (q.imp r)
  | uncurry {Γ : Context} {p q r : Raw} : Seq Γ p (q.imp r) → Seq Γ (p.both q) r
  | classical {Γ : Context} (p : Raw) : Seq Γ (deny (deny p)) p
  | lift {Γ : Context} {p q : Raw} (b : Bool) : Seq Γ p q → Seq (b :: Γ) p.shift q.shift
  | adj {Γ : Context} {b : Bool} {p q : Raw} : Seq (b :: Γ) p.shift q → Seq Γ p (quant b q)
  | inst {Γ : Context} {b : Bool} {a : Raw} (p : Raw) : Fits Γ b a → Seq Γ (quant b p) (p.inst a)
  | counit {Γ : Context} {b : Bool} (p : Raw) : Seq (b :: Γ) (quant b p).shift p
  | probe {Γ : Context} {r : Raw} (a p : Raw) : Seq Γ (p.bind.ap a) ((p.inst r).imp (r.ap a))
  | bound {Γ : Context} {p q : Raw} (a : Raw) : Seq (false :: Γ) (q.shift.both p) ((var 0).ap a.shift) →
      Seq Γ q (p.bind.ap a)
  | apart {Γ : Context} (p : Raw) : Seq (true :: true :: Γ)
      ((deny p).shift.both (ins p)) (diff (var 1) (var 0))
  | diagonal {Γ : Context} : Seq (true :: Γ) (diff (var 0) (var 0)) .absurd
  | eqRefl {Γ : Context} (a : Raw) : Seq Γ .unit (a.eq a)
  | replace {Γ : Context} (a b p : Raw) : Seq Γ ((a.eq b).both (p.inst b)) (p.inst a)
  | disjoint {Γ : Context} {a : Raw} : Fits Γ true a → Seq Γ (a.succ.eq .zero) .absurd
  | injective {Γ : Context} {p q : Raw} : Fits Γ true p → Fits Γ true q → Seq Γ (p.succ.eq q.succ) (p.eq q)
  | addZ {Γ : Context} {a : Raw} : Fits Γ true a → Seq Γ .unit ((a.add .zero).eq a)
  | addS {Γ : Context} {p q : Raw} : Fits Γ true p → Fits Γ true q → Seq Γ .unit ((p.add q.succ).eq (p.add q).succ)
  | mulZ {Γ : Context} {a : Raw} : Fits Γ true a → Seq Γ .unit ((a.mul .zero).eq .zero)
  | mulS {Γ : Context} {p q : Raw} : Fits Γ true p → Fits Γ true q → Seq Γ .unit ((p.mul q.succ).eq ((p.mul q).add p))
  | induct {Γ : Context} (a : Raw) : Seq Γ .unit (progress a)

theorem deny_iff (ρ : Store) (p : Raw) : run ρ (deny p) = BOT ↔ run ρ p ≠ BOT := by
  simp only [deny, imp_iff, run_absurd, imp_false]

theorem Seq.sound (d : Seq Γ p q) (ρ : Store) (h : Admits Γ ρ) :
    run ρ p = BOT → run ρ q = BOT := by
  induction d generalizing ρ with
  | refl => exact id
  | trans _ _ i j => exact fun hp => j ρ h (i ρ h hp)
  | high => exact fun _ => (imp_iff _ _ _).mpr id
  | low => exact fun hp => (run_absurd ρ hp).elim
  | left => exact fun hp => ((both_iff _ _ _).mp hp).1
  | right => exact fun hp => ((both_iff _ _ _).mp hp).2
  | join _ _ i j => exact fun hp => (both_iff _ _ _).mpr ⟨i ρ h hp, j ρ h hp⟩
  | curry _ i => exact fun hp => (imp_iff _ _ _).mpr fun hq => i ρ h ((both_iff _ _ _).mpr ⟨hp,hq⟩)
  | uncurry _ i =>
    intro hp
    obtain ⟨a,b⟩ := (both_iff _ _ _).mp hp
    exact (imp_iff _ _ _).mp (i ρ h a) b
  | classical => simp only [deny_iff, ne_eq, not_not, imp_self]
  | lift b _ i =>
    have e : cons (ρ 0) (ρ ∘ Nat.succ) = ρ := by funext j; cases j <;> rfl
    rw [← e, run_shift, run_shift]
    exact i _ (fun j t ht => h (j+1) t ht)
  | adj _ i =>
    intro hp
    apply (quant_iff _ _ _).mpr
    intro x hx
    exact i _ (h.consHead hx) ((run_shift _ _ _).trans hp)
  | inst p ha =>
    rw [quant_iff, run_inst]
    exact fun hp => hp _ (ha.sound h)
  | counit =>
    have e : cons (ρ 0) (ρ ∘ Nat.succ) = ρ := by funext j; cases j <;> rfl
    rw [← e, run_shift, quant_iff]
    exact fun hp => hp _ (h 0 _ rfl)
  | @probe _ r a p =>
    rw [imp_iff, run_inst, run, run, run]
    intro he hp
    exact le_antisymm ((app_mono (le_iSup_of_le ⟨run ρ r,hp⟩ le_rfl) le_rfl).trans_eq he)
      (embed_bot_le _)
  | bound a _ i =>
    intro hq
    rw [run, run, cut, iSup_app_left]
    apply le_antisymm _ (embed_bot_le _)
    refine iSup_le fun x => ?_
    by_cases hx : x.val = BOT
    · rw [hx, bot_apply]
    have he := i _ (h.consHead hx) ((both_iff _ _ _).mpr
      ⟨(run_shift _ _ _).trans hq,x.property⟩)
    rw [run, run, cons, run_shift] at he
    exact he.le
  | apart p =>
    obtain ⟨m,hm⟩ := (number_iff _).mp (h 0 true rfl)
    obtain ⟨n,hn⟩ := (number_iff _).mp (h 1 true rfl)
    have e : cons (numeral m) (cons (numeral n) (fun j => ρ (j+2))) = ρ := by
      funext j; rcases j with _|_|j
      · exact hm.symm
      · exact hn.symm
      · rfl
    rw [← e, both_iff, run_shift, run_ins, deny_iff, diff, run]
    intro hp
    exact (run_row (n := n) (a := var 1) rfl m).mpr fun he => hp.1 (he.symm ▸ hp.2)
  | diagonal =>
    obtain ⟨n,hn⟩ := (number_iff _).mp (h 0 true rfl)
    rw [diff, run]
    intro he
    have hd := (run_row (ρ := ρ) (a := var 0) hn n).mp
    exact (hd ((congrArg (app (run ρ (row (var 0)))) hn.symm).trans he) rfl).elim
  | eqRefl => exact fun _ => (eq_iff _ _ _).mpr rfl
  | replace =>
    rw [both_iff, eq_iff, run_inst, run_inst]
    intro hp; rw [hp.1]; exact hp.2
  | disjoint ha =>
    obtain ⟨n,hn⟩ := ha.natural h
    rw [eq_iff, run_succ hn, run_zero]
    exact fun e => (Nat.succ_ne_zero n (num_inj e)).elim
  | injective ha hb =>
    obtain ⟨m,hm⟩ := ha.natural h
    obtain ⟨n,hn⟩ := hb.natural h
    rw [eq_iff, eq_iff, run_succ hm, run_succ hn, hm, hn]
    exact fun e => congrArg numeral (Nat.succ.inj (num_inj e))
  | addZ ha =>
    obtain ⟨m,hm⟩ := ha.natural h
    rw [eq_iff, run_add hm (run_zero _), hm]
    exact fun _ => rfl
  | addS ha hb =>
    obtain ⟨m,hm⟩ := ha.natural h
    obtain ⟨n,hn⟩ := hb.natural h
    rw [eq_iff, run_add hm (run_succ hn), run_succ (run_add hm hn)]
    exact fun _ => rfl
  | mulZ ha =>
    obtain ⟨m,hm⟩ := ha.natural h
    rw [eq_iff, run_mul hm (run_zero _), run_zero]
    exact fun _ => rfl
  | mulS ha hb =>
    obtain ⟨m,hm⟩ := ha.natural h
    obtain ⟨n,hn⟩ := hb.natural h
    rw [eq_iff, run_mul hm (run_succ hn), run_add (run_mul hm hn) hm]
    exact fun _ => rfl
  | induct a =>
    simp only [progress, imp_iff, allNat_iff, ext, run, run_shift, cons]
    intro _ hz step n
    induction n with
    | zero => exact hz
    | succ n ih =>
      have he := step n ih
      rw [run_succ (a := var 0) (n := n) (ρ := cons (numeral n) ρ) rfl] at he
      exact he

end Hstar.Observation.Completion.Cut
