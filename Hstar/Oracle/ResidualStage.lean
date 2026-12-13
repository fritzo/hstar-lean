module

public import Hstar.Oracle.Profile
public import Hstar.Oracle.ClosureOrdinal
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Every pure residual iteration stabilizes by the computable ordinal cutoff -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.ResidualStage

open Hstar.PartrecCompiler Hstar.QLess Hstar.EffectiveHierarchy Profile OrdinalApprox

def round (f g : Completion) : Completion →o Completion where
  toFun x := ruleStep Set.univ f (app g x)
  monotone' := by
    intro x y h
    exact ruleStep_le.mpr fun z hz he => ruleStep_le.mp le_rfl z hz (he.trans (app_mono le_rfl h))

def rounds (f g : Completion) (o : Ordinal.{0}) := lfpApprox (round f g) (embed ⊥) o

theorem rounds_sound (f g : Completion) (o : Ordinal.{0}) :
    rounds f g o ≤ covariantSup f g :=
  lfpApprox_le_of_mem_fixedPoints _ (covariantSup_eq f g).symm (embed_bot_le _) _

def stage (f : Completion) := rounds f (embed (Algebra.denote .identity))

theorem sound (f : Completion) (o : Ordinal.{0}) :
    stage f o ≤ inductiveSup Set.univ f := by
  rw [← covariantSup_identity]
  exact rounds_sound _ _ _

abbrev Stack := List ℕ
abbrev Node := ℕ × List Stack × Stack × ℕ

/-- Revisit every proposed conclusion and every finite convergence certificate. -/
def tick (n : ℕ) := n.unpair.1.unpair

def required (x : Node) :=
  ∃ a ∈ x.2.1, Found (applyListIndex (tick x.1).1 a) (tick x.1).2

variable (front : Stack → Stack)

def move (f : ℕ) (y x : Node) :=
  y.1 = x.1 + 1 ∧ (∀ a ∈ x.2.1, a ∈ y.2.1) ∧
    (¬ required x ∨ front y.2.2.1 ∈ y.2.1 ∧
      Found (applyListIndex (appIndex f (tick x.1).1) y.2.2.1) y.2.2.2)

theorem move_pr (hp : Primrec front) (f : ℕ) : PrimrecRel (move front f) := by
  have ht : Primrec tick := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hm : PrimrecRel (fun (a : Stack) bs => a ∈ bs) :=
    ((Primrec.eq : PrimrecRel (@Eq Stack)).exists_mem_list.comp
      Primrec.snd Primrec.fst).of_eq fun _ => by simp
  have h : PrimrecRel (fun (a : Stack) (p : ℕ × ℕ) => Found (applyListIndex p.1 a) p.2) :=
    primrec_found.comp (primrec_applyListIndex.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.snd.comp Primrec.snd)
  have hn : Primrec fun p : Node × Node => p.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun p : Node × Node => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec fun p : Node × Node => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hd : Primrec fun p : Node × Node => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp hn)).and
    ((hm.forall_mem_list.comp hx hy).and ((h.exists_mem_list.comp hx (ht.comp hn)).not.or
      ((hm.comp (hp.comp (Primrec.fst.comp hd)) hy).and
        (h.comp (Primrec.fst.comp hd) ((primrec_appIndex.comp (Primrec.const f)
          (Primrec.fst.comp (ht.comp hn))).pair (Primrec.snd.comp hd))))))

variable (g : Completion) (hg : ∀ x a, stack a ∈ (app g x).carrier ↔ stack (front a) ∈ x.carrier)
include hg

theorem accessible (f : ℕ) (a : Stack)
    (ha : stack a ∈ (covariantSup (embed (val f)) g).carrier) :
    Acc (move front f) (0, [a], [], 0) := by
  by_contra h
  obtain ⟨v, hv, hm⟩ := not_acc_iff_exists_descending_chain.mp h
  have clock (n) : (v n).1 = n := by
    induction n with
    | zero => rw [hv]
    | succ n ih => exact (hm n).1.trans (congrArg Nat.succ ih)
  have grow : Monotone fun n => {b | b ∈ (v n).2.1} :=
    monotone_nat_of_le_succ fun n _ hb => (hm n).2.1 _ hb
  let R := {i : ℕ | ¬ ∃ n b, b ∈ (v n).2.1 ∧ Encodable.encode b = i}
  have avoid (b : Stack) (n : ℕ) (hb : b ∈ (v n).2.1) : stack b ∉ (realize R).carrier := by
    intro hh
    obtain ⟨k, hk⟩ := (mem_iSup _ _).mp hh
    obtain ⟨hf, ht⟩ := (mem_iSup _ _).mp hk
    exact hf b ((hit_iff _ _).mpr ht) ⟨n, b, hb, rfl⟩
  have bound : covariantSup (embed (val f)) g ≤ realize R := by
    apply sInf_le
    intro y hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun u => ?_)
    obtain ⟨i, hi⟩ := onto u.val
    rw [← hi, ← fits_iff]
    rintro b ⟨e, he⟩ ⟨n, c, hc, heq⟩
    obtain rfl := Encodable.encode_injective heq
    let j := Nat.pair (Nat.pair i e) n
    have ht : tick (v j).1 = (i,e) := by simp [clock, tick, j]
    have hr : required (v j) := ⟨_, grow (Nat.right_le_pair _ _) hc, by rw [ht]; exact he⟩
    obtain ⟨hd, hf⟩ := (hm j).2.2.resolve_left (not_not.mpr hr)
    rw [ht] at hf
    have hh := (hit_iff (appIndex f i) (v (j + 1)).2.2.1).mp ⟨_, hf⟩
    rw [val_app, hi] at hh
    exact avoid _ _ hd ((hg _ _).mp (((embed_app_le le_rfl u.property).trans hy) hh))
  exact avoid a 0 (by rw [hv]; simp) (bound ha)

theorem delay (f : ℕ) {x : Node} (h : Acc (move front f) x) {o : Ordinal.{0}}
    (hs : ∀ a ∈ x.2.1, stack a ∉ (rounds (embed (val f)) g o).carrier) : o ≤ h.rank := by
  induction h generalizing o with
  | intro x hx ih =>
    by_contra! lt
    let j := (Acc.intro x hx).rank
    suffices ∃ y, move front f y x ∧ ∀ b ∈ y.2.1, stack b ∉ (rounds (embed (val f)) g j).carrier by
      obtain ⟨y, hy, hh⟩ := this
      exact ((Acc.intro x hx).rank_lt_of_rel hy).not_ge (ih y hy hh)
    have old (a) (ha : a ∈ x.2.1) : stack a ∉ (rounds (embed (val f)) g j).carrier :=
      fun hh => hs a ha ((show rounds (embed (val f)) g j ≤ rounds (embed (val f)) g o from lfpApprox_mono_right _ lt.le) hh)
    by_cases hr : required x
    · obtain ⟨a, ha, he⟩ := hr
      let i := (tick x.1).1
      have hn : ¬ embed (val (appIndex f i)) ≤ app g (rounds (embed (val f)) g j) := by
        intro hb
        rw [val_app, ← app_embed] at hb
        have hy : embed (val i) ≤ round (embed (val f)) g (rounds (embed (val f)) g j) :=
          ruleStep_le.mp le_rfl _ (Set.mem_univ _) hb
        exact hs a ha ((hy.trans (apply_lfpApprox_le_lfpApprox_of_lt _ lt))
          ((hit_iff i a).mp ⟨_, he⟩))
      rw [below_iff] at hn
      push Not at hn
      obtain ⟨b, ht, hb⟩ := hn
      obtain ⟨e, he'⟩ := (hit_iff _ _).mpr ht
      refine ⟨(x.1 + 1, front b :: x.2.1, b, e), ⟨rfl, fun _ h => List.mem_cons_of_mem _ h,
        .inr ⟨List.mem_cons_self, he'⟩⟩, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact mt (hg _ _).mpr hb
      · exact old _ hc
    · exact ⟨(x.1 + 1, x.2), ⟨rfl, fun _ h => h, .inl hr⟩, old⟩

theorem full_of_front (hp : Primrec front) (f : Behavior) :
    rounds (embed f) g cutoff = covariantSup (embed f) g := by
  obtain ⟨i, rfl⟩ := onto f
  apply le_antisymm (rounds_sound _ _ _)
  refine (iSup_embed_below _).ge.trans (iSup_le fun b => (below_iff _ _).mpr fun a ha => ?_)
  have h := accessible front g hg i a (b.property ha)
  obtain ⟨o, ho, lt⟩ := exists_presented_gt_rank (move_pr front hp i) h
  by_contra hn
  exact (lt.trans_le (cutoff_spec.1 ho)).not_ge (delay front g hg i h (by simpa using hn))

omit hg in
theorem full (f : Behavior) :
    stage (embed f) cutoff = inductiveSup Set.univ (embed f) := by
  rw [← covariantSup_identity]
  exact full_of_front id _ (by intro x a; rw [identity_apply]; rfl) Primrec.id _

end Hstar.Observation.Completion.ResidualStage
