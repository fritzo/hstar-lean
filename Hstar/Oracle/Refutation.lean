module

public import Hstar.Oracle.QLessArithmetic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Finite attempts to refute comparison rows

Each challenge records a row, a trace and a convergence certificate
for the left side. Every successful reply on the right must use at
least one row that is itself challenged. -/

@[expose] public noncomputable section

namespace Hstar.QLess.Refutation

open PartrecCompiler

abbrev Challenge := Nat × List Nat × Nat
abbrev Reply := List (Nat × Nat) × Nat
abbrev Node := Nat × Nat × List Challenge

def legal (b : Challenge) := Found (applyListIndex b.1.unpair.1 b.2.1) b.2.2

def wins (b : Challenge) (c : Reply) :=
  Found (applyListIndex (appIndex b.1.unpair.2 (oracleIndex c.1)) b.2.1) c.2

def reply (n : Nat) : Reply := (Encodable.decode n).getD default

def marked (bs : List Challenge) (k : Nat) : Prop := ∃ b ∈ bs, b.1 = k

def blocked (bs : List Challenge) (c : Reply) : Prop :=
  ∃ p ∈ c.1, marked bs (Nat.pair p.1 p.2)

def covers (n : Nat) (bs ds : List Challenge) : Prop :=
  ∀ b ∈ bs, ∀ i ∈ List.range n, ¬ wins b (reply i) ∨ blocked ds (reply i)

/-- The clock increases at every move. The second field follows an
auxiliary tree whose infinite branches witness membership in the family
being bounded. At time zero the first move chooses the row. -/
def move (e : Nat → Nat → Prop) (root : Nat → Nat) (y x : Node) : Prop :=
  y.1 = x.1 + 1 ∧ (∀ b ∈ y.2.2, legal b) ∧
  ((x.1 = 0 ∧ ∃ b ∈ y.2.2, y.2.1 = root b.1) ∨
   (0 < x.1 ∧ e y.2.1 x.2.1 ∧ (∀ b ∈ x.2.2, b ∈ y.2.2) ∧ covers x.1 x.2.2 y.2.2))

private theorem legal_pr : PrimrecPred legal :=
  primrec_found.comp (primrec_applyListIndex.comp
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

private theorem wins_pr : PrimrecRel wins :=
  primrec_found.comp (primrec_applyListIndex.comp
    (primrec_appIndex.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_oracleIndex.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd)

private theorem blocked_pr : PrimrecRel blocked := by
  have hm : PrimrecRel marked := (show PrimrecRel (fun (b : Challenge) k => b.1 = k) from
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).exists_mem_list
  have h : PrimrecRel (fun (p : Nat × Nat) bs => marked bs (Nat.pair p.1 p.2)) :=
    hm.comp Primrec.snd (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))
  exact h.exists_mem_list.comp (Primrec.fst.comp Primrec.snd) Primrec.fst

private theorem reply_pr : Primrec reply :=
  Primrec.option_getD_default.comp Primrec.decode

private theorem check_pr : PrimrecRel (fun i (p : Challenge × List Challenge) =>
    ¬ wins p.1 (reply i) ∨ blocked p.2 (reply i)) :=
  (wins_pr.comp (Primrec.fst.comp Primrec.snd) (reply_pr.comp Primrec.fst)).not.or
    (blocked_pr.comp (Primrec.snd.comp Primrec.snd) (reply_pr.comp Primrec.fst))

private theorem bounded_pr {α β : Type} [Primcodable α] [Primcodable β]
    {p : Nat → α × β → Prop} (hp : PrimrecRel p) :
    PrimrecRel (fun b (q : Nat × β) => ∀ i ∈ List.range q.1, p i (b, q.2)) :=
  hp.forall_mem_list.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

private theorem checks_pr : PrimrecRel (fun b (p : Nat × List Challenge) =>
    ∀ i ∈ List.range p.1, ¬ wins b (reply i) ∨ blocked p.2 (reply i)) :=
  bounded_pr check_pr

private theorem covers_pr : PrimrecPred fun p : Nat × List Challenge × List Challenge =>
    covers p.1 p.2.1 p.2.2 :=
  checks_pr.forall_mem_list.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

theorem move_pr {e : Nat → Nat → Prop} {root : Nat → Nat}
    (he : PrimrecRel e) (hr : Primrec root) : PrimrecRel (move e root) := by
  have h : PrimrecRel (fun (b : Challenge) j => j = root b.1) :=
    Primrec.eq.comp Primrec.snd (hr.comp (Primrec.fst.comp Primrec.fst))
  have hm : PrimrecRel (fun (b : Challenge) bs => b ∈ bs) :=
    ((Primrec.eq : PrimrecRel (@Eq Challenge)).exists_mem_list.comp
      Primrec.snd Primrec.fst).of_eq fun _ => by simp
  have hn : Primrec fun p : Node × Node => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : Node × Node => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec fun p : Node × Node => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : Node × Node => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp hn)).and
    ((legal_pr.forall_mem_list.comp hy).and
      (((Primrec.eq.comp hn (Primrec.const 0)).and (h.exists_mem_list.comp hy hj)).or
        ((Primrec.nat_lt.comp (Primrec.const 0) hn).and
          ((he.comp hj (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
            ((hm.forall_mem_list.comp hx hy).and (covers_pr.comp (hn.pair (hx.pair hy))))))))

end Hstar.QLess.Refutation

namespace Hstar.QLess.Refutation

open PartrecCompiler

def start : Node := (0, 0, [])

variable {e : Nat → Nat → Prop} {root : Nat → Nat}

theorem accessible (hs : ∀ k, ¬ Acc e (root k) → k ∈ Trees.tableIndex) :
    Acc (move e root) start := by
  by_contra h
  obtain ⟨f, hf, hm⟩ := not_acc_iff_exists_descending_chain.mp h
  have clock (n) : (f n).1 = n := by
    induction n with
    | zero => rw [hf]; rfl
    | succ n ih => exact (hm n).1.trans (congrArg Nat.succ ih)
  have later (n) := (hm (n + 1)).2.2.resolve_left (by simp [clock])
  let bs (n : Nat) := (f (n + 1)).2.2
  have grow : Monotone fun n => {b | b ∈ bs n} := by
    apply monotone_nat_of_le_succ
    exact fun n _ hb => (later n).2.2.1 _ hb
  let R : Set Nat := {k | ¬ ∃ n, marked (bs n) k}
  have closed (k) (hk : arithmeticStep R k) : k ∈ R := by
    rintro ⟨n, b, hb, rfl⟩
    have hl := (hm n).2.1 b hb
    obtain ⟨ps, hp, c, hc⟩ := hk b.2.1 ⟨b.2.2, hl⟩
    let i := Encodable.encode (ps, c)
    let j := max n i
    have hwin : wins b (reply i) := by
      rw [show reply i = (ps, c) by simp [reply, i]]
      exact hc
    have hcov := ((later j).2.2.2 b (grow (le_max_left n i) hb) i
      (List.mem_range.mpr (by rw [clock]; exact Nat.lt_succ_of_le (le_max_right _ _)))).resolve_left (not_not.mpr hwin)
    rw [show reply i = (ps, c) by simp [reply, i]] at hcov
    obtain ⟨p, hm, he⟩ := hcov
    exact hp p hm ⟨j + 1, he⟩
  obtain ⟨b, hb, he⟩ := ((hm 0).2.2.resolve_right (by simp [clock])).2
  have hn : ¬ Acc e (root b.1) :=
    not_acc_iff_exists_descending_chain.mpr
      ⟨fun n => (f (n + 1)).2.1, he, fun n => (later n).2.1⟩
  exact (mem_tableIndex_iff_forall_arithmetic_closed _).mp (hs _ hn) R closed ⟨0, b, hb, rfl⟩

end Hstar.QLess.Refutation
