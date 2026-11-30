module

public import Hstar.ConvergenceUndecidable

/-!
# Convergence of closed SKJ terms is recursively enumerable

A head-reduction machine on numbered configurations explores every branch of `J`.
An item is `1` for TOP, `2 n` for the closed term numbered `n`, or `2 (pair i j) + 3`
for an application of two items, so input terms need no translation.
-/

@[expose] public section

namespace Hstar.PartrecCompiler

open Observation

/-- The item for an application. -/
def mk (i j : ℕ) : ℕ := 2 * Nat.pair i j + 3

def stepNode (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  [(((c.1 - 3) / 2).unpair.1, ((c.1 - 3) / 2).unpair.2 :: c.2)]

def stepRaw (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  [(2 * (c.1 / 2 - 3).unpair.1, 2 * (c.1 / 2 - 3).unpair.2 :: c.2)]

def stepS (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  if 3 ≤ c.2.length then
    [(mk (mk (c.2.getD 0 0) (c.2.getD 2 0)) (mk (c.2.getD 1 0) (c.2.getD 2 0)),
      c.2.tail.tail.tail)]
  else []

def stepK (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  if 2 ≤ c.2.length then [(c.2.getD 0 0, c.2.tail.tail)] else []

def stepJ (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  if 2 ≤ c.2.length then [(c.2.getD 0 0, c.2.tail.tail), (c.2.getD 1 0, c.2.tail.tail)] else []

/-- The successors of a configuration. -/
def stepM (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  if c.1 = 1 then []
  else if c.1 % 2 = 1 then stepNode c
  else if 3 ≤ c.1 / 2 then stepRaw c
  else if c.1 / 2 = 0 then stepS c
  else if c.1 / 2 = 1 then stepK c
  else stepJ c

/-- The frontier after `n` steps. -/
def iter (n : ℕ) (L : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  (fun L => L.flatMap stepM)^[n] L

/-! ## The machine is primitive recursive -/

private theorem primrec_mk {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => mk (f a) (g a) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp hf hg))
    (Primrec.const 3)

private theorem primrec_single {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : Primrec fun a => [f a] :=
  Primrec.list_cons.comp hf (Primrec.const [])

private abbrev C := ℕ × List ℕ

private theorem pget (i : ℕ) : Primrec fun c : C => c.2.getD i 0 :=
  (Primrec.list_getD 0).comp Primrec.snd (Primrec.const i)

private theorem ptail : Primrec fun c : C => c.2.tail := Primrec.list_tail.comp Primrec.snd

private theorem ptail2 : Primrec fun c : C => c.2.tail.tail := Primrec.list_tail.comp ptail

private theorem plen (n : ℕ) : PrimrecPred fun c : C => n ≤ c.2.length :=
  Primrec.nat_le.comp (Primrec.const n) (Primrec.list_length.comp Primrec.snd)

private theorem phalf : Primrec fun c : C => c.1 / 2 :=
  Primrec.nat_div.comp Primrec.fst (Primrec.const 2)

theorem primrec_stepNode : Primrec stepNode := by
  have hp : Primrec fun c : C => ((c.1 - 3) / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 3)) (Primrec.const 2))
  exact primrec_single (Primrec.pair (Primrec.fst.comp hp)
    (Primrec.list_cons.comp (Primrec.snd.comp hp) Primrec.snd))

theorem primrec_stepRaw : Primrec stepRaw := by
  have hp : Primrec fun c : C => (c.1 / 2 - 3).unpair :=
    Primrec.unpair.comp (Primrec.nat_sub.comp phalf (Primrec.const 3))
  exact primrec_single (Primrec.pair (Primrec.nat_double.comp (Primrec.fst.comp hp))
    (Primrec.list_cons.comp (Primrec.nat_double.comp (Primrec.snd.comp hp)) Primrec.snd))

theorem primrec_stepS : Primrec stepS :=
  Primrec.ite (plen 3) (primrec_single (Primrec.pair
    (primrec_mk (primrec_mk (pget 0) (pget 2)) (primrec_mk (pget 1) (pget 2)))
    (Primrec.list_tail.comp ptail2))) (Primrec.const [])

theorem primrec_stepK : Primrec stepK :=
  Primrec.ite (plen 2) (primrec_single (Primrec.pair (pget 0) ptail2)) (Primrec.const [])

theorem primrec_stepJ : Primrec stepJ :=
  Primrec.ite (plen 2) (Primrec.list_cons.comp (Primrec.pair (pget 0) ptail2)
    (primrec_single (Primrec.pair (pget 1) ptail2))) (Primrec.const [])

theorem primrec_stepM : Primrec stepM := by
  have heq (f : C → ℕ) (hf : Primrec f) (n : ℕ) : PrimrecPred fun c => f c = n :=
    Primrec.eq.comp hf (Primrec.const n)
  exact Primrec.ite (heq _ Primrec.fst 1) (Primrec.const [])
    (Primrec.ite (heq _ (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) 1) primrec_stepNode
      (Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) phalf) primrec_stepRaw
        (Primrec.ite (heq _ phalf 0) primrec_stepS
          (Primrec.ite (heq _ phalf 1) primrec_stepK primrec_stepJ))))

/-! ## Evaluating a step -/

theorem stepM_node (i j : ℕ) (st : List ℕ) : stepM (mk i j, st) = [(i, j :: st)] := by
  have h1 : mk i j ≠ 1 := by unfold mk; omega
  have h2 : mk i j % 2 = 1 := by unfold mk; omega
  have h3 : (mk i j - 3) / 2 = Nat.pair i j := by unfold mk; omega
  simp [stepM, stepNode, h1, h2, h3]

theorem stepM_raw (u v : Term) (st : List ℕ) :
    stepM (2 * encodeTerm (.app u v), st) =
      [(2 * encodeTerm u, 2 * encodeTerm v :: st)] := by
  have h4 : 2 * encodeTerm (.app u v) / 2 - 3 = Nat.pair (encodeTerm u) (encodeTerm v) := by
    simp [encodeTerm]
  have h3 : 3 ≤ 2 * encodeTerm (.app u v) / 2 := by simp [encodeTerm]
  have h1 : 2 * encodeTerm (.app u v) ≠ 1 := by omega
  have h2 : ¬ 2 * encodeTerm (.app u v) % 2 = 1 := by omega
  simp only [stepM, stepRaw, h1, h2, h3, h4, ite_true, ite_false, Nat.unpair_pair]

theorem stepM_s (st : List ℕ) : stepM (0, st) = stepS (0, st) := by simp [stepM]

theorem stepM_k (st : List ℕ) : stepM (2, st) = stepK (2, st) := by simp [stepM]

theorem stepM_j (st : List ℕ) : stepM (4, st) = stepJ (4, st) := by simp [stepM]

/-! ## Correctness -/

/-- An item represents a code. -/
inductive Rep : ℕ → Code → Prop
  | top : Rep 1 .top
  | raw (t : Term) : Rep (2 * encodeTerm t) (.ofTerm t)
  | node {i j : ℕ} {a b : Code} : Rep i a → Rep j b → Rep (mk i j) (.app a b)

theorem iter_succ (n : ℕ) (L : List (ℕ × List ℕ)) :
    iter (n + 1) L = iter n (L.flatMap stepM) := rfl

theorem mem_iter {n : ℕ} {L : List (ℕ × List ℕ)} {d : ℕ × List ℕ} :
    d ∈ iter n L ↔ ∃ c ∈ L, d ∈ iter n [c] := by
  induction n generalizing L with
  | zero => simp [iter]
  | succ n ih =>
      simp only [iter_succ, List.flatMap_singleton]
      rw [ih]
      constructor
      · rintro ⟨c', hc', hd⟩
        obtain ⟨c, hc, hc''⟩ := List.mem_flatMap.mp hc'
        exact ⟨c, hc, ih.mpr ⟨c', hc'', hd⟩⟩
      · rintro ⟨c, hc, hd⟩
        obtain ⟨c', hc', hd'⟩ := ih.mp hd
        exact ⟨c', List.mem_flatMap.mpr ⟨c, hc, hc'⟩, hd'⟩

/-- Some branch from `c` reaches TOP. -/
def Accepts (c : ℕ × List ℕ) : Prop := ∃ m, ∃ d ∈ iter m [c], d.1 = 1

theorem Accepts.of_step {c c' : ℕ × List ℕ} (hc : c' ∈ stepM c) (h : Accepts c') : Accepts c := by
  obtain ⟨m, d, hd, h1⟩ := h
  refine ⟨m + 1, d, ?_, h1⟩
  rw [iter_succ, List.flatMap_singleton]
  exact mem_iter.mpr ⟨c', hc, hd⟩

/-- A successful computation is found by the machine. -/
theorem accepts_of_succeeds {h : Code} {args : List Code} (hs : Succeeds h args) :
    ∀ {i : ℕ} {st : List ℕ}, Rep i h → List.Forall₂ Rep st args → Accepts (i, st) := by
  induction hs with
  | top args =>
      intro i st hi _
      generalize hc : Code.top = c at hi
      cases hi with
      | top => exact ⟨0, (1, st), by simp [iter], rfl⟩
      | raw t => cases t <;> simp [Code.ofTerm] at hc
      | node _ _ => cases hc
  | @app f x args _ ih =>
      intro i st hi hst
      generalize hc : Code.app f x = c at hi
      cases hi with
      | top => cases hc
      | raw t =>
          cases t with
          | s => simp [Code.ofTerm] at hc
          | k => simp [Code.ofTerm] at hc
          | j => simp [Code.ofTerm] at hc
          | app u v =>
              simp only [Code.ofTerm, Code.app.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              exact Accepts.of_step (by rw [stepM_raw]; simp) (ih (.raw u) (.cons (.raw v) hst))
      | node ha hb =>
          obtain ⟨rfl, rfl⟩ := Code.app.inj hc
          exact Accepts.of_step (by rw [stepM_node]; simp) (ih ha (.cons hb hst))
  | @s f g x args _ ih =>
      intro i st hi hst
      generalize hc : Code.s = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t =>
          cases t <;> simp [Code.ofTerm] at hc
          cases hst with
          | cons hf hst =>
              cases hst with
              | cons hg hst =>
                  cases hst with
                  | cons hx hst =>
                      refine Accepts.of_step (c' := (mk (mk _ _) (mk _ _), _)) ?_
                        (ih (.node (.node hf hx) (.node hg hx)) hst)
                      change _ ∈ stepM (0, _)
                      rw [stepM_s]
                      simp [stepS]
  | @k x y args _ ih =>
      intro i st hi hst
      generalize hc : Code.k = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t =>
          cases t <;> simp [Code.ofTerm] at hc
          cases hst with
          | cons hx hst =>
              cases hst with
              | cons _ hst =>
                  refine Accepts.of_step ?_ (ih hx hst)
                  change _ ∈ stepM (2, _)
                  rw [stepM_k]
                  simp [stepK]
  | @i x args _ _ =>
      intro i st hi _
      generalize hc : Code.ident = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t => cases t <;> simp [Code.ofTerm] at hc
  | @b f g x args _ _ =>
      intro i st hi _
      generalize hc : Code.compose = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t => cases t <;> simp [Code.ofTerm] at hc
  | @w f x args _ _ =>
      intro i st hi _
      generalize hc : Code.copy = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t => cases t <;> simp [Code.ofTerm] at hc
  | @j_left x y args _ ih =>
      intro i st hi hst
      generalize hc : Code.j = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t =>
          cases t <;> simp [Code.ofTerm] at hc
          cases hst with
          | cons hx hst =>
              cases hst with
              | cons _ hst =>
                  refine Accepts.of_step ?_ (ih hx hst)
                  change _ ∈ stepM (4, _)
                  rw [stepM_j]
                  simp [stepJ]
  | @j_right x y args _ ih =>
      intro i st hi hst
      generalize hc : Code.j = c at hi
      cases hi with
      | top => cases hc
      | node _ _ => cases hc
      | raw t =>
          cases t <;> simp [Code.ofTerm] at hc
          cases hst with
          | cons _ hst =>
              cases hst with
              | cons hy hst =>
                  refine Accepts.of_step ?_ (ih hy hst)
                  change _ ∈ stepM (4, _)
                  rw [stepM_j]
                  simp [stepJ]

/-- One machine step preserves representation and reflects success. -/
theorem step_sound {i : ℕ} {h : Code} {st : List ℕ} {args : List Code} (hi : Rep i h)
    (hst : List.Forall₂ Rep st args) {c' : ℕ × List ℕ} (hc : c' ∈ stepM (i, st)) :
    ∃ h' args', Rep c'.1 h' ∧ List.Forall₂ Rep c'.2 args' ∧ (Succeeds h' args' → Succeeds h args) := by
  cases hi with
  | top => simp [stepM] at hc
  | node ha hb =>
      rw [stepM_node, List.mem_singleton] at hc
      subst hc
      exact ⟨_, _, ha, .cons hb hst, .app⟩
  | raw t =>
      cases t with
      | app u v =>
          rw [stepM_raw, List.mem_singleton] at hc
          subst hc
          exact ⟨_, _, .raw u, .cons (.raw v) hst, .app⟩
      | s =>
          change c' ∈ stepM (0, st) at hc
          rw [stepM_s] at hc
          cases hst with
          | nil => simp [stepS] at hc
          | cons hf hst =>
              cases hst with
              | nil => simp [stepS] at hc
              | cons hg hst =>
                  cases hst with
                  | nil => simp [stepS] at hc
                  | cons hx hst =>
                      simp only [stepS, List.length_cons, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
                          List.getD_eq_getElem?_getD, lt_add_iff_pos_left, add_pos_iff, zero_lt_three, or_true, getElem?_pos,
                          List.getElem_cons_zero, Option.getD_some, zero_lt_one, List.getElem_cons_succ, zero_lt_two,
                          List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hc
                      subst hc
                      exact ⟨_, _, .node (.node hf hx) (.node hg hx), hst, .s⟩
      | k =>
          change c' ∈ stepM (2, st) at hc
          rw [stepM_k] at hc
          cases hst with
          | nil => simp [stepK] at hc
          | cons hx hst =>
              cases hst with
              | nil => simp [stepK] at hc
              | cons _ hst =>
                  simp only [stepK, List.length_cons, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
                      List.getD_eq_getElem?_getD, lt_add_iff_pos_left, add_pos_iff, zero_lt_two, or_true, getElem?_pos,
                      List.getElem_cons_zero, Option.getD_some, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hc
                  subst hc
                  exact ⟨_, _, hx, hst, .k⟩
      | j =>
          change c' ∈ stepM (4, st) at hc
          rw [stepM_j] at hc
          cases hst with
          | nil => simp [stepJ] at hc
          | cons hx hst =>
              cases hst with
              | nil => simp [stepJ] at hc
              | cons hy hst =>
                  simp only [stepJ, List.length_cons, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
                      List.getD_eq_getElem?_getD, lt_add_iff_pos_left, add_pos_iff, zero_lt_two, or_true, getElem?_pos,
                      List.getElem_cons_zero, Option.getD_some, List.tail_cons, zero_lt_one, List.getElem_cons_succ,
                      List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl
                  · exact ⟨_, _, hx, hst, .j_left⟩
                  · exact ⟨_, _, hy, hst, .j_right⟩

/-- Whatever the machine accepts is a successful computation. -/
theorem succeeds_of_iter (m : ℕ) : ∀ {i : ℕ} {h : Code} {st : List ℕ} {args : List Code},
    Rep i h → List.Forall₂ Rep st args → (∃ d ∈ iter m [(i, st)], d.1 = 1) → Succeeds h args := by
  induction m with
  | zero =>
      rintro i h st args hi _ ⟨d, hd, h1⟩
      simp only [iter, Function.iterate_zero, id_eq, List.mem_singleton] at hd
      subst hd
      change i = 1 at h1
      subst h1
      generalize hk : (1 : ℕ) = k at hi
      cases hi with
      | top => exact .top _
      | raw t => omega
      | node _ _ => unfold mk at hk; omega
  | succ m ih =>
      rintro i h st args hi hst ⟨d, hd, h1⟩
      rw [iter_succ, List.flatMap_singleton] at hd
      obtain ⟨c', hc', hd'⟩ := mem_iter.mp hd
      obtain ⟨h', args', hr, hs, hback⟩ := step_sound hi hst hc'
      exact hback (ih hr hs ⟨d, hd', h1⟩)

/-! ## Convergence is r.e. -/

/-- A stack of `k` TOPs. -/
def tops (k : ℕ) : List ℕ := (List.cons 1)^[k] []

theorem tops_rep (k : ℕ) : List.Forall₂ Rep (tops k) (List.replicate k .top) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
      simp only [tops, Function.iterate_succ_apply', List.replicate_succ]
      exact .cons .top ih

theorem encodeTerm_surjective : Function.Surjective encodeTerm := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n, ih with
      | 0, _ => exact ⟨.s, rfl⟩
      | 1, _ => exact ⟨.k, rfl⟩
      | 2, _ => exact ⟨.j, rfl⟩
      | m + 3, ih =>
          obtain ⟨x, hx⟩ := ih m.unpair.1 (by have := Nat.unpair_left_le m; omega)
          obtain ⟨y, hy⟩ := ih m.unpair.2 (by have := Nat.unpair_right_le m; omega)
          exact ⟨.app x y, by simp [encodeTerm, hx, hy, Nat.pair_unpair]⟩

/-- The search predicate: key `e` packs a stack size and a step count. -/
def Found (n e : ℕ) : Prop := ∃ d ∈ iter e.unpair.2 [(2 * n, tops e.unpair.1)], d.1 = 1

theorem converges_iff_found (t : Term) :
    Converges (.ofTerm t) ↔ ∃ e, Found (encodeTerm t) e := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := accepts_of_succeeds hk (.raw t) (tops_rep k)
    exact ⟨Nat.pair k m, by simpa [Found] using hm⟩
  · rintro ⟨e, he⟩
    exact ⟨e.unpair.1, succeeds_of_iter _ (.raw t) (tops_rep _) he⟩

theorem primrec_found : PrimrecRel Found := by
  have htops : Primrec tops := by
    have : Primrec fun k : ℕ => (fun L : List ℕ => 1 :: L)^[k] [] :=
      Primrec.nat_iterate Primrec.id (Primrec.const [])
        (Primrec.list_cons.comp (Primrec.const 1) Primrec.snd).to₂
    exact this
  have hiter : Primrec fun p : ℕ × ℕ => iter p.2.unpair.2 [(2 * p.1, tops p.2.unpair.1)] :=
    Primrec.nat_iterate (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (primrec_single (Primrec.pair (Primrec.nat_double.comp Primrec.fst)
        (htops.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))))
      (Primrec.list_flatMap Primrec.snd (primrec_stepM.comp Primrec.snd).to₂).to₂
  have hone : PrimrecPred fun d : ℕ × List ℕ => d.1 = 1 :=
    Primrec.eq.comp Primrec.fst (Primrec.const 1)
  exact hone.exists_mem_list.comp hiter

/-- Convergence of numbered closed terms is recursively enumerable. -/
theorem convergence_re : REPred ConvergesCode := by
  classical
  have hp : Partrec fun n : ℕ => Nat.rfind fun e => Part.some (decide (Found n e)) :=
    Partrec.rfind (Computable.partrec (primrec_found.decide.to_comp)).to₂
  refine hp.dom_re.of_eq fun n => ?_
  obtain ⟨t, rfl⟩ := encodeTerm_surjective n
  constructor
  · intro hd
    obtain ⟨e, he⟩ := Part.dom_iff_mem.mp hd
    have hspec := Nat.rfind_spec he
    exact ⟨t, rfl, (converges_iff_found t).mpr ⟨e, by simpa using hspec⟩⟩
  · rintro ⟨u, hu, hconv⟩
    rw [encodeTerm_injective hu] at hconv
    obtain ⟨e, he⟩ := (converges_iff_found t).mp hconv
    refine Nat.rfind_dom.mpr ⟨e, by simpa using he, fun _ => by simp⟩

end Hstar.PartrecCompiler
