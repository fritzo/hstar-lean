module

public import Hstar.Diffusion.Quadratic.EGraphCertificate
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# A zero-rate Horn certificate with oscillating atom probabilities
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace Oscillation

open Filter Topology

/-- Two labels per truth value allow separate witnesses for the two singleton fibers. -/
abbrev Label := Bool × Bool

def model : Algebra Label Unit Bool := ⟨Prod.fst, fun _ x y => !(x || y)⟩

def grammar : Grammar Label Unit where
  generators := Law.mix (1/100) (by norm_num)
    (Law.mix (1/2) (by norm_num) (.point (false, false)) (.point (false, true)))
    (Law.mix (1/2) (by norm_num) (.point (true, false)) (.point (true, true)))
  operations := .point ()
  p := 99/100
  valid := by norm_num

def graph : EGraph model Label where
  val := Prod.fst
  genE := some
  opE _ _ _ := none
  eraseL _ _ := none
  eraseR _ _ := none
  genE_sound _ _ h := by cases h; rfl
  opE_sound _ _ _ _ h := by contradiction
  eraseL_sound _ _ _ h := by contradiction
  eraseR_sound _ _ _ h := by contradiction
  erase_disjoint _ := .inl fun _ => rfl

theorem lower (e : Label) : 1/20000 ≤ graph.iter grammar 1 e := by
  rcases e with ⟨x, y⟩
  cases x <;> cases y <;>
    norm_num [EGraph.iter, EGraph.step, graph, grammar, Law.mix, Law.point]

theorem cover (j x : Bool)
    (h : ∀ e ∈ ({(false,j), (true,j)} : Finset Label),
      0 < graph.iter grammar 1 e → x ≠ graph.val e) : False :=
  h (x,j) (by cases x <;> simp) (lt_of_lt_of_le (by norm_num) (lower _)) rfl

theorem floorBound (e : Label) (n : ℕ) (hn : 1 ≤ n) :
    1/20000 ≤ (evolve grammar model n).prob {e.2} :=
  (lower (e.2,false)).trans (graph.prob_ge_of_mem_iter grammar (S := {e.2}) (e.2,false) rfl hn)

def table : HornTable grammar model graph id 1 where
  certL _ j := {(false,j), (true,j)}
  certR _ j := {(false,j), (true,j)}
  absorbL _ e := {e.2}
  absorbR _ e := {e.2}
  canL _ _ _ := False
  canR _ _ _ := False
  floor := 1/20000
  floor_pos := by norm_num
  floor_le_one := by norm_num
  memL _ _ _ he _ hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact hx
  memR _ _ _ he _ hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact hx
  eqL _ _ _ _ _ h _ h' := by rw [Set.mem_singleton_iff.mp h, Set.mem_singleton_iff.mp h']
  eqR _ _ _ _ _ h _ h' := by rw [Set.mem_singleton_iff.mp h, Set.mem_singleton_iff.mp h']
  probL_ge _ _ e _ := floorBound e
  probR_ge _ _ e _ := floorBound e
  canL_sound _ x y := cover x y
  canR_sound _ x y := cover y x

theorem zeroRate (j : Bool) :
    table.weightedRate (graph.iter grammar 1) (fun _ => 1) j = 0 := by
  simp [HornTable.weightedRate, HornTable.weightedRateL, HornTable.weightedRateR,
    HornTable.maxWeightL, HornTable.maxWeightR, table]

def q (n : ℕ) := (evolve grammar model n).mass true

theorem recurrence (n : ℕ) : q (n+1) = 1/10000 + 99/100 * (1-q n)^2 := by
  classical
  let u := evolve grammar model n
  have h : u.prob {false} + q n = 1 := by
    change u.prob _ + u.mass true = _
    unfold Law.prob Law.mass
    rw [← Law.expect_add, ← u.expect_const 1]
    congr 1
    funext x
    cases x <;> simp
  rw [← show u.prob {false} = 1-q n by linarith, ← Law.both]
  unfold q
  rw [evolve, Law.mass, expect_step]
  congr 1
  · norm_num [grammar, Law.mix, Law.point, model]
  · change 99/100 * u.expect _ = _
    congr 1
    apply congrArg u.expect
    funext x
    apply congrArg u.expect
    funext y
    cases x <;> cases y <;> simp [model]

theorem no_limit : ¬ ∃ l : ℝ, Tendsto q atTop (𝓝 l) := by
  have alt : ∀ n, (q n ≤ 1/50 ∧ 95/100 ≤ q (n+1)) ∨
      (95/100 ≤ q n ∧ q (n+1) ≤ 1/50) := by
    intro n
    induction n with
    | zero =>
      have h : q 0 = 1/100 := by
        norm_num [q, evolve, reset, Law.mass, Law.expect_map, grammar, Law.mix, Law.point, model]
      left
      rw [recurrence, h]
      norm_num
    | succ n ih =>
      rw [recurrence (n+1)]
      have hu : q (n+1) ≤ 1 := Law.mass_le_one _ _
      rcases ih with h | h
      · exact .inr ⟨h.2, by nlinarith [h.2]⟩
      · exact .inl ⟨h.2, by nlinarith [h.2]⟩
  rintro ⟨l, hl⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hl (1/4) (by norm_num)
  have h := hn n le_rfl
  have h' := hn (n+1) (by omega)
  rw [Real.dist_eq, abs_lt] at h h'
  rcases alt n with a | a <;> linarith

end Oscillation

end Hstar.Diffusion.Quadratic
