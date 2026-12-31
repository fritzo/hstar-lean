module

public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WitnessSearch

/-! # An exact normal form for existential search over completed inputs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
open StreamOrder MeasureTheory
open PartrecCompiler (num)
local notation "letters" => (fun i => embed (num i))

open Cut.OpenModel (hd tl push hd_pair tl_pair push_at pair_eq)
variable {D : Completion → Prop}

/-- Names, projection, and verification share the same completed argument. -/
theorem Positive.pull {U : Set RealInput} (h : Positive D)
    (read : RealInput → Completion) (d : Completion)
    (decode : ∀ s x, Names letters s x → d •ₐ x = read s)
    (i : ∀ s, s ∈ U ↔ D (read s)) : AnalyticSet U := by
  obtain ⟨Q,j,k⟩ := h
  apply project (j.pre (push (d ○ hd) tl))
  intro s x hx
  simp only [push_at,comp_apply,hd_pair,tl_pair,i,k,decode _ _ hx]

/-- Arbitrary completed constants are allowed, including in the resulting equation.
There is no bound here on the complexity of its two coefficients. -/
theorem normal :
    Positive D ↔ ∃ f g, ∀ x, D x ↔ ∃ y, f •ₐ pair x y = g •ₐ pair x y := by
  refine ⟨?_,fun ⟨f,g,h⟩ => ⟨_,equal f g,h⟩⟩
  intro h
  obtain ⟨d,read,onto,decode⟩ := witness_decoder
  have a : AnalyticSet {s | D (read s)} := h.pull read d decode (fun _ => Iff.rfl)
  obtain ⟨f,g,test⟩ := (solvable_iff num_separated).mpr a
  let u := hd ○ tl
  let v := tl ○ tl
  refine ⟨push (checkLeft ○ u) (push (d ○ u) (f ○ push u v)),
    push (checkRight ○ u) (push hd (g ○ push u v)),fun x => ?_⟩
  simp only [u,v,push_at,comp_apply,hd_pair,tl_pair,pair_eq,check_iff]
  constructor
  · intro hx
    obtain ⟨s,rfl⟩ := onto x
    have n := names_table letters s
    obtain ⟨y,hy⟩ := (test s _ n).mp hx
    exact ⟨pair (table letters s) y,by rw [hd_pair,tl_pair]; exact
      ⟨⟨s,n⟩,decode _ _ n,hy⟩⟩
  rintro ⟨y,⟨s,n⟩,eq,k⟩
  rw [← eq,decode _ _ n]
  exact (test s _ n).mpr ⟨_,k⟩

end Hstar.Observation.Completion.Discovery
