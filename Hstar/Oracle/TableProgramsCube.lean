module

public import Hstar.Oracle.TableBits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TableComplete
import Hstar.Oracle.MergeSwitch

/-! # Program counterexamples for every failed table implication
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
open Shallow.Basis (concrete hd_pair tl_pair)
open Reflection.Formal (first second push)
open Reflection.Merge (value_first value_second pair_at)
open DataTerms
local infixr:60 " ◆ " => Term.comp

def lit : Bool → Term
  | false => .bottom
  | true => .app .k .identity

def output (f : Cube → Bool) : Term :=
  let leaf (x y : Bool) :=
    split (second ◆ second) (lit (f (x,y,false))) (lit (f (x,y,true)))
  let next (x : Bool) := split (first ◆ second) (leaf x false) (leaf x true)
  split first (next false) (next true)

def compile (f : Cube → Cube) :=
  push (output fun x => (f x).1)
    (push (output fun x => (f x).2.1) (output fun x => (f x).2.2))

theorem lit_at (a : Bool) (e : Completion) : app (value (lit a)) e = bit a := by
  cases a with
  | false => rw [lit,value_bot,bot_apply,bit]
  | true =>
    rw [lit,value_app]
    exact k_apply ..

theorem output_at {f : Cube → Bool} (m : Monotone f) (a : Cube) :
    app (value (output f)) (input a) = bit (f a) := by
  have x : app (value first) (input a) = bit a.1 := by rw [value_first,input,hd_pair]
  have y : app (value (first ◆ second)) (input a) = bit a.2.1 := by
    rw [value_comp,value_first,value_second,comp_apply,input,tl_pair,hd_pair]
  have z : app (value (second ◆ second)) (input a) = bit a.2.2 := by
    rw [value_comp,value_second,comp_apply,input,tl_pair,tl_pair]
  have leaf (u v : Bool) := split_at _ (lit (f (u,v,false))) (lit (f (u,v,true))) _
    (fun w => f (u,v,w)) (fun _ _ e => m ⟨le_rfl,le_rfl,e⟩) z (lit_at ..) (lit_at ..)
  have next (u : Bool) := split_at _ _ _ _ (fun v => f (u,v,a.2.2))
    (fun _ _ e => m ⟨le_rfl,e,le_rfl⟩) y (leaf u false) (leaf u true)
  exact split_at _ _ _ _ (fun u => f (u,a.2)) (fun _ _ e => m ⟨e,le_rfl⟩) x
    (next false) (next true)

theorem implements {f : Cube → Cube} (m : Monotone f) : Implements (compile f) f := by
  intro a
  rw [compile,pair_at,pair_at,output_at (f := fun x => (f x).1) (fun _ _ e => (m e).1),
    output_at (f := fun x => (f x).2.1) (fun _ _ e => (m e).2.1),
    output_at (f := fun x => (f x).2.2) (fun _ _ e => (m e).2.2)]
  rfl

theorem representable (f : Cube → Cube) : (∃ t, Implements t f) ↔ Monotone f :=
  ⟨fun ⟨_,h⟩ => h.monotone,fun e => ⟨_,implements e⟩⟩

/-- A finite program separates every non-implication, on the named inputs. -/
theorem counterexample {s : Law → Prop} {c : Law} :
    ¬ Entails s c ↔ ∃ (p : Term) (f : Cube → Cube), Implements p f ∧
      (∀ i, s i → Holds f i) ∧ ¬ Holds f c := by
  rw [← complete]
  constructor
  · intro h
    unfold OnCube at h
    obtain ⟨f,d⟩ := not_forall.mp h
    obtain ⟨m,d⟩ := Classical.not_imp.mp d
    obtain ⟨u,v⟩ := Classical.not_imp.mp d
    exact ⟨_,f,implements m,u,v⟩
  rintro ⟨t,f,e,h,g⟩ u
  exact g (u f e.monotone h)

end Hstar.Observation.Completion.TableLaws
