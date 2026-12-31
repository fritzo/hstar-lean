module

public import Hstar.Oracle.CallbackUniverse
import Hstar.Oracle.WorkRows
import Hstar.Oracle.WorkExactImage
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Packaging a set universe in two programs

The first program interprets membership. The second enumerates a stock
of tables up to agreement on data. This works even when neither table
has any finite spelling.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Callbacks
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
local infixr:65 " ◆ " => comp
local notation "C" => embed (Algebra.denote Term.c)
variable {α β : Type} (A : DataPrograms α)

/-- Naming is extensional on the chosen inputs. -/
def Listed (c f : Completion) :=
  ∃ i, ∀ j, pt A j ◆ f = pt A j ◆ app c (A.point i)

theorem write (g : α → Completion) : ∃ c, ∀ i, app c (A.point i) = g i := by
  refine ⟨⨆ i, app (app C (app A.test (A.point i))) (g i),fun j => ?_⟩
  simp only [iSup_app_left,tran_apply]
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le j ?_)
  · by_cases e : i = j
    · rw [e,A.same,identity_apply]
    rw [A.diff _ _ e,bot_apply]
    exact embed_bot_le _
  rw [A.same,identity_apply]

theorem list_stock (r : α → Rel α) :
    ∃ c, Listed A c = stock A (fun p => ∃ i, r i = p) := by
  obtain ⟨c,h⟩ := write A (fun i => A.relTable A (r i))
  refine ⟨c,funext fun f => propext ⟨?_,?_⟩⟩
  · rintro ⟨i,k⟩
    simp only [h,tabulate] at k
    refine ⟨fun j => by rw [k]; exact collect_row _ _,i,same fun x y => ?_⟩
    rw [edge,k,collect_iff]
  rintro ⟨t,i,k⟩
  refine ⟨i,fun j => ?_⟩
  rw [h,tabulate,k]
  exact (t j).eq.symm

theorem of_rows {r : Rel ℕ} (h : models r Rows.theory) (w : WellFounded r)
    (B : DataPrograms (Sets r)) :
    ∃ E c, World B (Listed B c) E ∧ mem B E = belongs r := by
  have u := ((Rows.theory_iff r).mp h).universeOf
  obtain ⟨i,t⟩ := u.zfc.infinite
  have : Infinite (Sets r) := Infinite.of_injective i t
  obtain ⟨_⟩ := nonempty_denumerable (Sets r)
  let d := Denumerable.eqv (Sets r)
  let a (j : Sets r) (x y : Sets r) := Rows.Cell r (d j) x.val y.val
  obtain ⟨c,k⟩ := list_stock B a
  have b : (fun p => ∃ j, a j = p) = Rows.Named r := by
    funext p
    apply propext
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,fun _ _ => Iff.rfl⟩
    rintro ⟨v,l⟩
    obtain ⟨j,rfl⟩ := d.surjective v
    exact ⟨j,same l⟩
  rw [b] at k
  refine ⟨_,c,?_,congrArg rev (read B (rev (belongs r)))⟩
  rw [k]
  exact stock_world B u (InvImage.wf Subtype.val w)

def reindex (d : β ≃ α) : DataPrograms β where
  point := A.point ∘ d
  test := A.test
  enum := A.enum
  enumerate p := by
    rw [A.enumerate]
    exact d.iSup_comp.symm
  same i := A.same (d i)
  diff _ _ t := A.diff _ _ (d.injective.ne t)

/-- The same enumeration and equality test can serve as the set carrier.
Only the indexing in the metatheory changes. -/
theorem realized [Countable α] [Infinite α] :
    ∃ (β : Type) (d : β ≃ α) (E c : Completion),
      World (reindex A d) (Listed (reindex A d) c) E := by
  obtain ⟨r,h,w⟩ := Reflection.Work.Graph.Founded.certified_iff.mp
    (Reflection.Work.Graph.rows.certified false)
  obtain ⟨i,k⟩ := (Rows.zfc h).infinite
  have : Infinite (Sets r) := Infinite.of_injective i k
  obtain ⟨_⟩ := nonempty_denumerable (Sets r)
  obtain ⟨_⟩ := nonempty_denumerable α
  let d := (Denumerable.eqv (Sets r)).trans (Denumerable.eqv α).symm
  obtain ⟨E,c,m,_⟩ := of_rows h w (reindex A d)
  exact ⟨_,d,E,c,m⟩

end Hstar.Observation.Completion.Callbacks
