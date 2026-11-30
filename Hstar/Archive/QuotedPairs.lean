module

public import Hstar.ContinuationClosure
import Hstar.Pair.Approximation

/-!
# Certified constructions with quoted sections

Retain code for both components and check syntactic equality before joining
retractions. Success carries an admissibility proof. This is a computable
certificate language, not yet a verified SKJ interpreter for the whole family.
-/

@[expose] public section

namespace Hstar.Observation

def Code.comp (f g : Code) : Code := .app (.app .compose f) g

theorem Behavior.ofCode_comp (f g : Code) :
    ofCode (.comp f g) = Algebra.comp (ofCode f) (ofCode g) := by
  change app (app (ofCode .compose) (ofCode f)) (ofCode g) = _
  rw [primitive_b_eq]
  rfl

structure CertifiedPair where
  retraction : Code
  sectionCode : Code
  admissible : Algebra.Admissible (Behavior.ofCode retraction) (Behavior.ofCode sectionCode)

namespace CertifiedPair

def ofTerms (r t : Term) (h : Algebra.Admissible (Algebra.denote r : Behavior) (Algebra.denote t)) :
    CertifiedPair where
  retraction := .ofTerm r
  sectionCode := .ofTerm t
  admissible := by simpa only [← Behavior.denote_eq] using h

def seed (i : Fin Term.pairSeeds.length) : CertifiedPair :=
  ofTerms (Term.pairSeeds.get i).1 (Term.pairSeeds.get i).2
    (Behavior.pairSeeds_admissible (List.mem_map.mpr
      ⟨Term.pairSeeds.get i, List.get_mem _ _, rfl⟩))

def continuationArity (n : Nat) : CertifiedPair :=
  ofTerms (Term.continuationArity n) .continuation (by
    rw [Behavior.denote_continuationArity]
    exact (Behavior.continuationArity_exact n).le)

def continuationAll : CertifiedPair :=
  ofTerms .continuationAll .continuation Behavior.continuationAll_exact.le

def post (p : CertifiedPair) : CertifiedPair where
  retraction := .app .compose p.retraction
  sectionCode := .app .compose p.sectionCode
  admissible := by
    change Algebra.Admissible
      (Behavior.app (Behavior.ofCode .compose) (Behavior.ofCode p.retraction))
      (Behavior.app (Behavior.ofCode .compose) (Behavior.ofCode p.sectionCode))
    rw [Behavior.primitive_b_eq]
    exact Algebra.admissible_post p.admissible

def pre (p : CertifiedPair) : CertifiedPair where
  retraction := .app (.ofTerm .cb) p.sectionCode
  sectionCode := .app (.ofTerm .cb) p.retraction
  admissible := by
    change Algebra.Admissible
      (Behavior.app (Behavior.ofCode (.ofTerm .cb)) (Behavior.ofCode p.sectionCode))
      (Behavior.app (Behavior.ofCode (.ofTerm .cb)) (Behavior.ofCode p.retraction))
    rw [← Behavior.denote_eq]
    exact Algebra.admissible_pre p.admissible

def comp (p q : CertifiedPair) : CertifiedPair where
  retraction := .comp p.retraction q.retraction
  sectionCode := .comp q.sectionCode p.sectionCode
  admissible := by
    rw [Behavior.ofCode_comp, Behavior.ofCode_comp]
    exact Algebra.admissible_comp p.admissible q.admissible

/-- The only test is finite syntax equality, not semantic admissibility. -/
def joinRetractions (p q : CertifiedPair) : Option CertifiedPair :=
  if h : p.sectionCode = q.sectionCode then some {
    retraction := .join p.retraction q.retraction
    sectionCode := p.sectionCode
    admissible := by
      rw [← Behavior.sup_ofCode, Algebra.admissible_sup_left]
      exact ⟨p.admissible, by simpa only [h] using q.admissible⟩ }
  else none

theorem joinRetractions_defined (p q : CertifiedPair) (h : p.sectionCode = q.sectionCode) :
    (joinRetractions p q).isSome = true := by
  simp only [joinRetractions, h, reduceDIte, Option.isSome_some]

/-- Instrumented codes in a certificate can always be replaced by finite pure SKJ. -/
theorem terms_admissible (p : CertifiedPair) :
    Algebra.Admissible (Algebra.denote p.retraction.erase : Behavior)
      (Algebra.denote p.sectionCode.erase) := by
  have hr : (Algebra.denote p.retraction.erase : Behavior) = Behavior.ofCode p.retraction :=
    (Behavior.denote_eq _).trans (Behavior.sound p.retraction.erase_equiv)
  have ht : (Algebra.denote p.sectionCode.erase : Behavior) = Behavior.ofCode p.sectionCode :=
    (Behavior.denote_eq _).trans (Behavior.sound p.sectionCode.erase_equiv)
  rw [hr, ht]
  exact p.admissible

end CertifiedPair

inductive PairConstruction where
  | seed : Fin Term.pairSeeds.length → PairConstruction
  | continuationArity : Nat → PairConstruction
  | continuationAll : PairConstruction
  | post : PairConstruction → PairConstruction
  | pre : PairConstruction → PairConstruction
  | comp : PairConstruction → PairConstruction → PairConstruction
  | joinRetractions : PairConstruction → PairConstruction → PairConstruction
  deriving Repr

def PairConstruction.certify : PairConstruction → Option CertifiedPair
  | .seed i => some (.seed i)
  | .continuationArity n => some (.continuationArity n)
  | .continuationAll => some .continuationAll
  | .post p => p.certify.map CertifiedPair.post
  | .pre p => p.certify.map CertifiedPair.pre
  | .comp p q => do return (← p.certify).comp (← q.certify)
  | .joinRetractions p q => do (← p.certify).joinRetractions (← q.certify)

/-- The quoted sharing check succeeds for all finite-arity continuation constructions. -/
theorem continuationArity_quote_join (m n : Nat) :
    (PairConstruction.joinRetractions (.continuationArity m) (.continuationArity n)).certify.isSome =
      true := by
  change (CertifiedPair.joinRetractions (.continuationArity m) (.continuationArity n)).isSome = true
  exact CertifiedPair.joinRetractions_defined (.continuationArity m) (.continuationArity n) rfl

end Hstar.Observation
