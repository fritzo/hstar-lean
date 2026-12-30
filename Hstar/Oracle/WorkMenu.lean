module

public import Hstar.Oracle.WorkCoverBounds
public import Hstar.Oracle.WorkCoverLogic
public import Hstar.Oracle.WorkCoverSpec
public import Hstar.Oracle.WorkValid
public import Hstar.Oracle.WorkNegative
public import Hstar.Oracle.WorkOuterRules
public import Hstar.Oracle.WorkTransitiveRules
public import Hstar.Oracle.WorkUniqueLogic
public import Hstar.Oracle.WorkFusionRules
public import Hstar.Oracle.WorkMaskRules
public import Hstar.Oracle.WorkCenterRules
public import Hstar.Oracle.WorkCenterHead

/-! # A menu of certified clauses with independent selection down to individual rows
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
structure Block where
  rules : Bundle
  sound : Certified rules

namespace Block

def take (u : Block) (n : ℕ) : Block where
  rules := u.rules.take n
  sound := u.sound.sub (List.take_subset ..)

def drop (u : Block) (n : ℕ) : Block where
  rules := u.rules.drop n
  sound := u.sound.sub (List.drop_subset ..)

def combine (u w : Block) : Block := ⟨u.rules ++ w.rules,u.sound.append w.sound⟩

def assemble : List Block → Block
  | [] => ⟨[],nil⟩
  | h :: t => h.combine (assemble t)

end Block
namespace Menu

def outer : Block := ⟨Outer.tests,Outer.tests_ok⟩
def exports : Block := ⟨Outer.exports,Outer.exports_ok⟩
def outputs : Block := ⟨Outer.outputs,Outer.outputs_ok⟩
def factor : Block := ⟨Cover.factor,Cover.factor_admissible.certified⟩
def collect : Block := ⟨Cover.collect,Cover.collect_ok⟩
def witnesses : Block := ⟨Cover.logic,Cover.logic_ok⟩
def bounds : Block := ⟨Cover.bounds,Cover.bounds_ok⟩
def action : Block := ⟨Work.direct,direct_ok⟩
def split : Block := ⟨Work.classicalRules,classicalRules_ok⟩
def forms : Block := ⟨Work.formation,formation_ok⟩
def shape : Block := ⟨Work.shapes,shapes_ok⟩
def theorems : Block := ⟨Work.detachment,detachment_ok⟩
def andRules : Block := ⟨Work.conjunction,conjunction_ok⟩
def implication : Block := ⟨Work.asImplication,asImplication_ok⟩
def validKeys : Block := ⟨Work.validity,validity_ok⟩
def backwards : Block := ⟨Work.negativeModus,negativeModus_ok⟩
def valid : Block := ⟨Work.validOrder,validOrder_ok⟩
def invalid : Block := ⟨Work.signedValid,signedValid_ok⟩
def equal : Block := ⟨Work.equality,equality_admissible.certified⟩
def order : Block := ⟨Work.positiveOrder,positiveOrder_ok⟩
def negative : Block := ⟨Work.signedOrder,signedOrder_ok⟩
def constants : Block := ⟨Work.constantOrder,constantOrder_ok⟩
def zero : Block := ⟨Work.zeros,zeros_ok⟩
def nonzero : Block := ⟨Work.nonzeros,nonzeros_ok⟩
def strict : Block := ⟨Work.strictness,strictness_ok⟩
def dichotomy : Block := ⟨Work.dichotomy,dichotomy_ok⟩
def dataEq : Block := ⟨Work.orbitEquality,orbit_admissible.certified⟩
def dataLe : Block := ⟨Work.orbitOrder,orbitOrder_ok⟩
def dataNle : Block := ⟨Work.orbitNegative,orbitNegative_ok⟩
def requests : Block := ⟨Alias.requests,Alias.requests_ok⟩
def closures : Block := ⟨Saturate.constants,Saturate.constants_ok⟩
def recursion : Block := ⟨Saturate.localLaws,Saturate.local_ok⟩
def tests : Block := ⟨Saturate.tests,Saturate.tests_ok⟩
def interval : Block := ⟨Saturate.sandwich,Saturate.sandwich_ok⟩
def unique : Block := ⟨Fixed.positive,Fixed.positive_ok⟩
def notUnique : Block := ⟨Fixed.signed,Fixed.signed_ok⟩
def fixProof : Block := ⟨Fixed.native.bridge,Fixed.native.bridge_ok⟩
def transport : Block := ⟨Fusion.transport,Fusion.transport_ok⟩
def deflations : Block := ⟨Fusion.deflations,Fusion.deflations_ok⟩
def scopes : Block := ⟨Fusion.scopes,Fusion.scopes_ok⟩
def callbacks : Block := ⟨Fusion.callbacks,Fusion.callbacks_ok⟩
def mask : Block := ⟨Fusion.maskLaws,Fusion.maskLaws_ok⟩
def maskStrict : Block := ⟨Fusion.maskStrict,Fusion.maskStrict_ok⟩
def maskUnique : Block := ⟨Fusion.maskUnique,Fusion.maskUnique_ok⟩
def maskOrder : Block := ⟨Fusion.maskPositive,Fusion.maskPositive_ok⟩
def maskFail : Block := ⟨Fusion.maskNegative,Fusion.maskNegative_ok⟩
def conditional : Block := ⟨Fusion.guarded,Fusion.guarded_ok⟩
def products : Block := ⟨Fusion.products,Fusion.products_ok⟩
def live : Block := ⟨Fusion.live,Fusion.live_ok⟩
def endpoints : Block := ⟨Center.endpoints,Center.endpoints_ok⟩
def normal : Block := ⟨Center.normalize,Center.normalize_ok⟩
def complements : Block := ⟨Center.complements,Center.complements_ok⟩
def access : Block := ⟨Center.access,Center.access_ok⟩

def inductionKeys (flip : Bool) : Block := ⟨Alias.inductionKeys flip,Alias.induction_ok flip⟩
def expansion (flip : Bool) : Block :=
  ⟨Alias.expansion flip,Admits.certified (Alias.expansion_admissible flip)⟩
def maskFusion : Block := ⟨Fusion.usingScope Fusion.mask,Fusion.scope_ok Fusion.byMask⟩

/-- Keep negative facts away from arbitrary proof keys. -/
def limited : List Block :=
  [invalid.take 6,shape.take 3,backwards,validKeys]

/-- Formation and signed validity can support detachment.
Proof has only its positive sign in this selection. -/
def localSteps : List Block :=
  [forms,theorems,valid,andRules,implication,strict] ++ limited

def unsigned : List Block := [equal,order,constants,zero,dataEq,dataLe]
def signed : List Block :=
  [negative,nonzero,dataNle,maskFail,invalid.drop 6,shape.drop 3,fixProof.drop 4]

end Menu

end Hstar.Observation.Completion.Reflection.Work
