import Cartan.Defs
import Cartan.Lib.SlabForceCone

namespace Cartan.Spec

/-- The lower two by two block of the inverse stretched Gram matrix is the release's signed weighted cofactor block divided by the weighted squared exterior normal. -/
def folded_force_inverse_gram_cofactors : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ frame : Fin 3 → Cartan.Vec 4, let exterior := Cartan.exteriorNormal (fun row => (frame row).ofLp); let weighted := ∑ slot : Fin 4, (if slot = 2 then param else 1) * exterior slot ^ 2; weighted ≠ 0 → ∀ first second : Fin 2, (Cartan.SlabForceCone.stretchedGram param frame)⁻¹ first.succ second.succ = (Cartan.weightedCofactor (fun row slot => (frame row slot : ℂ)) (param : ℂ) first second).re / weighted

end Cartan.Spec
