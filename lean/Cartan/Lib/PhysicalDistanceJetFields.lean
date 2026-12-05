import Cartan.Defs

noncomputable section

namespace Cartan.PhysicalDistanceJetFields

abbrev JetField (dim : ℕ) := C(Vec dim, ℝ × (Vec dim →L[ℝ] ℝ))

def ofHeight {dim : ℕ} (height : Vec dim → ℝ) (regular : ContDiff ℝ 2 height) : JetField dim :=
  ⟨fun point => (height point, fderiv ℝ height point),
    regular.continuous.prodMk (regular.continuous_fderiv (by decide))⟩

end Cartan.PhysicalDistanceJetFields
