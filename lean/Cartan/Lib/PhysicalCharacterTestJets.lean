import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open MeasureTheory

namespace Cartan.PhysicalCharacterTestJets

open PhysicalDistanceHomotopy

abbrev Motion (dim : ℕ) :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Matrix.orthogonalGroup (Fin dim) ℝ) × Bool

def twist {dim : ℕ} (motion : Motion dim) (test : Height dim) : Height dim :=
  let rotate := Polar.actLinearIsometry motion.1.1 motion.1.2
  if motion.2 then fun point => -test (reflection dim (rotate point))
  else fun point => test (rotate point)

theorem twist_regular {dim : ℕ} (motion : Motion dim) {test : Height dim}
    (regular : ContDiff ℝ 2 test) : ContDiff ℝ 2 (twist motion test) := by
  rcases motion with ⟨⟨rotation, orthogonal⟩, reflected⟩
  cases reflected
  · exact regular.comp (Polar.actLinearIsometry rotation orthogonal).contDiff
  · exact (regular.comp ((reflection dim).contDiff.comp
      (Polar.actLinearIsometry rotation orthogonal).contDiff)).neg

def mean {dim : ℕ} (law : ProbabilityMeasure (Motion dim)) (test : Height dim) : Height dim :=
  fun point => ∫ motion, twist motion test point ∂(law : Measure (Motion dim))

abbrev JetField (dim : ℕ) :=
  ContinuousMap (Sphere (dim + 5)) (ℝ × (Vec (dim + 6) →L[ℝ] ℝ))

instance jetFieldContinuousENorm (dim : ℕ) : ContinuousENorm (JetField dim) :=
  @SeminormedAddGroup.toContinuousENorm (JetField dim) inferInstance

def sphereJet {dim : ℕ} (test : Height dim) (regular : ContDiff ℝ 2 test) : JetField dim :=
  ⟨fun point => (test point.val, fderiv ℝ test point.val),
    (regular.continuous.comp continuous_subtype_val).prodMk
      ((regular.continuous_fderiv (by decide)).comp continuous_subtype_val)⟩

def orbitJet {dim : ℕ} (test : Height dim) (regular : ContDiff ℝ 2 test)
    (motion : Motion dim) : JetField dim :=
  sphereJet (twist motion test) (twist_regular motion regular)

end Cartan.PhysicalCharacterTestJets
