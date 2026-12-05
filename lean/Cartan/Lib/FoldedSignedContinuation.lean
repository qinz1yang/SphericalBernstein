import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.RoundNormalTube
import Cartan.Lib.SignedSphericalVariation

noncomputable section

open Set

namespace Cartan.Folded

def physicalAngularGraph (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Field (Vec 4) :=
  fun beta label =>
    let axial := sectionMap beta label 2
    let logq := Real.log (axial / √(1 - axial ^ 2))
    let center := dilatedSection param sectionMap beta label
    let radius := √(1 - center 2 ^ 2)
    let point := parallelSlice (sectionSlice sectionMap) logq label (height logq label)
    !₂[radius * point 0, radius * point 1, center 2, radius * point 2]

def signedGraphPath (data : MovingData) (dim : ℕ) (tolerance : ℝ)
    (endpoint : Sphere (dim + 4) → Sphere (dim + 5)) : Prop :=
  let param := 3 / ((dim : ℝ) - 1)
  ∃ rows force, preparedCenter data dim tolerance rows force ∧
    ∃ (family : ℝ → Sphere (dim + 4) → Sphere (dim + 5)) (height : ℝ → Field ℝ),
      let sectionMap := roundSection data rows
      let labels := Icc (-(Real.pi / 6)) (Real.pi / 6)
      ContinuousOn (Function.uncurry family) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      range (family 0) = orbitImage dim (dilatedSection param sectionMap) ∧
      (∀ logq label, height 0 logq label = 0) ∧ family 1 = endpoint ∧
      ∀ time ∈ Icc (0 : ℝ) 1,
        let graph := physicalAngularGraph param sectionMap (height time)
        Round.Embedding (dim := dim + 4) (family time) ∧
        range (family time) = closure {point | ∃ beta ∈ Ioo (0 : ℝ) (Real.pi / 2),
          ∃ label ∈ labels, point ∈ meridianOrbit dim (graph beta label)} ∧
        (∀ logq label, label ∈ labels → |height time logq label| < 1 / 2 ^ 23 ∧
          height time logq (-label) = -height time logq label) ∧
        ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
          (physicalGeometry dim graph beta label).trace =
            (1 - time) * force (meridianPoint axis (graph beta label))

end Cartan.Folded
