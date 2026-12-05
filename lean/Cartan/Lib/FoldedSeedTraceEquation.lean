import Cartan.Lib.FoldedSeedMeridian
import Cartan.Lib.SeedChamberGeometry

noncomputable section

open Set

namespace Cartan.FoldedSeedTraceEquation

open Folded SharpContinuation FoldedCenterPreparation FoldedEndpointRadialWeights

theorem center_equation {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)} {force : Vec (dim + 6) → ℝ}
    (positive : 0 < param) (buffer : SectionBuffer sectionMap)
    (unit : ∀ beta label, ‖sectionMap beta label‖ = 1)
    (error : ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ time label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      volumeError param sectionMap force axis ![time, label, 0, 0, 0, 0] = 0)
    {beta label : ℝ} (inside : interior beta label) {axis : Vec dim} (axisUnit : ‖axis‖ = 1) :
    let graph := physicalAngularGraph param sectionMap 0
    (physicalGeometry dim graph beta label).trace = force (meridianPoint axis (graph beta label)) := by
  let graph := physicalAngularGraph param sectionMap 0
  let center := dilatedSection param sectionMap
  let time := logRadius (sectionMap beta label 2)
  have inLabels {arg : ℝ} (member : arg ∈ Ioo (0 : ℝ) (Real.pi / 6)) : arg ∈ labels :=
    ⟨by linarith [member.1, Real.pi_pos], member.2.le⟩
  have agree (radial angular : ℝ) (member : interior radial angular) : graph radial angular = center radial angular :=
    FoldedSeedMeridian.zero_graph_eq positive buffer member.1 (inLabels member.2) (unit radial angular)
  have inverse : sectionBeta sectionMap time label = beta :=
    FoldedSeedMeridian.recover_beta buffer inside.1 (inLabels inside.2)
  have entryIn := source_entry buffer inside.1 (inLabels inside.2)
  have radiusPos : 0 < √(1 - center beta label 2 ^ 2) := by
    dsimp only [center]
    rw [dilated_axial positive (unit beta label) entryIn]
    exact (entries positive entryIn).2.2.2
  have err := error axis axisUnit time label inside.2
  let ray := parallelSlice (sectionSlice sectionMap) time label 0
  let foot := center (sectionBeta sectionMap time label) label
  let radius := √(1 - foot 2 ^ 2)
  change radius * ((∏ index : Fin 4, (Real.cos 0 - (measureSlice (sectionSlice sectionMap) param time label).curv index * Real.sin 0)) *
    force (meridianPoint axis !₂[radius * ray 0, radius * ray 1, foot 2, radius * ray 2]) -
    (physicalGeometry dim center (sectionBeta sectionMap time label) label).trace) = 0 at err
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, Finset.prod_const_one, one_mul,
    radius, foot, inverse] at err
  change √(1 - center beta label 2 ^ 2) * (force (meridianPoint axis (graph beta label)) -
    (physicalGeometry dim center beta label).trace) = 0 at err
  change (physicalGeometry dim graph beta label).trace = _
  rw [SeedChamberGeometry.geometry_eq agree dim inside]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp err).resolve_left radiusPos.ne')).symm

end Cartan.FoldedSeedTraceEquation
