import Cartan.Spec.physical_chamber_tangential_test_density
import Cartan.Lib.PhysicalCenterCurveTangentCharts
import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.RegularChamberSectionGradient
import Cartan.Lib.SectionTangentCometric
import Cartan.Lib.ChamberTangentialEnergyAssembly

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.Proof

open PhysicalDistanceSchauder PhysicalHessianEnergyCore PhysicalCenterHausdorffEnergy
open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalChamberForms PhysicalSignedTube
open PhysicalCenterCurveTangentCharts RegularChamberSectionGradient SignedTraceTangentIsometry
open EuclidVar.Analysis.GeometricMeasure.Submanifold

private theorem section_density {dim : ℕ} [NeZero dim] (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (test : Test dim center) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    sectionHeight dim center (testDensity test) site.1 site.2 = sectionHeight dim center test.val site.1 site.2 ^ 2 +
      quadratic (geometry dim center site.1 site.2).metric⁻¹ (sectionJet dim center test.val site.1 site.2) := by
  let radial := physicalPoint center site.1 site.2
  let axisNormal := compactNormal (physicalPoint center) site.1 site.2
  let position := inclusion dim radial
  let tangent := tangentSpaceT (centerSet dim center) position
  let plane := tangent.comap (inclusion dim).toLinearMap
  have hit : position ∈ centerSet dim center := section_member tube inside
  have normal_eq : normal position = inclusion dim axisNormal :=
    tube.sectionNormal site.1 site.2 inside _ (PhysicalSectionRealization.sectionAxis_unit dim)
  have transverse : axisNormal ∉ plane := by
    intro member
    exact normal_transverse tube hit (normal_eq.symm ▸ member)
  have radial_orth : ∀ vec ∈ plane, ⟪vec, radial⟫_ℝ = 0 := by
    intro vec hv
    rw [← (inclusion dim).inner_map_map]
    exact radial_perpendicular hv
  have frame := PhysicalSectionRayDifferential.rayFrame_at tube inside
  have radial_ne : radial ≠ 0 := norm_ne_zero_iff.mp (frame.point_unit.trans_ne one_ne_zero)
  have unit : IsUnit (Matrix.gram ℝ (velocity center site)).det := by
    cases dim with
    | zero => omega
    | succ count => exact (PhysicalPrincipalOrbitBlocks.nondegenerate (by omega : 0 < count) bounds inside).1
  have plane_eq : plane = Submodule.span ℝ (Set.range (velocity center site)) :=
    SectionTangentCometric.section_plane radial_ne frame.perpendicular radial_orth transverse
      (fun idx => velocity_tangent tube inside idx) unit
  obtain ⟨vec, placed⟩ := gradient_in_section tube test radial
  have member : vec ∈ plane := by
    change inclusion dim vec ∈ tangentSpaceT (centerSet dim center) position
    rw [placed]
    exact tangentialGradient_mem _
  have pairings (idx : Fin 2) : ⟪vec, velocity center site idx⟫_ℝ = sectionJet dim center test.val site.1 site.2 idx := by
    rw [← (inclusion dim).inner_map_map, placed]
    exact gradient_velocity tube test inside idx
  have metric := SectionTangentCometric.squared_norm (plane_eq ▸ member) unit _ pairings
  change test.val _ ^ 2 + ‖tangentialGradient _ _ _‖ ^ 2 = test.val _ ^ 2 + _
  apply congrArg (test.val _ ^ 2 + ·)
  rw [← inclusion_apply]
  change ‖tangentialGradient (centerSet dim center) test.val (inclusion dim radial)‖ ^ 2 = _
  rw [← placed, LinearIsometry.norm_map]
  exact metric

theorem physical_chamber_tangential_test_density : Cartan.Spec.physical_chamber_tangential_test_density := by
  intro dim center normal dimension tube bounds test
  have dim_ge : 2 ≤ dim := by omega
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨rotated, reflected⟩ := density_symmetries tube test
  exact ⟨density_continuous tube test, rotated, reflected,
    ChamberTangentialEnergyAssembly.energy_of_section_square dim_ge tube bounds test (testDensity test)
      (fun beta label inside => section_density (site := (beta, label)) dim_ge tube bounds test inside)⟩

end Cartan.Proof
