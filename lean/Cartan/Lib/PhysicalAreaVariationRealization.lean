import Cartan.Lib.PhysicalModelJetBounds
import Cartan.Lib.PhysicalMeridianRayRank
import Cartan.Lib.PhysicalAreaJetDensity
import Cartan.Lib.ShortParallelAreaVariations

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.PhysicalAreaVariationRealization

open PhysicalDistanceMassForms PhysicalDistanceHomotopy PhysicalChamberForms PhysicalTrialQuadrature
open PhysicalSignedChamberIndex PhysicalChamberEndpointEstimate

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem restricted_jet (model : FiberModel dim) (height : SignedHeight dim center) {point : ℝ × ℝ}
    (member : point ∈ chamber) : fieldJet model (restrict dim center height) point =
      model.jet center height.val point.1 point.2 := by
  have germ := restrict_germ height member
  exact Prod.ext germ.self_of_nhds (congrArg (model.liftSlope point.1 point.2)
    (PhysicalTrialCoreFunctions.equal_jet germ))

theorem affine_jet (tube : PhysicalSignedTube.SignedTube dim center normal) (model : FiberModel dim)
    (height direction test : SignedHeight dim center) (outer inner : ℝ) {point : ℝ × ℝ} (member : point ∈ chamber) :
    model.jet center (height + outer • direction + inner • test : SignedHeight dim center).val point.1 point.2 =
      ShortParallelAreaVariations.line (model.jet center height.val point.1 point.2)
        (model.jet center direction.val point.1 point.2) (model.jet center test.val point.1 point.2) outer inner := by
  simp only [← restricted_jet model _ member, ShortParallelAreaVariations.line]
  change PhysicalEndpointSecondVariation.fieldJetMap tube model point member (restrict dim center _) = _
  simp only [map_add, map_smul]
  rfl

def actual (dim : ℕ) (center : PhysicalCenter) (height : Height dim) (point : ℝ × ℝ) :=
  (physicalGeometry dim (displacedSection dim center height) point.1 point.2).density

theorem actual_integrable (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    (height : SignedHeight dim center) : Integrable (actual dim center height.val) rectangle := by
  obtain ⟨data⟩ := PhysicalMeridianRayRank.exists_chamberRay tube bounds
  have signed : SignedC2 dim center height.val := height.property
  let field := PhysicalDistanceJetFields.ofHeight height.val signed.regular
  let part := fun side point => ‖PhysicalAreaJetDensity.weightedBlade data side (PhysicalAreaJetDensity.arguments data field point)‖
  have cont (side : Bool) : Continuous (part side) :=
    ((PhysicalAreaJetDensity.weightedBlade_smooth data side).continuous.comp
      ((PhysicalAreaJetDensity.continuous_arguments data).comp (continuous_const.prodMk continuous_id))).norm
  have integrable : Integrable (part true - part false) rectangle := by
    rw [rectangle_eq]
    exact (((cont true).sub (cont false)).continuousOn.integrableOn_compact
      PhysicalChamberNormVariation.compact_rectangle).mono_set PhysicalChamberNormVariation.chamber_subset_rectangle
  exact integrable.congr (ae_interior.mono fun _ member => (PhysicalAreaJetDensity.density_eq data signed.regular member).symm)

theorem actual_area (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    (height : SignedHeight dim center) : graphArea dim center height.val =
    calibration dim * PhysicalTrialQuadrature.integral (actual dim center height.val) :=
  congrArg (calibration dim * ·) (integral_eq (actual_integrable tube bounds height)).symm

theorem curvature_bound {model : FiberModel dim} (agrees : ModelAgrees model center)
    (bounds : ChamberBounds dim center) {point : ℝ × ℝ} (member : point ∈ chamber) :
    ‖model.curv point.1 point.2‖ ≤ 67 := by
  have hh := (agrees _ _ member).1.le.trans ((bounds.curvature _ _ member).2.1.trans
    (by split <;> norm_num : (if dim = 4 then (4393 : ℝ) else 1346) ≤ 4393))
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 67)).mpr
  intro slot
  have one : (model.curv point.1 point.2 slot) ^ 2 ≤ ∑ index, (model.curv point.1 point.2 index) ^ 2 :=
    Finset.single_le_sum (fun index _ => sq_nonneg (model.curv point.1 point.2 index)) (Finset.mem_univ slot)
  unfold fiberPotential at hh
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (model.curv point.1 point.2 slot), Nat.cast_nonneg (α := ℝ) (dim + 4)]

theorem height_short (tube : PhysicalSignedTube.SignedTube dim center normal) (model : FiberModel dim)
    (height : SignedHeight dim center) (gate : Gate dim center height.val (1 / 2000)) {point : ℝ × ℝ}
    (member : point ∈ chamber) : |(model.jet center height.val point.1 point.2).1| ≤ 1 / 320000 := by
  have hb : point.1 ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self member.1
  have hl : point.2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
  change |height.val (Polar.sectionPoint dim (physicalPoint center point.1 point.2))| ≤ _
  linarith only [gate.1 _ (PhysicalHeightSection.section_mem tube hb hl)]

end Cartan.PhysicalAreaVariationRealization
