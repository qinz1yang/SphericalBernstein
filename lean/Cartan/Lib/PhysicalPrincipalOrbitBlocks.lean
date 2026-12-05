import Cartan.Lib.PhysicalParallelGramLaw
import Cartan.Lib.PhysicalPrincipalCongruence
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Matrix

namespace Cartan.PhysicalPrincipalOrbitBlocks

open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalChamberForms PhysicalPrincipalCongruence

def curvatures (count : ℕ) (geom : PhysicalGeometry) (meridian : Coords 2) : Coords (count + 3 + 2) :=
  Fin.append (Fin.append (fun _ : Fin count => geom.axialCurv) geom.gapCurv) meridian

def lift (count : ℕ) (basis : SqMat 2) : Coords 2 →ₗ[ℝ] Slope (count + 3 + 2) where
  toFun slope := WithLp.toLp 2 (Fin.append (fun _ : Fin (count + 3) => (0 : ℝ)) (basisᵀ *ᵥ slope))
  map_add' first second := by
    apply PiLp.ext
    intro index
    refine Fin.addCases (fun pos => ?_) (fun pos => ?_) index <;>
      simp [Matrix.mulVec_add, PiLp.add_apply]
    fin_cases pos <;> rfl
  map_smul' scalar slope := by
    apply PiLp.ext
    intro index
    refine Fin.addCases (fun pos => ?_) (fun pos => ?_) index <;>
      simp [Matrix.mulVec_smul, PiLp.smul_apply]
    fin_cases pos <;> rfl

theorem moments (count : ℕ) (points : Field (Vec 4)) (beta label : ℝ)
    (chart : Chart (physicalGeometry (count + 1) points beta label).metric
      (physicalGeometry (count + 1) points beta label).secondForm) :
    let geom := physicalGeometry (count + 1) points beta label
    let curv := curvatures count geom chart.curv
    fiberPotential curv = geom.potential ∧ fiberTrace curv = geom.trace := by
  let geom := physicalGeometry (count + 1) points beta label
  have trace := chart.moments.1
  have squares := chart.moments.2
  change (↑(count + 3 + 2) + ∑ index, curvatures count geom chart.curv index ^ 2 =
    ↑(count + 1 + 4) + _ + _ + _ : Prop) ∧ _
  constructor
  · rw [Fin.sum_univ_add, Fin.sum_univ_add (a := count) (b := 3)]
    simp only [curvatures, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← squares]
    change _ = (↑(count + 1 + 4) + ((geom.metric⁻¹ * geom.secondForm) * (geom.metric⁻¹ * geom.secondForm)).trace +
      ∑ index, geom.gapCurv index ^ 2) + (↑count : ℝ) * geom.axialCurv ^ 2
    push_cast
    ring
  · change (∑ index, curvatures count geom chart.curv index) = (geom.metric⁻¹ * geom.secondForm).trace +
      (∑ index, geom.gapCurv index) + (↑count : ℝ) * geom.axialCurv
    rw [Fin.sum_univ_add, Fin.sum_univ_add (a := count) (b := 3)]
    simp only [curvatures, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← trace]
    ring

theorem lift_norm {metric form : SqMat 2} (chart : Chart metric form) (count : ℕ) (slope : Coords 2) :
    ‖lift count chart.basis slope‖ ^ 2 = quadratic metric⁻¹ slope := by
  have eqn := congruence_dual (metric := metric) chart.unit slope
  rw [chart.metric_eq] at eqn
  rw [← eqn, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := count + 3) (b := 2)]
  simp [lift, quadratic, dotProduct, pow_two]

theorem parallel_blocks (count : ℕ) (geom : PhysicalGeometry) (meridian : Coords 2)
    (basis : SqMat 2) (height : ℝ) (slope : Coords 2) :
    let curv := curvatures count geom meridian
    parallelSlopeSquare curv (height, lift count basis slope) =
      PhysicalParallelGramLaw.slopeSquare (parallelFactor meridian height) (basisᵀ *ᵥ slope) ∧
    (∏ index, parallelFactor curv height index) =
      (Real.cos height - geom.axialCurv * Real.sin height) ^ count *
      (∏ index, parallelFactor geom.gapCurv height index) * (∏ index, parallelFactor meridian height index) := by
  constructor
  · unfold parallelSlopeSquare
    rw [Fin.sum_univ_add (a := count + 3) (b := 2)]
    simp [lift, curvatures, parallelFactor, PhysicalParallelGramLaw.slopeSquare]
  · rw [Fin.prod_univ_add (a := count + 3) (b := 2), Fin.prod_univ_add (a := count) (b := 3)]
    simp [curvatures, parallelFactor]

theorem nondegenerate {count : ℕ} (count_pos : 0 < count) {center : PhysicalCenter}
    (bounds : ChamberBounds (count + 1) center) {beta label : ℝ} (member : interior beta label) :
    let geom := geometry (count + 1) center beta label
    IsUnit geom.metric.det ∧ physicalPoint center beta label 2 ≠ 0 ∧
      ∀ index, gap (physicalPoint center beta label).ofLp index ≠ 0 := by
  obtain ⟨lower, _, lower_pos, _, compare⟩ := bounds.comparison
  have angle_pos : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2]⟩
  have density_pos : 0 < sourceDensity (count + 1) beta label := by
    have := PhysicalChamberOrbitSigns.sin_beta_pos member.1
    have := PhysicalChamberOrbitSigns.cos_beta_pos member.1
    unfold sourceDensity
    positivity
  have nz := (lt_of_lt_of_le (mul_pos lower_pos density_pos) (compare beta label member).1).ne'
  let geom := geometry (count + 1) center beta label
  let point := physicalPoint center beta label
  change Real.sqrt geom.metric.det * (∏ index, gap point.ofLp index) * point 2 ^ count ≠ 0 at nz
  rcases mul_ne_zero_iff.mp nz with ⟨first, axial⟩
  rcases mul_ne_zero_iff.mp first with ⟨area, gaps⟩
  refine ⟨isUnit_iff_ne_zero.mpr (fun eqn => area (by rw [eqn, Real.sqrt_zero])), ?_, ?_⟩
  · intro eqn
    exact axial (by rw [eqn, zero_pow count_pos.ne'])
  · intro index eqn
    exact gaps (Finset.prod_eq_zero (Finset.mem_univ index) eqn)

theorem orbit_scaling (count : ℕ) (points : Field (Vec 4)) (beta label height : ℝ)
    (axial : points beta label 2 ≠ 0) (gaps : ∀ index, gap (points beta label).ofLp index ≠ 0) :
    let geom := physicalGeometry (count + 1) points beta label
    let point := points beta label
    let offset := Round.normalPoint point (compactNormal points beta label) height
    (∏ index, gap offset.ofLp index) * offset 2 ^ count =
      ((∏ index, gap point.ofLp index) * point 2 ^ count) *
      ((Real.cos height - geom.axialCurv * Real.sin height) ^ count *
        ∏ index, parallelFactor geom.gapCurv height index) := by
  let point := points beta label
  let normal := compactNormal points beta label
  let offset := Round.normalPoint point normal height
  let geom := physicalGeometry (count + 1) points beta label
  change point 2 ≠ 0 at axial
  change ∀ index, gap point.ofLp index ≠ 0 at gaps
  have linear_gap (index : Fin 3) : gap offset.ofLp index =
      Real.cos height * gap point.ofLp index + Real.sin height * gap normal.ofLp index := by
    fin_cases index <;> simp [offset, Round.normalPoint, gap] <;> ring
  have gap_eq (index : Fin 3) : gap offset.ofLp index = gap point.ofLp index * parallelFactor geom.gapCurv height index := by
    rw [linear_gap]
    change _ = _ * (Real.cos height - -(gap normal.ofLp index / gap point.ofLp index) * Real.sin height)
    field_simp [gaps index]
    ring
  have axial_eq : offset 2 = point 2 * (Real.cos height - geom.axialCurv * Real.sin height) := by
    change Real.cos height * point 2 + Real.sin height * normal 2 = point 2 *
      (Real.cos height - (-normal 2 / point 2) * Real.sin height)
    field_simp [axial]
    ring
  change (∏ index, gap offset.ofLp index) * offset 2 ^ count = _
  rw [axial_eq]
  simp only [gap_eq, Finset.prod_mul_distrib, mul_pow]
  ring

end Cartan.PhysicalPrincipalOrbitBlocks
