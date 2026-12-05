import Cartan.Lib.PhysicalTrialPlaneAlgebra

noncomputable section

open Set MeasureTheory Filter Matrix
open scoped ContDiff Topology

namespace Cartan.PhysicalTrialQuadrature

open PhysicalChamberForms

abbrev radialEnd : ℝ := Real.pi / 2
abbrev angleEnd : ℝ := Real.pi / 6
abbrev segment (right : ℝ) : Measure ℝ := volume.restrict (Ioo 0 right)
abbrev rectangle : Measure (ℝ × ℝ) := (segment radialEnd).prod (segment angleEnd)

theorem rectangle_eq : rectangle = (volume : Measure (ℝ × ℝ)).restrict chamber :=
  Measure.prod_restrict _ _

theorem chamber_measurable : MeasurableSet chamber := measurableSet_Ioo.prod measurableSet_Ioo

theorem ae_interior : ∀ᵐ point ∂rectangle, interior point.1 point.2 := by
  rw [rectangle_eq]
  exact ae_restrict_mem chamber_measurable

def integral (field : ℝ × ℝ → ℝ) := ∫ point, field point ∂rectangle

theorem integral_eq {field : ℝ × ℝ → ℝ} (hi : Integrable field rectangle) :
    integral field = chamberIntegral (fun beta label => field (beta, label)) := by
  rw [integral, integral_prod _ hi, chamberIntegral,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun beta => by
    dsimp only
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]

def jet (test : ℝ × ℝ → ℝ) (point : ℝ × ℝ) : Coords 2 := fun axis =>
  derivAxis axis (fun beta label => test (beta, label)) point.1 point.2

theorem jet_eq {test : ℝ × ℝ → ℝ} {point : ℝ × ℝ} (ht : DifferentiableAt ℝ test point)
    (axis : Fin 2) : jet test point axis =
    fderiv ℝ test point (if axis = 0 then (1, 0) else (0, 1)) := by
  unfold jet derivAxis
  split_ifs
  · exact (ht.hasFDerivAt.comp_hasDerivAt point.1 ((hasDerivAt_id point.1).prodMk (hasDerivAt_const _ point.2))).deriv
  · exact (ht.hasFDerivAt.comp_hasDerivAt point.2 ((hasDerivAt_const _ point.1).prodMk (hasDerivAt_id point.2))).deriv

theorem jet_continuous {test : ℝ × ℝ → ℝ} (ht : ContDiff ℝ ∞ test) (axis : Fin 2) :
    Continuous fun point => jet test point axis := by
  simp_rw [jet_eq ((ht.differentiable (by decide)) _)]
  exact (ht.continuous_fderiv (by decide)).clm_apply continuous_const

def pair (dim : ℕ) (center : PhysicalCenter) (coeff offset : ℝ)
    (first second : ℝ × ℝ → ℝ) (point : ℝ × ℝ) :=
  let geom := geometry dim center point.1 point.2
  geom.density * (jet first point ⬝ᵥ geom.metric⁻¹.mulVec (jet second point) -
    (coeff * geom.potential + offset) * first point * second point)

theorem pair_comm (dim : ℕ) (center : PhysicalCenter) (coeff offset : ℝ) (first second : ℝ × ℝ → ℝ) :
    pair dim center coeff offset first second = pair dim center coeff offset second first := by
  ext point
  dsimp only [pair]
  rw [(PhysicalTrialPlaneAlgebra.inverseMetric_symm dim center point.1 point.2).dotProduct_mulVec_comm]
  ring

theorem pair_measurable {dim : ℕ} {center : PhysicalCenter} (bounds : ChamberBounds dim center)
    (coeff offset : ℝ) {first second : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ first) (hs : ContDiff ℝ ∞ second) :
    AEStronglyMeasurable (pair dim center coeff offset first second) rectangle := by
  rw [rectangle_eq]
  apply ContinuousOn.aestronglyMeasurable _ chamber_measurable
  obtain ⟨hmass, hmetric, hpot⟩ := bounds.regular
  unfold pair
  apply hmass.mul
  apply ContinuousOn.sub _ (((continuousOn_const.mul hpot).add continuousOn_const).mul hf.continuous.continuousOn |>.mul hs.continuous.continuousOn)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hm (row col : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => (geometry dim center p.1 p.2).metric⁻¹ row col) chamber :=
    (continuous_apply col).comp_continuousOn ((continuous_apply row).comp_continuousOn hmetric)
  have hjf (slot : Fin 2) := (jet_continuous hf slot).continuousOn (s := chamber)
  have hjs (slot : Fin 2) := (jet_continuous hs slot).continuousOn (s := chamber)
  exact ((hjf 0).mul (((hm 0 0).mul (hjs 0)).add ((hm 0 1).mul (hjs 1)))).add
    ((hjf 1).mul (((hm 1 0).mul (hjs 0)).add ((hm 1 1).mul (hjs 1))))

theorem jet_linear {first second : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ first) (hs : ContDiff ℝ ∞ second)
    (left right : ℝ) (point : ℝ × ℝ) :
    jet (fun arg => left * first arg + right * second arg) point = left • jet first point + right • jet second point := by
  have hf' := (hf.differentiable (by decide) point).hasFDerivAt
  have hs' := (hs.differentiable (by decide) point).hasFDerivAt
  have combined := (hf'.const_smul left).add (hs'.const_smul right)
  ext axis
  change jet (left • first + right • second) point axis = left * jet first point axis + right * jet second point axis
  rw [jet_eq combined.differentiableAt, jet_eq hf'.differentiableAt, jet_eq hs'.differentiableAt]
  rw [combined.fderiv]
  rfl

theorem pair_expand {dim : ℕ} {center : PhysicalCenter} {coeff offset : ℝ}
    {first second : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ first) (hs : ContDiff ℝ ∞ second)
    (left right : ℝ) (point : ℝ × ℝ) :
    let test := fun arg => left * first arg + right * second arg
    let entry := pair dim center coeff offset
    entry test test point = left ^ 2 * entry first first point +
      (2 * left * right) * entry second first point + right ^ 2 * entry second second point := by
  dsimp only
  unfold pair
  rw [jet_linear hf hs]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [(PhysicalTrialPlaneAlgebra.inverseMetric_symm dim center point.1 point.2).dotProduct_mulVec_comm
    (x := jet first point) (y := jet second point)]
  ring

def combine (first second : tests) : (Fin 2 → ℝ) →ₗ[ℝ] tests :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight first +
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight second

theorem form_combine {dim : ℕ} {center : PhysicalCenter} {coeff offset : ℝ} {first second : tests}
    (hf : ContDiff ℝ ∞ first.val) (hs : ContDiff ℝ ∞ second.val)
    (haa : Integrable (pair dim center coeff offset first.val first.val) rectangle)
    (hba : Integrable (pair dim center coeff offset second.val first.val) rectangle)
    (hbb : Integrable (pair dim center coeff offset second.val second.val) rectangle)
    (coords : Fin 2 → ℝ) :
    form dim center coeff offset (combine first second coords) =
      integral (pair dim center coeff offset first.val first.val) * coords 0 ^ 2 +
      2 * integral (pair dim center coeff offset second.val first.val) * coords 0 * coords 1 +
      integral (pair dim center coeff offset second.val second.val) * coords 1 ^ 2 := by
  let combined := fun arg => coords 0 * first.val arg + coords 1 * second.val arg
  let entry := pair dim center coeff offset
  have heq : form dim center coeff offset (combine first second coords) = chamberIntegral
      (fun beta label => entry combined combined (beta, label)) := by
    dsimp only [form]
    congr 1
    funext beta label
    dsimp only [entry, pair, quadratic]
    change _ * (_ - _ * combined (beta, label) ^ 2) = _ * (_ - _ * combined (beta, label) * combined (beta, label))
    simp only [sq, mul_assoc]
    rfl
  have hexp := fun point => pair_expand (dim := dim) (center := center) (coeff := coeff) (offset := offset)
    hf hs (coords 0) (coords 1) point
  have hcomb : Integrable (entry combined combined) rectangle := by
    simp_rw [show entry combined combined = _ from funext hexp]
    exact ((haa.const_mul _).add (hba.const_mul _)).add (hbb.const_mul _)
  rw [heq, ← integral_eq hcomb]
  unfold integral
  change (∫ p, entry combined combined p ∂rectangle) = _
  simp_rw [show entry combined combined = _ from funext hexp]
  rw [integral_add (f := fun p => coords 0 ^ 2 * _ + (2 * coords 0 * coords 1) * _)
    ((haa.const_mul (coords 0 ^ 2)).add (hba.const_mul (2 * coords 0 * coords 1))) (hbb.const_mul (coords 1 ^ 2)),
    integral_add (haa.const_mul (coords 0 ^ 2)) (hba.const_mul (2 * coords 0 * coords 1))]
  simp only [integral_const_mul]
  ring

end Cartan.PhysicalTrialQuadrature
