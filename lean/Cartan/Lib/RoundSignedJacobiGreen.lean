import Cartan.Lib.RoundSignedJacobiBallData
import Cartan.Lib.RoundExtension
import Cartan.Lib.ClosedChartGreenFormula
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace Cartan.RoundSignedJacobiGreen

open Round FoldedGateNormalChart EuclidVar.Analysis.GeometricMeasure.Submanifold
open RoundJacobiChartDivergence RoundSignedJacobiFiniteJetFlux

variable {size : ℕ} {surface : Set (Sphere (size + 1))} {normal : Vec (size + 2) → Vec (size + 2)}

abbrev tangGrad (carrier : Set (Vec (size + 2))) (field : Vec (size + 2) → ℝ) (point : Vec (size + 2)) :=
  tangentProjectionT carrier point (gradient field point)

theorem exists_flux (closed : ClosedSurface size surface) (unit : UnitNormal size (inSpace surface) normal)
    {field : Vec (size + 2) → ℝ} (smooth : ContDiff ℝ 2 field) :
    ∃ flux : Vec (size + 2) → Vec (size + 2), ContDiff ℝ 1 flux ∧ EqOn flux (tangGrad (inSpace surface) field) (inSpace surface) := by
  have compact : IsCompact (inSpace surface) := closed.2.1.image continuous_subtype_val
  obtain ⟨extension, extReg, _, represents⟩ := RoundVar.exists_global_extension compact closed.2.2 (k := 1) le_rfl unit.1
  let grad := gradient field
  have reg : ContDiff ℝ 1 grad := ClosedChartGreenFormula.gradient_contDiff_one smooth
  let flux := fun point => grad point - (⟪grad point, extension point⟫_ℝ • extension point + ⟪grad point, point⟫_ℝ • point)
  refine ⟨flux, reg.sub (((reg.inner ℝ extReg).smul extReg).add ((reg.inner ℝ contDiff_id).smul contDiff_id)), ?_⟩
  intro point hp
  obtain ⟨⟨chart, base⟩, atPatch⟩ := closed.2.2 point hp
  obtain ⟨rfl, domain, member, param⟩ := atPatch
  have formula := RoundVar.normalPart_chart (fun _ h => NormalTube.sphere_of_mem h) compact param member hp
    (unit.2 _ _ (RoundVar.chart_patchAt param member)) (grad (chart base))
  change grad (chart base) - tangGrad (inSpace surface) field (chart base) = _ at formula
  dsimp only [flux]
  rw [represents _ hp, ← formula]
  abel

theorem projected_chart {carrier : Set (Vec (size + 2))} (compact : IsCompact carrier)
    {chart : Vec size → Vec (size + 2)} {domain : Set (Vec size)} (param : ParametrizesOn carrier chart domain)
    {site : Vec size} (member : site ∈ domain) {field : Vec (size + 2) → ℝ} (reg : DifferentiableAt ℝ field (chart site)) :
    tangGrad carrier field (chart site) = tangentGradient chart (field ∘ chart) site := by
  let space := tangentSpaceT carrier (chart site)
  let derivMap := fderiv ℝ chart site
  have rangeEq : space = derivMap.toLinearMap.range := by
    change tangentSpaceT carrier _ = _
    rw [tangentSpace_of_mem (RoundVar.chart_mem param member)]
    exact RoundVar.tangentSpace_chart compact param member _
  have belongs (index : Fin size) : first chart site index ∈ space := rangeEq ▸ ⟨axis index, rfl⟩
  apply space.eq_starProjection_of_mem_of_inner_eq_zero
  · apply Submodule.sum_mem
    exact fun index _ => space.smul_mem _ (belongs index)
  · intro vector hv
    rw [rangeEq] at hv
    obtain ⟨preimage, rfl⟩ := hv
    change ⟪gradient field (chart site) - tangentGradient chart (field ∘ chart) site, derivMap preimage⟫_ℝ = 0
    rw [show derivMap preimage = ∑ index, preimage index • first chart site index from by
      conv_lhs => rw [RoundVar.eucl_expand preimage]
      simp only [map_sum, map_smul]; rfl]
    simp only [inner_sum, real_inner_smul_right, inner_sub_left]
    apply Finset.sum_eq_zero
    intro index _
    rw [real_inner_comm (first chart site index) (tangentGradient chart (field ∘ chart) site), inner_first_gradient chart (field ∘ chart)
      (Angular.metric_det_pos (RoundVar.chart_inj param member)) index, inner_gradient_left]
    simp [first, fderiv_comp site reg (RoundVar.chart_differentiableAt param member)]

theorem laplace_eq_div (closed : ClosedSurface size surface) {field : Vec (size + 2) → ℝ} (smooth : ContDiff ℝ 2 field)
    {flux : Vec (size + 2) → Vec (size + 2)} (regular : ContDiff ℝ 1 flux)
    (rep : EqOn flux (tangGrad (inSpace surface) field) (inSpace surface)) {chart : Vec size → Vec (size + 2)}
    {domain : Set (Vec size)} (param : ParametrizesOn (inSpace surface) chart domain) {site : Vec size} (member : site ∈ domain) :
    laplace chart site (field ∘ chart) = tangentialDivergenceT (inSpace surface) flux (chart site) := by
  let value := field ∘ chart
  let velocity := flux ∘ chart
  have compact : IsCompact (inSpace surface) := closed.2.1.image continuous_subtype_val
  have cr := RoundVar.chart_contDiffAt param member
  have pos (base) (hb : base ∈ domain) := Angular.metric_det_pos (RoundVar.chart_inj param hb)
  have gradAt (base) (hb : base ∈ domain) : velocity base = tangentGradient chart value base :=
    (rep (RoundVar.chart_mem param hb)).trans (projected_chart compact param hb (smooth.differentiable (by decide) _))
  have near := eventually_of_mem (param.1.mem_nhds member) pos
  have orth (index : Fin size) : ⟪chart site, first chart site index⟫_ℝ = 0 :=
    RoundVar.chart_perp (fun _ h => NormalTube.sphere_of_mem h) param member (axis index)
  have formula := GaussianSection.divergence_identity (cr.of_le (by simp)) near ((regular.comp_contDiffOn (param.2.1.of_le (by simp))).contDiffAt
    (param.1.mem_nhds member) : ContDiffAt ℝ 1 velocity site)
  have radial : ⟪chart site, velocity site⟫_ℝ = 0 := by simp [gradAt site member, tangentGradient, inner_sum, real_inner_smul_right, orth]
  have normZero : GaussianSection.normalPart chart site (velocity site) = 0 := by
    rw [gradAt site member, GaussianSection.normalPart, tangentPart, coeff_gradient chart value (pos site member)]
    exact sub_self _
  rw [radial, sub_zero, normZero, GaussianSection.mean_eq_sum] at formula
  simp only [inner_zero_right, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at formula
  have principalDiv := divergence_eq_density_mul_laplace chart value (cr.of_le (by simp))
    (smooth.contDiffAt.comp site (cr.of_le (by simp))) near orth
  have equals : (∑ index, first (fun base => GaussianSection.gaussDensity chart base * tangentCoeffs chart base (velocity base) index) site index) =
      EllipticRegularity.fieldDivergence (fun base => principal chart base (gradient value base)) site := by
    apply Finset.sum_congr rfl
    intro index _
    apply DFunLike.congr_fun _ (axis index)
    apply EventuallyEq.fderiv_eq
    filter_upwards [param.1.mem_nhds member] with base hb
    rw [gradAt base hb, principal_gradient, coeff_gradient chart value (pos base hb)]
  have div := RoundVar.tangentialDivergence_chart compact param member (RoundVar.chart_mem param member) flux
  rw [tangentialDivergence_eq_tangentialDivergenceT] at div
  rw [div]
  have equality := (mul_left_cancel₀ (RoundJacobiChartCoefficients.density_positive (pos site member)).ne'
    (formula.trans (equals.trans principalDiv))).symm
  convert equality using 2
  apply Finset.sum_congr rfl
  intro col _
  rw [show first velocity site col = fderiv ℝ flux (chart site) (first chart site col) by
    simp only [first, velocity, fderiv_comp site (regular.differentiable (by decide) _) (RoundVar.chart_differentiableAt param member), ContinuousLinearMap.comp_apply]]

theorem integral_green_zero (closed : ClosedSurface size surface) {flux : Vec (size + 2) → Vec (size + 2)}
    (regular : ContDiff ℝ 1 flux) (tangent : ∀ point ∈ inSpace surface, flux point ∈ tangentSpaceT (inSpace surface) point)
    {test : Vec (size + 2) → ℝ} (smooth : ContDiff ℝ 1 test) :
    (∫ point in inSpace surface, test point * tangentialDivergenceT (inSpace surface) flux point + fderiv ℝ test point (flux point) ∂μH[(size : ℝ)]) = 0 := by
  let carrier := inSpace surface
  have compact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  have manifold := RoundVar.isEuclideanSubmanifold_mono (RoundVar.regular_isEuclideanSubmanifold compact closed.2.2) (by decide : (1 : ℕ∞) ≤ 2) le_top
  let product := fun point => test point • flux point
  obtain ⟨divInt, meanInt, cancel⟩ := submanifold_divergence_identity_compact size (size + 2) carrier univ product manifold
    (smooth.fun_smul regular) isClosed_univ (by simp) (by simpa using compact)
  have normal (point : carrier) : ⟪product point.val, meanCurvature carrier point.val point.property⟫_ℝ = 0 := by
    rw [meanCurvature_eq_meanCurvatureT, real_inner_comm, meanCurvatureT, sum_inner]
    apply Finset.sum_eq_zero
    intro index _
    have mem : tangentFrameT carrier point.val index ∈ tangentSpaceT carrier point.val := Subtype.coe_prop _
    exact ((second_fundamental_form_coreT _ _ _ manifold).1 point.val point.property _ mem _ mem).2 _
      ((tangentSpaceT carrier point.val).smul_mem _ (tangent point.val point.property))
  simp only [normal, integral_zero, neg_zero] at cancel
  let field := fun point => test point * tangentialDivergenceT carrier flux point + fderiv ℝ test point (flux point)
  have integralZero : (∫ point in carrier, field point ∂μHE[size]) = 0 := by
    rw [← integral_subtype_comap compact.measurableSet]
    refine (integral_congr_ae (Eventually.of_forall fun point : carrier => ?_)).trans cancel
    rw [tangentialDivergence_eq_tangentialDivergenceT, ClosedChartGreenFormula.divergence_smul point.val
      (regular.differentiable (by decide) _) (smooth.differentiable (by decide) _),
      show tangentProjectionT carrier point.val (flux point.val) = flux point.val from Submodule.starProjection_eq_self_iff.mpr (tangent _ point.property)]
  rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul, integral_smul_nnreal_measure] at integralZero
  exact (smul_eq_zero.mp integralZero).resolve_left (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

end Cartan.RoundSignedJacobiGreen
