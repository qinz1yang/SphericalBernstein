import Cartan.Lib.RoundSignedJacobiBallData
import Cartan.Lib.RoundSignedJacobiFredholm
import Cartan.Lib.RoundSignedJacobiWeakSections
import Cartan.Lib.EuclideanWeakEulerTests
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundSignedJacobiWeakAction

open Round FoldedGateNormalChart SignedNormalHolderChart GaussianSection
open PhysicalHessianEnergyCore PhysicalWeakTraceLimit
open PhysicalSchauderAtlas (ball Atlas)
open RoundSignedJacobiBallData RoundJacobiChartDivergence RoundSignedJacobiFiniteJetFlux RoundJacobiChartCoefficients

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {collar : Collar dim surface} {time : unitInterval}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

abbrev shifted (operator : collar.sections 2 →L[ℝ] collar.sections 0) (mass : ℝ) :=
  operator + (-mass) • RoundSignedJacobiFredholm.inclusion collar

theorem tested_action (signed : SignedHypersurface dim surface normal) (smoothForce : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator)
    (patch : PhysicalSchauderAtlas.Patch (dim + 4) (dim + 6) (inSpace surface))
    (mass : ℝ) (height : collar.sections 2) {probe : Vec (dim + 4) → ℝ} (test : BallProbe probe) :
    (data signed smoothForce patch time mass).action (collar.rep height ∘ patch.chart) probe =
      ballLoad (rhs patch.chart (collar.rep (shifted operator mass height))) probe := by
  let chart := patch.chart
  let domain := ball (dim + 4) 2
  let value := collar.rep height ∘ chart
  let load := collar.rep (shifted operator mass height) ∘ chart
  let weight := gaussDensity chart
  let coeff := potential chart normal force (time : ℝ)
  let flux := fun site => principal chart site (gradient value site)
  let reaction := fun site => weight site * (mass - coeff site) * value site
  let forcing := fun site => -weight site * load site
  have param := RoundRegularSchauderAtlas.parametrizes signed.closed.2.2 patch
  have smaller : domain ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have chartReg (site) (member : site ∈ domain) := RoundVar.chart_contDiffAt param (smaller member)
  have pos (site) (member : site ∈ domain) := Angular.metric_det_pos (RoundVar.chart_inj param (smaller member))
  have valueReg : ContDiffOn ℝ 2 value domain :=
    (contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm height.val).regular).comp_contDiffOn
      ((param.2.1.mono smaller).of_le (by simp))
  have fluxReg : ContDiffOn ℝ 1 flux domain := by
    intro site member
    have grad := ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp site
      ((valueReg.contDiffAt (Metric.isOpen_ball.mem_nhds member)).fderiv_right (m := 1) (by decide))
    exact (((principal_smooth (chartReg site member) (pos site member)).of_le (by simp)).clm_apply grad).contDiffWithinAt
  have reactionCont : ContinuousOn reaction domain := by
    intro site member
    have term := potential_smooth (time : ℝ) (chartReg site member)
      (signed.unit.1 _ _ (RoundVar.chart_patchAt param (smaller member))) smoothForce (pos site member)
    exact (((density_smooth (chartReg site member) (pos site member)).continuousAt.mul
      (continuousAt_const.sub term.continuousAt)).mul
      (valueReg.contDiffAt (Metric.isOpen_ball.mem_nhds member)).continuousAt).continuousWithinAt
  have identity (site) (member : site ∈ domain) :
      DivergenceJets.fieldDivergence flux site = reaction site - forcing site := by
    rw [← PhysicalHessianChartHolder.divergence_eq
      ((fluxReg.contDiffAt (Metric.isOpen_ball.mem_nhds member)).differentiableAt one_ne_zero)]
    have perpendicular (index : Fin (dim + 4)) : ⟪chart site, first chart site index⟫_ℝ = 0 :=
      RoundVar.chart_perp (fun _ hp => NormalTube.sphere_of_mem hp) param (smaller member) (axis index)
    rw [show EllipticRegularity.fieldDivergence flux site = _ from
      divergence_eq_density_mul_laplace chart value ((chartReg site member).of_le (by simp))
        (valueReg.contDiffAt (Metric.isOpen_ball.mem_nhds member))
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds member) pos) perpendicular]
    have applied := action height (chart site) ⟨chart, site⟩ (RoundVar.chart_patchAt param (smaller member))
    have formula : load site = laplace chart site value + (coeff site - mass) * value site := by
      change collar.rep (operator height) (chart site) + (-mass) * value site = _
      rw [applied]
      simp only [jacobi, coeff, potential, value, Function.comp_apply, map_smul, smul_eq_mul]
      ring
    dsimp only [reaction, forcing]
    rw [formula]
    change weight site * _ = _
    ring
  have probeReg : ContDiff ℝ 1 probe := test.1.of_le (by simp)
  have fluxInt : IntegrableOn (fun site => fderiv ℝ probe site (flux site)) domain := by
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport probe)
    · exact ContinuousOn.integrableOn_compact test.2.1 ((probeReg.continuous_fderiv one_ne_zero).continuousOn.clm_apply
        (fluxReg.continuousOn.mono test.2.2))
    · intro site outside
      simp [fderiv_of_notMem_tsupport ℝ outside]
  have reactInt := (DivergenceJets.integrable_mul_local_test reactionCont probeReg.continuous test.2.1 test.2.2).integrableOn (s := domain)
  have loadCont : ContinuousOn forcing domain := fun site member =>
    ((density_smooth (chartReg site member) (pos site member)).continuousAt.neg.mul
      ((contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm (shifted operator mass height).val).regular).continuous.continuousAt.comp
        (chartReg site member).continuousAt)).continuousWithinAt
  have loadInt := (DivergenceJets.integrable_mul_local_test loadCont probeReg.continuous test.2.1 test.2.2).integrableOn (s := domain)
  have parts := DivergenceJets.fieldDivergence_weak Metric.isOpen_ball fluxReg probeReg test.2.1 test.2.2
  change (∫ site in domain, ⟪flux site, gradient probe site⟫_ℝ + reaction site * probe site) =
    ∫ site in domain, forcing site * probe site
  simp only [inner_gradient_right, conj_trivial]
  rw [integral_add fluxInt reactInt, parts]
  have replace : (∫ site in domain, DivergenceJets.fieldDivergence flux site * probe site) =
      ∫ site in domain, reaction site * probe site - forcing site * probe site :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun site member => by rw [identity site member, sub_mul]
  rw [replace, integral_sub reactInt loadInt]
  ring

private theorem load_eq_on_unit {size : ℕ} {left right : Vec size → ℝ}
    (leftCont : ContinuousOn left (ball size 1)) (rightCont : ContinuousOn right (ball size 1))
    (pair : ∀ test : Vec size → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ ball size 1 →
      ballLoad left test = ballLoad right test) : EqOn left right (ball size 1) := by
  let unit := ball size 1
  have inside : unit ⊆ ball size 2 := Metric.ball_subset_ball (by norm_num)
  have ae : ∀ᵐ point ∂volume, point ∈ unit → (left - right) point = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((leftCont.sub rightCont).locallyIntegrableOn Metric.isOpen_ball.measurableSet)
    intro test regular compact support
    have localize (field : Vec size → ℝ) : ballLoad field test = ∫ point, field point * test point := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro point outside
      rw [image_eq_zero_of_notMem_tsupport (fun hp => outside (inside (support hp))), mul_zero]
    have equal := pair test regular compact support
    rw [localize, localize] at equal
    have leftInt := DivergenceJets.integrable_mul_local_test leftCont regular.continuous compact support
    have rightInt := DivergenceJets.integrable_mul_local_test rightCont regular.continuous compact support
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    simp_rw [mul_comm (test _)]
    rw [integral_sub leftInt rightInt, equal, sub_self]
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ Metric.isOpen_ball leftCont rightCont
  filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ae] with point zero
  exact sub_eq_zero.mp zero

theorem shifted_eq_of_weak (signed : SignedHypersurface dim surface normal) (smoothForce : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) (atlas : Atlas (dim + 4) (dim + 6) (inSpace surface))
    (mass : ℝ) (height : collar.sections 2) (load : collar.sections 0)
    (value : Fin atlas.count → Vec (dim + 4) → ℝ) (derivative : Fin atlas.count → Vec (dim + 4) → Vec (dim + 4))
    (equation : ∀ index, WeakEquation (data signed smoothForce (atlas.patch index) time mass)
      (rhs (atlas.patch index).chart (collar.rep load)) (value index) (derivative index))
    (represents : ∀ index, (collar.rep height ∘ (atlas.patch index).chart =ᵐ[volume.restrict (ball (dim + 4) 1)] value index) ∧
      (gradient (collar.rep height ∘ (atlas.patch index).chart) =ᵐ[volume.restrict (ball (dim + 4) 1)] derivative index)) :
    shifted operator mass height = load := by
  apply RoundSignedJacobiFredholm.section_ext collar
  intro point member
  rw [SchauderAtlasIntrinsicGeometry.radius_one_cover atlas] at member
  obtain ⟨index, site, hs, rfl⟩ := mem_iUnion.mp member
  let patch := atlas.patch index
  let coeff := data signed smoothForce patch time mass
  let field := collar.rep height ∘ patch.chart
  let unit := ball (dim + 4) 1
  have unitIn : unit ⊆ ball (dim + 4) 2 := Metric.ball_subset_ball (by norm_num)
  have fullIn : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have param := RoundRegularSchauderAtlas.parametrizes signed.closed.2.2 patch
  have chartReg {coord} (hc : coord ∈ unit) := RoundVar.chart_contDiffAt param (fullIn (unitIn hc))
  have pos {coord} (hc : coord ∈ unit) := Angular.metric_det_pos (RoundVar.chart_inj param (fullIn (unitIn hc)))
  have continuousLoad (source : collar.sections 0) : ContinuousOn (rhs patch.chart (collar.rep source)) unit := by
    intro coord hc
    exact ((density_smooth (chartReg hc) (pos hc)).continuousAt.neg.mul
      ((contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm source.val).regular).continuous.continuousAt.comp
        (chartReg hc).continuousAt)).continuousWithinAt
  have equal := load_eq_on_unit (continuousLoad (shifted operator mass height)) (continuousLoad load) (by
    intro probe smooth compact support
    have test : BallProbe probe := ⟨smooth, compact, support.trans unitIn⟩
    rw [← tested_action signed smoothForce action patch mass height test, ← equation index probe test]
    have scalar := (ae_restrict_iff' (μ := volume) Metric.isOpen_ball.measurableSet).1 (represents index).1
    have vector := (ae_restrict_iff' (μ := volume) Metric.isOpen_ball.measurableSet).1 (represents index).2
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae scalar, ae_restrict_of_ae vector] with coord scalarEq vectorEq
    by_cases inside : coord ∈ unit
    · change ⟪coeff.principal coord (gradient field coord), gradient probe coord⟫_ℝ +
          coeff.potential coord * field coord * probe coord = _
      rw [show field coord = _ from scalarEq inside, show gradient field coord = _ from vectorEq inside]
    · have outside : coord ∉ tsupport probe := fun hp => inside (support hp)
      simp [image_eq_zero_of_notMem_tsupport outside, gradient, fderiv_of_notMem_tsupport ℝ outside])
  exact mul_left_cancel₀ (neg_ne_zero.mpr (density_positive (pos hs)).ne') (equal hs)

theorem shifted_solution_of_limits (signed : SignedHypersurface dim surface normal) (smoothForce : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) (atlas : Atlas (dim + 4) (dim + 6) (inSpace surface))
    (mass : ℝ) (load : collar.sections 0) (sequence : ℕ → Vec (dim + 6) → ℝ)
    (signedSeq : ∀ step, SignedOn dim surface (sequence step))
    (value : Fin atlas.count → Vec (dim + 4) → ℝ) (derivative : Fin atlas.count → Vec (dim + 4) → Vec (dim + 4))
    (weak : ∀ index, WeakPair 2 (value index) (derivative index) ∧ WeakEquation
      (data signed smoothForce (atlas.patch index) time mass) (rhs (atlas.patch index).chart (collar.rep load))
      (value index) (derivative index))
    (converges : ∀ index, ConvergesOnBall 1 (fun step => sequence step ∘ (atlas.patch index).chart)
      (value index) (derivative index)) : ∃ height, shifted operator mass height = load := by
  obtain ⟨height, represents⟩ := RoundSignedJacobiWeakSections.section_of_weak_solutions signed collar atlas sequence
    signedSeq _ _ value derivative (fun index => rhs_bound signed.closed collar load (atlas.patch index)) weak converges
  exact ⟨height, shifted_eq_of_weak signed smoothForce action atlas mass height load value derivative
    (fun index => (weak index).2) represents⟩

end Cartan.RoundSignedJacobiWeakAction
