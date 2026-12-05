import Cartan.Lib.RoundJacobiChartCoefficients
import Cartan.Lib.RoundJacobiInteriorRegularity
import Cartan.Lib.RoundSignedJacobiFredholm
import Cartan.Lib.RoundChartGeometry
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundSignedJacobiKernel

open Round GaussianSection FoldedGateNormalChart SignedNormalHolderChart
open RoundSignedJacobiFiniteJetFlux RoundJacobiChartCoefficients

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {time : unitInterval} {collar : Collar dim surface}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

theorem smoothAlong_of_image (unit : UnitNormal (dim + 4) (inSpace surface) normal)
    (forceSmooth : ContDiff ℝ ∞ force) (action : JacobiAction collar normal force time operator)
    (height : collar.sections 2) (loadSmooth : SmoothAlong (dim + 4) (inSpace surface) (collar.rep (operator height))) :
    SmoothAlong (dim + 4) (inSpace surface) (collar.rep height) := by
  intro point patch atPatch
  obtain ⟨_, domain, baseIn, parametrizes⟩ := atPatch
  let chart := patch.chart
  let value := collar.rep height ∘ chart
  let load := collar.rep (operator height) ∘ chart
  let weight := gaussDensity chart
  let coefficient := potential chart normal force (time : ℝ)
  have regular (site) (member : site ∈ domain) : ContDiffAt ℝ ∞ chart site :=
    RoundVar.chart_contDiffAt parametrizes member
  have positive (site) (member : site ∈ domain) : 0 < (metric chart site).det :=
    Angular.metric_det_pos (RoundVar.chart_inj parametrizes member)
  have valueReg : ContDiffOn ℝ 2 value domain :=
    (contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm height.val).regular).comp_contDiffOn
      (parametrizes.2.1.of_le (by simp))
  have weightReg : ContDiffOn ℝ ∞ weight domain := fun site member =>
    (density_smooth (regular site member) (positive site member)).contDiffWithinAt
  have coeffReg : ContDiffOn ℝ ∞ coefficient domain := fun site member =>
    (potential_smooth (time : ℝ) (regular site member)
      (unit.1 _ _ (RoundVar.chart_patchAt parametrizes member)) forceSmooth (positive site member)).contDiffWithinAt
  have rhsReg : ContDiffOn ℝ ∞ load domain := fun site member =>
    (loadSmooth _ _ (RoundVar.chart_patchAt parametrizes member)).contDiffWithinAt
  apply ContDiffOn.contDiffAt (s := domain) _ (parametrizes.1.mem_nhds baseIn)
  apply RoundJacobiInteriorRegularity.smooth_of_elliptic_equation (field := value)
    (principal := RoundJacobiChartDivergence.principal chart) (potential := fun site => -weight site * coefficient site)
    (load := fun site => -weight site * load site) (by omega) parametrizes.1 valueReg
    (fun site member => (principal_smooth (regular site member) (positive site member)).contDiffWithinAt)
    (weightReg.neg.mul coeffReg) (weightReg.neg.mul rhsReg) (fun site _ => principal_symmetric chart site)
    (fun site member vec nz => principal_positive (positive site member) nz)
  intro site member
  have perpendicular (index : Fin (dim + 4)) : ⟪chart site, first chart site index⟫_ℝ = 0 :=
    RoundVar.chart_perp (fun _ hp => NormalTube.sphere_of_mem hp) parametrizes member (axis index)
  rw [divergence_eq_density_mul_laplace chart value ((regular site member).of_le (by simp))
    (valueReg.contDiffAt (parametrizes.1.mem_nhds member))
    (eventually_of_mem (parametrizes.1.mem_nhds member) positive) perpendicular]
  have applied := action height (chart site) ⟨chart, site⟩ (RoundVar.chart_patchAt parametrizes member)
  have formula : load site = laplace chart site value + coefficient site * value site := by
    rw [show load site = _ from applied]
    simp only [jacobi, coefficient, potential, value, Function.comp_apply, map_smul, smul_eq_mul]
    ring
  rw [formula]
  change weight site * _ = _
  ring

theorem eq_zero_of_kernel (signed : SignedHypersurface dim surface normal)
    (forceSmooth : ContDiff ℝ ∞ force) (kernel : JacobiKernelZero dim surface normal force time)
    (action : JacobiAction collar normal force time operator) {height : collar.sections 2} (zero : operator height = 0) :
    height = 0 := by
  apply RoundSignedJacobiFredholm.eq_zero_of_smooth_kernel kernel action _ zero
  apply smoothAlong_of_image signed.unit forceSmooth action height
  rw [zero]
  exact fun _ _ _ => contDiffAt_const

theorem isInvertible_of_shift (signed : SignedHypersurface dim surface normal)
    (forceSmooth : ContDiff ℝ ∞ force) (kernel : JacobiKernelZero dim surface normal force time)
    (action : JacobiAction collar normal force time operator) {shift : ℝ}
    (shifted : (operator + shift • RoundSignedJacobiFredholm.inclusion collar).IsInvertible) : operator.IsInvertible :=
  RoundSignedJacobiFredholm.isInvertible_of_compact_perturbation
    (fun _ zero => eq_zero_of_kernel signed forceSmooth kernel action zero)
    ((RoundSignedJacobiFredholm.inclusion_compact collar).smul shift) shifted

end Cartan.RoundSignedJacobiKernel
