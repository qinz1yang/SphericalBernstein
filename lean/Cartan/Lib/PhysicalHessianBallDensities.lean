import Cartan.Lib.PhysicalHessianChartHolder
import Cartan.Lib.PhysicalHessianFiberBlocks
import Cartan.Lib.PhysicalHessianEnergyCore
import Cartan.Lib.SchauderCompactEllipticity
import Cartan.Lib.SchauderJetFamilyBounds
import Cartan.Proof.physical_schauder_gram_slope_positivity

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalHessianBallDensities

open DivergenceJets PhysicalSchauderAtlas PhysicalDistanceHomotopy PhysicalDistanceSchauder
open PhysicalHessianEnergyCore PhysicalHessianFiberBlocks PhysicalHessianChartHolder
open DifferentialGeometry.Analysis.Schauder PhysicalSchauderLinearJets

variable {dim : ℕ}

def principal (integrand : Jet dim → ℝ) (graph : Vec dim → ℝ) (point : Vec dim) :=
  slopePart (slopeGrad integrand) (firstJet graph point)

def mixed (integrand : Jet dim → ℝ) (graph : Vec dim → ℝ) (point : Vec dim) :=
  heightPart (slopeGrad integrand) (firstJet graph point)

def vertical (integrand : Jet dim → ℝ) (graph : Vec dim → ℝ) (point : Vec dim) :=
  heightPart (heightPart integrand) (firstJet graph point)

def volumeDensity (integrand : Jet dim → ℝ) (point : Vec dim) := integrand (point, 0, 0)

def shiftedPotential (integrand : Jet dim → ℝ) (graph : Vec dim → ℝ) (shift factor massFactor : ℝ) (point : Vec dim) :=
  factor * (vertical integrand graph point - EllipticRegularity.fieldDivergence (mixed integrand graph) point) +
    shift * (massFactor * volumeDensity integrand point)

theorem exists_ball_coefficients {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) {height : Height dim}
    (gate : Gate dim center height (49 / 100000)) (trace : HasHolderTrace dim center 2 height)
    (shift factor massFactor : ℝ) (positive : 0 < factor) :
    let integrand := density patch.chart normal
    let graph := height ∘ patch.chart
    ∃ coeff : BallCoefficients (dim + 4),
      coeff.principal = (fun point => factor • principal integrand graph point) ∧
      coeff.potential = shiftedPotential integrand graph shift factor massFactor ∧
      coeff.weight = (fun point => massFactor * volumeDensity integrand point) := by
  let integrand := density patch.chart normal
  let graph := height ∘ patch.chart
  let domain := ball (dim + 4) 3
  have openDomain : IsOpen domain := Metric.isOpen_ball
  have openFiber : IsOpen (openJets (dim + 4)) := Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)
  have maps : MapsTo (firstJet graph) domain (openJets (dim + 4)) := by
    intro point member
    have bound := gate.1 _ (SchauderPatchRayCoordinates.chart_mem patch member)
    have small : |graph point| < 1 / 1024 := by change |height (patch.chart point)| < _; linarith
    exact ⟨member, abs_lt.mp small, mem_univ _⟩
  have graphHolder := chart_trace_holder patch (order := 2) (by decide) trace
  have jetHolder : LocalHolder 1 (1 / 8) (firstJet graph) domain :=
    localHolder_firstJet openDomain (by norm_num) (by norm_num) graphHolder
  have pull {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target] {func : Jet (dim + 4) → Target}
      (reg : ContDiffOn ℝ 2 func (openJets (dim + 4))) : LocalHolder 1 (1 / 8) (func ∘ firstJet graph) domain := by
    have jetReg : LocalHolder 1 (1 / 8) func (openJets (dim + 4)) :=
      localHolder_of_succ openFiber (by norm_num) (by norm_num) reg
    exact isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) openDomain openFiber maps
      (Or.inl le_rfl) jetHolder.1 jetHolder.2 jetReg.1 jetReg.2
  obtain ⟨slopeReg, mixedReg, verticalReg, densityReg⟩ := patch_fiber_blocks tube patch
  have principalReg : LocalHolder 1 (1 / 8) (principal integrand graph) domain := pull slopeReg
  have mixedHolder : LocalHolder 1 (1 / 8) (mixed integrand graph) domain := pull mixedReg
  have verticalHolder : LocalHolder 0 (1 / 8) (vertical integrand graph) domain :=
    localHolder_of_succ openDomain (by norm_num) (by norm_num) (pull verticalReg).1
  have weightReg : ContDiffOn ℝ 2 (volumeDensity integrand) domain :=
    densityReg.comp (show ContDiffOn ℝ 2 (fun point : Vec (dim + 4) => (point, (0 : ℝ), (0 : Vec (dim + 4)))) domain by fun_prop)
      (fun _ member => ⟨member, ⟨by norm_num, by norm_num⟩, mem_univ _⟩)
  have weightHolder : LocalHolder 0 (1 / 8) (volumeDensity integrand) domain :=
    localHolder_of_succ openDomain (by norm_num) (by norm_num) (weightReg.of_le (by decide))
  let coeff := fun point => factor • principal integrand graph point
  let pot := shiftedPotential integrand graph shift factor massFactor
  let weight := fun point => massFactor * volumeDensity integrand point
  have coeffReg : LocalHolder 1 (1 / 8) coeff domain :=
    localHolder_smooth_comp openDomain isOpen_univ (mapsTo_univ ..) (by norm_num) (by norm_num) principalReg
      (show ContDiffOn ℝ ∞ (fun value : Vec (dim + 4) →L[ℝ] Vec (dim + 4) => factor • value) univ by fun_prop)
  have potReg : LocalHolder 0 (1 / 8) pot domain :=
    localHolder_smooth_comp (transform := fun value : ℝ × ℝ × ℝ => factor * (value.1 - value.2.1) + shift * (massFactor * value.2.2))
      openDomain isOpen_univ (mapsTo_univ ..) (by norm_num) (by norm_num)
      (localHolder_prod openDomain verticalHolder (localHolder_prod openDomain (divergence_holder openDomain mixedHolder) weightHolder))
      (show ContDiffOn ℝ ∞ (fun value : ℝ × ℝ × ℝ => factor * (value.1 - value.2.1) + shift * (massFactor * value.2.2)) univ by fun_prop)
  have massReg : LocalHolder 0 (1 / 8) weight domain :=
    localHolder_smooth_comp openDomain isOpen_univ (mapsTo_univ ..) (by norm_num) (by norm_num) weightHolder
      (show ContDiffOn ℝ ∞ (fun value : ℝ => massFactor * value) univ by fun_prop)
  let large := Metric.closedBall (0 : Vec (dim + 4)) 2
  have interior : large ⊆ domain := Metric.closedBall_subset_ball (by norm_num)
  have compact : IsCompact large := isCompact_closedBall ..
  have inside : ball (dim + 4) 2 ⊆ large := Metric.ball_subset_closedBall
  obtain ⟨firstBound, first⟩ := compact_jet_bound openDomain inside interior compact coeffReg
  obtain ⟨secondBound, second⟩ := compact_jet_bound openDomain inside interior compact potReg
  obtain ⟨thirdBound, third⟩ := compact_jet_bound openDomain inside interior compact massReg
  have fluxEq : flux patch.chart normal 1 = slopeGrad integrand := by
    funext jet
    simp [flux, slopeGrad, integrand]
  have forms (point : Vec (dim + 4)) (member : point ∈ domain) :=
    Proof.physical_schauder_gram_slope_positivity (dim + 4) (dim + 6) patch.chart normal 1 (firstJet graph point)
      ((Proof.physical_schauder_patch_ray_rank dim center normal tube patch).2 point member _ (maps member).2.1)
  simp only [fluxEq] at forms
  have symm (point : Vec (dim + 4)) (member : point ∈ domain) (left right : Vec (dim + 4)) :
      ⟪coeff point left, right⟫_ℝ = ⟪left, coeff point right⟫_ℝ := by
    simpa only [coeff, smul_apply, real_inner_smul_left, real_inner_smul_right, principal, slopePart, slopeDerivative] using
      congrArg (factor * ·) ((forms point member).1 left right)
  have strict (point : Vec (dim + 4)) (member : point ∈ large) (vector : Vec (dim + 4)) (nonzero : vector ≠ 0) :
      0 < ⟪coeff point vector, vector⟫_ℝ := by
    simpa only [coeff, smul_apply, real_inner_smul_left, principal, slopePart, slopeDerivative] using
      mul_pos positive ((forms point (interior member)).2 vector nonzero)
  obtain ⟨lower, upper, lowerPos, _, bounds⟩ :=
    SchauderCompactEllipticity.uniform_bounds compact (coeffReg.1.continuousOn.mono interior) strict
  let bound := max firstBound (max secondBound thirdBound)
  exact ⟨⟨coeff, pot, weight, fun point member => symm point (interior (inside member)),
    ⟨lower, upper, lowerPos, fun point member => bounds point (inside member)⟩,
    ⟨bound, SchauderJetFamilyBounds.increase_bound first (le_max_left ..),
      SchauderJetFamilyBounds.increase_bound second ((le_max_left ..).trans (le_max_right ..)),
      SchauderJetFamilyBounds.increase_bound third ((le_max_right ..).trans (le_max_right ..))⟩⟩, rfl, rfl, rfl⟩

end Cartan.PhysicalHessianBallDensities
