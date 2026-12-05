import Cartan.Lib.FoldedContactJetIntegration
import Cartan.Lib.FoldedHessianIndexComparison

noncomputable section

open Set Filter MeasureTheory

namespace Cartan.FoldedGateJacobiBrackets

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactJetIntegration
open FoldedContactTestIntegral FoldedContactShiftEnergy

variable {dim : ℕ} {sectionMap : Field (Vec 4)} {force : Vec (dim + 6) → ℝ} {height : Field ℝ}

def volumeMultiplier (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) (axis : Vec dim)
    (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  deriv (fun amp => volumeError (parameter dim) sectionMap force axis ![site.1,site.2,amp,0,0,0])
    (height site.1 site.2) / √(1 + (measureSlice (sectionSlice sectionMap) (parameter dim) site.1 site.2).speed ^ 2)

theorem abs_volumeMultiplier (small : SmallVolumeDerivative dim sectionMap force) {axis : Vec dim}
    (unit : ‖axis‖ = 1) (jet : ClosedJet (parameter dim) sectionMap height) {site : ℝ × ℝ} (inside : site ∈ strip) :
    |volumeMultiplier sectionMap force axis height site| ≤ 1 / 65536 := by
  have hj := jet.1 site.1 site.2 (show site.2 ∈ labels from ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩)
  have point := small axis unit site.1 site.2 inside.2 _ hj
  unfold volumeMultiplier
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  linarith only [point]

def volumeDiagonal (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) (axis : Vec dim)
    (height : Field ℝ) (factor : ℝ) (test : chamberTests) : ℝ :=
  ∫ site, (factor * volumeMultiplier sectionMap force axis height site) *
    (weight (sectionSlice sectionMap) (parameter dim) site * test.val site ^ 2) ∂CylinderTestJets.stripMeasure

theorem volume_diagonal_bound (hp : 0 ≤ parameter dim) (regular : Regular (sectionSlice sectionMap))
    (small : SmallVolumeDerivative dim sectionMap force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (jet : ClosedJet (parameter dim) sectionMap height) {factor : ℝ} (hf : |factor| ≤ 1) (test : chamberTests) :
    |volumeDiagonal sectionMap force axis height factor test| ≤
      (1 / 65536) * energySq (parameter dim) sectionMap (testField test) := by
  let points := sectionSlice sectionMap
  let energy := energyJet points (parameter dim) test
  let term := fun site => (factor * volumeMultiplier sectionMap force axis height site) *
    (weight points (parameter dim) site * test.val site ^ 2)
  have finite := energy_integrable hp regular test
  have pointwise : ∀ᵐ site ∂CylinderTestJets.stripMeasure, ‖term site‖ ≤ (1 / 65536) * energy site := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    have hw : 0 ≤ weight points (parameter dim) site := weight_nonneg hp regular inside
    have coefficient : |factor * volumeMultiplier sectionMap force axis height site| ≤ 1 / 65536 := by
      rw [abs_mul]
      simpa using mul_le_mul hf (abs_volumeMultiplier small unit jet inside) (abs_nonneg _) zero_le_one
    dsimp only [term, energy]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hw (sq_nonneg _)), energy_jet_norm]
    exact (mul_le_mul_of_nonneg_right coefficient (mul_nonneg hw (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hw) (by norm_num))
  have estimate := norm_integral_le_of_norm_le (finite.const_mul (1 / 65536)) pointwise
  rw [Real.norm_eq_abs, integral_const_mul] at estimate
  rw [energy_sq_eq, chamber_eq finite]
  exact estimate

def forcedDiagonal (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) (axis : Vec dim)
    (height : Field ℝ) (factor : ℝ) (test : chamberTests) : ℝ :=
  areaHessian (parameter dim) sectionMap height test + volumeDiagonal sectionMap force axis height factor test

def reserve : ℝ := 4490201 / 5242880000

theorem reserve_pos : 0 < reserve := by norm_num [reserve]

theorem forced_brackets (hp : 0 ≤ parameter dim) (regular : Regular (sectionSlice sectionMap))
    (hessian : HessianBounds (parameter dim) sectionMap) (small : SmallVolumeDerivative dim sectionMap force)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (smooth : ChamberSmooth height) (jet : ClosedJet (parameter dim) sectionMap height)
    {factor : ℝ} (hf : |factor| ≤ 1) :
    Spectral.BracketsIndex 2
      (fun test => forcedDiagonal sectionMap force axis height factor test - reserve * energySq (parameter dim) sectionMap (testField test))
      (fun test => forcedDiagonal sectionMap force axis height factor test + reserve * energySq (parameter dim) sectionMap (testField test)) := by
  have diff (test : chamberTests) := hessian.change height smooth jet 1 (right_mem_Icc.mpr zero_le_one) test
  simp only [one_mul] at diff
  apply FoldedHessianIndexComparison.brackets_of_comparison hessian.center
  · intro test
    dsimp only [forcedDiagonal, reserve]
    linarith only [(abs_le.mp (diff test)).1, (abs_le.mp (volume_diagonal_bound hp regular small unit jet hf test)).1]
  · intro test
    dsimp only [forcedDiagonal, reserve]
    linarith only [(abs_le.mp (diff test)).2, (abs_le.mp (volume_diagonal_bound hp regular small unit jet hf test)).2]

end Cartan.FoldedGateJacobiBrackets
