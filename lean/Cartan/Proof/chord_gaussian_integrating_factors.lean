import Cartan.Spec.chord_gaussian_integrating_factors

open Set Filter Cartan.PhysicalChordGauge
open scoped Topology

namespace Cartan.Proof

private theorem chordFactorMonotone {momentFn : ℝ → ℝ} {constant singular : ℝ}
    (rate : LowerRate momentFn constant singular) :
    MonotoneOn (fun scale => Real.exp (constant * scale + 2 * singular * Real.sqrt scale) *
      momentFn scale) (Ioi 0) := by
  let exponent := fun scale : ℝ => constant * scale + 2 * singular * Real.sqrt scale
  have productDeriv (scale : ℝ) (positive : 0 < scale) :
      HasDerivAt (fun time => Real.exp (exponent time) * momentFn time)
        (Real.exp (exponent scale) * ((constant + singular / Real.sqrt scale) * momentFn scale +
          deriv momentFn scale)) scale := by
    have coefficient : 2 * singular * (1 / (2 * Real.sqrt scale)) = singular / Real.sqrt scale := by
      field_simp [(Real.sqrt_pos.2 positive).ne']
    have exponentDeriv : HasDerivAt exponent (constant + singular / Real.sqrt scale) scale := by
      rw [← coefficient]
      exact (hasDerivAt_const_mul constant).add ((Real.hasDerivAt_sqrt positive.ne').const_mul _)
    rw [mul_add, ← mul_assoc]
    exact exponentDeriv.exp.mul (rate scale positive).1.hasDerivAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun scale positive => (productDeriv scale positive).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun scale positive => (productDeriv scale positive).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro scale positive
    rw [(productDeriv scale positive).deriv]
    apply mul_nonneg (Real.exp_pos _).le
    linarith only [(rate scale positive).2]

theorem chord_gaussian_integrating_factors : Cartan.Spec.chord_gaussian_integrating_factors := by
  intro half value trace mass area loss drift curvature small large weighted unit
    smallPos scales bounds weightedRate unitRate
  let factor := fun scale : ℝ => Real.exp ((curvature / 4 + loss) * scale +
    2 * (drift * Real.sqrt half) * Real.sqrt scale)
  have factorContinuous : Continuous factor := by dsimp only [factor]; fun_prop
  have factorLimit : Tendsto factor (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have atZero : Tendsto factor (𝓝[>] (0 : ℝ)) (𝓝 (factor 0)) :=
      factorContinuous.continuousAt.continuousWithinAt
    simpa [factor] using atZero
  have weightedLimit : Tendsto (fun scale => factor scale * weighted scale) (𝓝[>] (0 : ℝ))
      (𝓝 (value + trace ^ 2)) := by
    simpa only [one_mul] using factorLimit.mul bounds.diagonal
  have initial : value + trace ^ 2 ≤ factor small * weighted small := by
    apply le_of_tendsto weightedLimit
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds smallPos)]
      with scale positive below
    exact chordFactorMonotone weightedRate positive smallPos (le_of_lt below)
  have largePos := smallPos.trans_le scales
  have unitCompare : Real.exp (curvature / 4 * small) * unit small ≤
      Real.exp (curvature / 4 * large) * unit large := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (chordFactorMonotone unitRate (show small ∈ Ioi 0 from smallPos)
        (show large ∈ Ioi 0 from largePos) scales)
  have unitBound : unit small ≤ peak half large * area * Real.exp (curvature / 4 * (large - small)) := by
    rw [mul_sub, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    calc
      unit small * _ = _ := mul_comm _ _
      _ ≤ Real.exp (curvature / 4 * large) * unit large := unitCompare
      _ ≤ Real.exp (curvature / 4 * large) * (peak half large * area) :=
        mul_le_mul_of_nonneg_left (bounds.unitMass large largePos) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  calc
    value ≤ value + trace ^ 2 := le_add_of_nonneg_right (sq_nonneg trace)
    _ ≤ factor small * weighted small := initial
    _ ≤ factor small * (peak half small * mass + trace ^ 2 * unit small) :=
      mul_le_mul_of_nonneg_left (bounds.splitMass small smallPos) (Real.exp_pos _).le
    _ ≤ envelope half loss drift curvature small large trace mass area := by
      unfold envelope
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add le_rfl
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left unitBound (sq_nonneg trace)

end Cartan.Proof
