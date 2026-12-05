import Cartan.Spec.cartan_binding_angle_cartesian_germ
import Cartan.Lib.ClampedBindingRowFactors
import Cartan.Lib.BindingOddBandPolynomials
import Cartan.Lib.BindingPlaneInvariants
import Cartan.Lib.FoldedBindingBaseRegularity

noncomputable section

open Set Filter
open scoped ContDiff Topology Polynomial

namespace Cartan.Proof

open BindingDiagonalTrace BindingPlaneInvariants BindingOddBandPolynomials
open FoldedBindingBaseRegularity ClampedBindingRowFactors

private def radialWeight (scale : ℝ) (band : ℕ) (radial : ℝ) : ℝ :=
  (√(stretch scale radial))⁻¹ ^ 3 * (stretch scale radial)⁻¹ ^ (3 * band)

private theorem radialWeight_at (scale : ℝ) (band : ℕ) (point : Vec 2)
    (pos : 0 < stretch scale (square point)) :
    ContDiffAt ℝ ∞ (fun arg => radialWeight scale band (square arg)) point := by
  have str : ContDiffAt ℝ ∞ (fun arg => stretch scale (square arg)) point := by unfold stretch; fun_prop
  have den := pos.ne'
  have root := (Real.sqrt_pos.mpr pos).ne'
  unfold radialWeight
  fun_prop (disch := assumption)

private theorem radialWeight_eq (scale : ℝ) (band : ℕ) {radius : ℝ} (pos : 0 ≤ radius) :
    √(native scale (radius ^ 2)) ^ 3 * native scale (radius ^ 2) ^ (3 * band) =
      radialWeight scale band (radius ^ 2) * radius ^ (6 * band + 3) := by
  rw [show 6 * band + 3 = 2 * (3 * band) + 3 by omega, pow_add, pow_mul radius 2 (3 * band)]
  unfold radialWeight native
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq pos]
  simp only [div_eq_mul_inv, mul_pow]
  ring

private theorem match_band (scale : ℝ) (band : ℕ) {radius : ℝ} (pos : 0 ≤ radius)
    (sine amplitude angular lifted : ℝ)
    (matchAngular : (radius ^ 3 * sine) * lifted = radius ^ (6 * band + 3) * angular) :
    √(native scale (radius ^ 2)) ^ 3 *
        (native scale (radius ^ 2) ^ (3 * band) * amplitude * angular) =
      (radius ^ 3 * sine) * (radialWeight scale band (radius ^ 2) * amplitude * lifted) := by
  calc
    _ = (√(native scale (radius ^ 2)) ^ 3 * native scale (radius ^ 2) ^ (3 * band)) *
        (amplitude * angular) := by ring
    _ = radialWeight scale band (radius ^ 2) * amplitude * (radius ^ (6 * band + 3) * angular) := by
      rw [radialWeight_eq scale band pos]; ring
    _ = _ := by rw [← matchAngular]; ring

private def angleCoefficient (data : MovingData) (factor : Folded.BandRows) (radial cubicSquare : ℝ) : ℝ :=
  (∑ band : Fin 12, radialWeight secondScale band radial * radialRowAt firstScale (data.seed.rows band) radial *
    evenFactor (chebPoly band) band radial cubicSquare) +
  ∑ band : Fin 96, radialWeight splineScale band radial * factor band (native splineScale radial) *
    evenFactor (legendrePoly band) band radial cubicSquare

private theorem coefficient_smooth (data : MovingData) (factor : Folded.BandRows)
    (smooth : ∀ band, ContDiff ℝ ∞ (factor band)) :
    ContDiff ℝ ∞ (fun point => angleCoefficient data factor (square point) (cubic point ^ 2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  have nn := square_nonneg point
  have weightSeed (band : Fin 12) := radialWeight_at secondScale band point (stretch_second nn)
  have weightFit (band : Fin 96) := radialWeight_at splineScale band point (stretch_spline nn)
  have radial (band : Fin 12) := row_at (data.seed.rows band) square_smooth.contDiffAt nn
  have fit (band : Fin 96) := (smooth band).contDiffAt.comp point
    (native_at square_smooth.contDiffAt (stretch_spline nn).ne')
  have liftBand (poly : ℝ[X]) (band : ℕ) :=
    (evenFactor_smooth poly band square_smooth (cubic_smooth.pow 2)).contDiffAt (x := point)
  unfold angleCoefficient
  apply ContDiffAt.add
  · exact ContDiffAt.sum fun band _ => ((weightSeed band).mul (radial band)).mul (liftBand (chebPoly band) band)
  · exact ContDiffAt.sum fun band _ => ((weightFit band).mul (fit band)).mul (liftBand (legendrePoly band) band)

private theorem small_cap : ∃ cap > (0 : ℝ), ∀ beta ∈ Ioo 0 cap, 0 ≤ Real.sin beta ∧
    native splineScale (Real.sin beta ^ 2) ∈ Ico 0 (clampedKnot 512 14 / 2) := by
  have atZero : ContinuousAt (fun beta : ℝ => native splineScale (Real.sin beta ^ 2)) 0 :=
    (native_at (by fun_prop : ContDiffAt ℝ ∞ (fun beta : ℝ => Real.sin beta ^ 2) 0)
      (stretch_spline (sq_nonneg _)).ne').continuousAt
  have below : native splineScale (Real.sin 0 ^ 2) < clampedKnot 512 14 / 2 := by
    simpa [native] using half_pos first_knot_bounds.1
  obtain ⟨lower, upper, hzero, inside⟩ := (atZero.tendsto.eventually (gt_mem_nhds below)).exists_Ioo_subset
  refine ⟨min upper Real.pi, lt_min hzero.2 Real.pi_pos, ?_⟩
  intro beta hb
  exact ⟨Real.sin_nonneg_of_mem_Icc ⟨hb.1.le, (hb.2.trans_le (min_le_right _ _)).le⟩,
    div_nonneg (sq_nonneg _) (stretch_spline (sq_nonneg _)).le,
    inside ⟨hzero.1.trans hb.1, hb.2.trans_le (min_le_left _ _)⟩⟩

private theorem angle_agrees (data : MovingData) (rows factor : Folded.BandRows) (beta label : ℝ)
    (sinePos : 0 ≤ Real.sin beta)
    (rowsEq : ∀ band, rows band (native splineScale (Real.sin beta ^ 2)) =
      native splineScale (Real.sin beta ^ 2) ^ (3 * band.val) * factor band (native splineScale (Real.sin beta ^ 2))) :
    rowAngle data rows beta label = cubic (sourcePair beta label) *
      angleCoefficient data factor (square (sourcePair beta label)) (cubic (sourcePair beta label) ^ 2) := by
  rw [square_source, cubic_source]
  simp only [rowAngle, FoldedRadialRowModel.angle, FoldedRadialRowModel.rowState, seedAngle,
    angleCoefficient, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro band _
    exact match_band secondScale band sinePos _ _ _ _ (cheb_homogenize band _ _)
  · apply Finset.sum_congr rfl
    intro band _
    rw [rowsEq, mul_comm (legendre _ _) (_ * _)]
    exact match_band splineScale band sinePos _ _ _ _ (legendre_homogenize band _ _)

theorem cartan_binding_angle_cartesian_germ : Cartan.Spec.cartan_binding_angle_cartesian_germ := by
  intro data param rows caps
  choose factor smooth factorEq using fitted_first_factor data param
  let coeff := fun point => angleCoefficient data factor (square point) (cubic point ^ 2)
  let field := fun point => cubic point * coeff point
  have hc : ContDiff ℝ ∞ coeff := coefficient_smooth data factor smooth
  refine ⟨1, zero_lt_one, field, ⟨(cubic_smooth.mul hc).contDiffOn, ?_⟩, ?_, ?_⟩
  · intro point _
    exact ⟨fun perm => by simp only [field, coeff, cubic_permute, square_permute],
      by simp [field, coeff]⟩
  · have jet := cubic_first_jet.mul (hc.differentiable (by simp) 0).hasFDerivAt
    change fderiv ℝ (cubic * coeff) 0 = 0
    rw [jet.fderiv]
    simp [cubic]
  · obtain ⟨cap, pos, small⟩ := small_cap
    refine ⟨cap, pos, ?_⟩
    intro beta hb label _
    obtain ⟨sinePos, nonneg, below⟩ := small beta hb
    apply angle_agrees data rows factor beta label sinePos
    intro band
    have firstSpan := below.trans (half_lt_self first_knot_bounds.1)
    exact ((caps band).2 _ ⟨nonneg, (firstSpan.trans_le first_knot_bounds.2).le⟩
      (Or.inl below.le)).trans (factorEq band _ ⟨nonneg, firstSpan⟩)

end Cartan.Proof
