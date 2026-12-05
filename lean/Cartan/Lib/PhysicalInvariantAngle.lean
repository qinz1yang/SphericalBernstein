import Cartan.Lib.PhysicalClampedBasisExtension
import Cartan.Lib.FoldedBindingPolynomials
import Cartan.Lib.FoldedLabelReflection
import Cartan.Lib.FittedSquareModel

noncomputable section

open Set Polynomial Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalInvariantAngle

open FoldedBindingPolynomials PhysicalClampedBasisExtension FittedSquareModel

private def seedBand (center : PhysicalCenter) (band : Fin 12) (site : ℝ × ℝ) : ℝ :=
  (√(stretch center.turnStretch site.1))⁻¹ ^ 3 * (stretch center.turnStretch site.1)⁻¹ ^ (3*band.val) *
    radialRowAt center.baseStretch (center.seed.rows band) site.1 *
    homogeneous band.val (fun index => (Chebyshev.T ℝ (2*band.val+1 : ℕ)).coeff (2*index+1))
      (site.1, site.2^2)

private theorem native_regular {scale : ℝ} {site : ℝ × ℝ} (hp : 0 < scale) (inside : site.1 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (fun pos : ℝ × ℝ => native scale pos.1) site := by
  exact contDiffAt_fst.div (by unfold stretch; fun_prop) (stretch_positive hp inside).ne'

private theorem seedBand_regular {center : PhysicalCenter} (basePos : (0 : ℝ) < center.baseStretch)
    (turnPos : (0 : ℝ) < center.turnStretch) (band : Fin 12) {site : ℝ × ℝ} (inside : site.1 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (seedBand center band) site := by
  have natSmooth := native_regular basePos inside
  have rowSmooth : ContDiffAt ℝ ∞ (fun pos : ℝ × ℝ => radialRowAt center.baseStretch (center.seed.rows band) pos.1) site := by
    have chebSmooth (ord : ℕ) : ContDiff ℝ ∞ (cheb ord) := (Chebyshev.T ℝ (ord : ℤ)).contDiff_aeval ∞
    unfold radialRowAt
    fun_prop
  have denominator := stretch_positive turnPos inside
  have polySmooth := homogeneous_smooth band.val (fun index => (Chebyshev.T ℝ (2*band.val+1 : ℕ)).coeff (2*index+1))
  have stretchSmooth : ContDiffAt ℝ ∞ (fun pos : ℝ × ℝ => stretch center.turnStretch pos.1) site := by
    unfold stretch; fun_prop
  unfold seedBand
  fun_prop (disch := first | exact denominator.ne' | exact (Real.sqrt_pos.mpr denominator).ne')

private theorem seed_formula (center : PhysicalCenter) {radius : ℝ} (nonneg : 0 ≤ radius) (sine : ℝ) :
    (radius^3*sine) * (∑ band, seedBand center band (radius^2, radius^3*sine)) =
      seedAngle center.baseStretch center.turnStretch center.seed (radius^2) sine := by
  rw [seedAngle, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro band _
  unfold seedBand
  dsimp only
  rw [show ∀ a b c d f : ℝ, a * (b*c*d*f) = b*c*d*(a*f) by intros; ring]
  rw [odd_homogeneous _ _ (by rw [Chebyshev.natDegree_T]; rfl) (FoldedLabelReflection.odd_cheb band.val)]
  unfold native cheb
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq nonneg]
  simp only [div_eq_mul_inv, mul_pow]
  ring

def cutoff (nativeRad : ℝ) : ℝ :=
  let knot := clampedKnot 256 14
  Real.smoothTransition ((nativeRad - knot / 256) / (knot / 64 - knot / 256))

private theorem cutoff_formula (nativeRad : ℝ) :
    let knot := clampedKnot 256 14
    let shift := (nativeRad - knot / 256) / (knot / 64 - knot / 256)
    cutoff nativeRad = if shift ≤ 0 then 0 else if 1 ≤ shift then 1 else
      Real.exp (-1 / shift) / (Real.exp (-1 / shift) + Real.exp (-1 / (1-shift))) := by
  dsimp only
  unfold cutoff
  dsimp only
  split_ifs with left right
  · exact Real.smoothTransition.zero_of_nonpos left
  · exact Real.smoothTransition.one_of_one_le right
  · simp only [Real.smoothTransition, expNegInvGlue, ite_eq_right left, sub_nonpos, ite_eq_right right, neg_div, one_div]

private def lead (center : PhysicalCenter) (radial : ℝ) : ℝ :=
  ∑ row : Fin 269, extend (spans := 256) row radial * (physicalControl center row 0 : ℝ)

private def tensor (center : PhysicalCenter) (radial angular : ℝ) : ℝ :=
  ∑ row : Fin 269, extend (spans := 256) row radial * ∑ col : Fin 205,
    (physicalControl center row col : ℝ) * extend (spans := 192) col angular

private def splineFactor (center : PhysicalCenter) (site : ℝ × ℝ) : ℝ :=
  let radial := native center.knotStretch site.1
  lead center radial + cutoff radial * (tensor center radial (site.2^2/site.1^3) - lead center radial)

def angle (center : PhysicalCenter) (site : ℝ × ℝ) : ℝ :=
  site.2 * (∑ band, seedBand center band site) +
  site.2 * (√(stretch center.angleStretch site.1))⁻¹ ^ 3 * splineFactor center site

private theorem splineFactor_regular {center : PhysicalCenter} (knotPos : (0 : ℝ) < center.knotStretch)
    {site : ℝ × ℝ} (inside : site.1 ∈ Icc 0 1) : ContDiffAt ℝ 12 (splineFactor center) site := by
  let radial := fun pos : ℝ × ℝ => native center.knotStretch pos.1
  have radialSmooth : ContDiffAt ℝ 12 radial site := (native_regular knotPos inside).of_le (by norm_num)
  have radBasis (row : Fin 269) := (extend_smooth (spans := 256) (by decide) row).contDiffAt.comp site radialSmooth
  have leading : ContDiffAt ℝ 12 (fun pos => lead center (radial pos)) site := by unfold lead; fun_prop
  have knot := first_positive (show 0 < 256 by decide)
  by_cases vanish : site.1 = 0
  · apply leading.congr_of_eventuallyEq
    have atZero : radial site = 0 := by simp [radial, native, vanish]
    have small : radial site < clampedKnot 256 14 / 256 := by rw [atZero]; positivity
    filter_upwards [radialSmooth.continuousAt.eventually_lt continuousAt_const small] with pos bound
    have off : cutoff (radial pos) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    change _ + cutoff (radial pos) * _ = _
    rw [off, zero_mul, add_zero]
  · have angular : ContDiffAt ℝ 12 (fun pos : ℝ × ℝ => pos.2^2 / pos.1^3) site := by fun_prop (disch := positivity)
    have colBasis (col : Fin 205) := (extend_smooth (spans := 192) (by decide) col).contDiffAt.comp site angular
    have sheet : ContDiffAt ℝ 12 (fun pos : ℝ × ℝ => tensor center (radial pos) (pos.2^2 / pos.1^3)) site := by
      unfold tensor; fun_prop
    have window : ContDiffAt ℝ 12 (fun pos => cutoff (radial pos)) site := by
      unfold cutoff; exact Real.smoothTransition.contDiffAt.comp site ((radialSmooth.sub contDiffAt_const).div_const _)
    exact leading.add (window.mul (sheet.sub leading))

theorem angle_regular {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center) {site : ℝ × ℝ}
    (inside : site.1 ∈ Icc 0 1) : ContDiffAt ℝ 12 (angle center) site := by
  obtain ⟨basePos, turnPos, knotPos, anglePos⟩ := bounds.1
  have bands (band : Fin 12) := (seedBand_regular (by exact_mod_cast basePos) (by exact_mod_cast turnPos) band
    inside (center := center)).of_le (by norm_num : (12 : ℕ∞ω) ≤ ∞)
  have spline := splineFactor_regular (center := center) (by exact_mod_cast knotPos) inside
  have pos := stretch_positive (show (0 : ℝ) < center.angleStretch by exact_mod_cast anglePos) inside
  have stretchSmooth : ContDiffAt ℝ 12 (fun pair : ℝ × ℝ => stretch center.angleStretch pair.1) site := by
    unfold stretch; fun_prop
  unfold angle
  fun_prop (disch := first | exact pos.ne' | exact (Real.sqrt_pos.mpr pos).ne')

theorem angle_sample {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center) {beta : ℝ}
    (hb : beta ∈ Icc 0 (Real.pi/2)) (label : ℝ) :
    angle center (Real.sin beta ^ 2, Real.sin beta ^ 3 * Real.sin (3*label)) = physicalAngle center beta label := by
  have radius : 0 ≤ Real.sin beta := Real.sin_nonneg_of_mem_Icc ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩
  have sqMem (arg : ℝ) : Real.sin arg ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith only [Real.sin_sq_add_cos_sq arg, sq_nonneg (Real.cos arg)]⟩
  have radMem := native_mem (show (0 : ℝ) < center.knotStretch by exact_mod_cast bounds.1.2.2.1) (sqMem beta)
  unfold angle physicalAngle
  dsimp only
  rw [seed_formula center radius]
  by_cases zero : Real.sin beta = 0
  · simp [zero]
  · have shape : (Real.sin beta ^ 3 * Real.sin (3*label)) ^ 2 / (Real.sin beta ^ 2)^3 = Real.sin (3*label)^2 := by
      field_simp
    unfold splineFactor lead tensor
    dsimp only
    simp only [shape, extend_eq _ radMem, extend_eq _ (sqMem (3*label)), cutoff_formula, div_eq_mul_inv, inv_pow]
    ring

end Cartan.PhysicalInvariantAngle
