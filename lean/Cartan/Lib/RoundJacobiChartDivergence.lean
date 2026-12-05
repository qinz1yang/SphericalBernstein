import Cartan.Lib.GaussianSectionDivergence
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Filter Topology InnerProductSpace
open scoped ContDiff Matrix

namespace Cartan.RoundJacobiChartDivergence

open Round GaussianSection

variable {dim : ℕ} {carrier : Set (Space (dim + 2))} {normal : Space (dim + 2) → Space (dim + 2)}
  {chart : Space dim → Space (dim + 2)} {domain : Set (Space dim)}

def principal (chart : Space dim → Space (dim + 2)) (point : Space dim) : Space dim →L[ℝ] Space dim :=
  gaussDensity chart point • Matrix.toEuclideanCLM (𝕜 := ℝ) ((metric chart point)⁻¹)

theorem divergence_gradient (geometry : NormalTube.IsNormalChart carrier normal chart domain)
    {height : Space dim → ℝ} (smooth : ContDiffOn ℝ ∞ height domain) {point : Space dim} (inside : point ∈ domain) :
    EllipticRegularity.fieldDivergence (fun pos => principal chart pos (gradient height pos)) point =
      gaussDensity chart point * laplace chart point height := by
  let dual := fun pos => (metric chart pos)⁻¹ *ᵥ first height pos
  let velocity := fun pos => ∑ index, dual pos index • first chart pos index
  have detPos (pos) (mem : pos ∈ domain) := Angular.metric_det_pos (geometry.injective_fderiv mem)
  have heightReg (pos) (mem : pos ∈ domain) := smooth.contDiffAt (geometry.isOpen.mem_nhds mem)
  have dualPair (pos) (mem : pos ∈ domain) (row : Fin dim) :
      inner ℝ (first chart pos row) (velocity pos) = first height pos row := by
    simp only [velocity, inner_sum, real_inner_smul_right]
    calc
      _ = ((metric chart pos) *ᵥ dual pos) row := Finset.sum_congr rfl fun index _ => mul_comm ..
      _ = _ := by dsimp only [dual]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (detPos _ mem).ne'), Matrix.one_mulVec]
  have coeff (pos) (mem : pos ∈ domain) : tangentCoeffs chart pos (velocity pos) = dual pos := by
    unfold tangentCoeffs
    rw [show (fun index => inner ℝ (first chart pos index) (velocity pos)) = first height pos from
      funext (dualPair pos mem)]
  have velReg : ContDiffAt ℝ 1 velocity point := by
    apply ContDiffAt.sum
    intro index _
    have dualReg : ContDiffAt ℝ 1 (fun pos => dual pos index) point := by
      change ContDiffAt ℝ 1 (fun pos => ∑ col, (metric chart pos)⁻¹ index col * first height pos col) point
      exact ContDiffAt.sum (s := Finset.univ) fun col _ => (contDiffAt_metric_inv_entry (m := 1)
        ((geometry.contDiffAt_X inside).of_le (by simp)) (detPos _ inside) index col).mul
        (contDiffAt_first (m := 1) ((heightReg _ inside).of_le (by simp)) col)
    exact dualReg.smul (contDiffAt_first (m := 1) ((geometry.contDiffAt_X inside).of_le (by simp)) index)
  have normalZero : normalPart chart point (velocity point) = 0 := by
    simp only [normalPart, tangentPart, coeff point inside, velocity, sub_self]
  have radialZero : inner ℝ (chart point) (velocity point) = 0 := by
    rw [real_inner_comm]
    simp only [velocity, sum_inner, real_inner_smul_left, first, geometry.inner_dX_X inside, mul_zero, Finset.sum_const_zero]
  have component (row col : Fin dim) : inner ℝ (first chart point row) (first velocity point col) =
      second height point row col - ∑ index, tangentCoeffs chart point (second chart point row col) index *
        first height point index := by
    let acc := second chart point row col
    have perpendicular : inner ℝ (normalPart chart point acc) (velocity point) = 0 := by
      rw [real_inner_comm]
      simp only [velocity, sum_inner, real_inner_smul_left, inner_first_normalPart _ _ (detPos _ inside), mul_zero, Finset.sum_const_zero]
    have decompose : inner ℝ acc (velocity point) =
        ∑ index, tangentCoeffs chart point acc index * first height point index := by
      simp only [normalPart, inner_sub_left, tangentPart, sum_inner, real_inner_smul_left, dualPair point inside] at perpendicular
      linarith
    have rowDiff := (contDiffAt_first (m := 1) ((geometry.contDiffAt_X inside).of_le (by simp)) row).differentiableAt one_ne_zero
    have product := (rowDiff.hasFDerivAt.inner ℝ (velReg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have same : (fun pos => inner ℝ (first chart pos row) (velocity pos)) =ᶠ[𝓝 point]
        fun pos => first height pos row := (geometry.eventually_mem inside).mono fun pos mem => dualPair pos mem row
    have deriv := DFunLike.congr_fun ((same.fderiv_eq (𝕜 := ℝ)).symm.trans product) (axis col)
    change second height point col row = inner ℝ (first chart point row) (first velocity point col) +
      inner ℝ (second chart point col row) (velocity point) at deriv
    rw [NormalTube.second_symm ((heightReg _ inside).of_le (by simp)) col row,
      NormalTube.second_symm ((geometry.contDiffAt_X inside).of_le (by simp)) col row] at deriv
    linarith only [deriv, decompose]
  have divergence := divergence_identity (velocity := velocity)
    ((geometry.contDiffAt_X inside).of_le (by simp)) ((geometry.eventually_mem inside).mono detPos) velReg
  have meanZero : mean chart point 0 = 0 := by
    simp [mean, shape, secondForm, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply]
  simp only [normalZero, meanZero, inner_zero_right, add_zero, mul_zero, sub_zero, radialZero, component] at divergence
  refine Eq.trans ?_ divergence.symm
  apply Finset.sum_congr rfl
  intro index _
  apply DFunLike.congr_fun _ (axis index)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [geometry.eventually_mem inside] with pos mem
  have grad : (gradient height pos).ofLp = first height pos := by
    funext col
    calc
      _ = inner ℝ (gradient height pos) (axis col) := by simp only [axis, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
      _ = _ := inner_gradient_left (𝕜 := ℝ) (f := height) (x := pos) (y := axis col)
  change gaussDensity chart pos * (((metric chart pos)⁻¹ *ᵥ (gradient height pos).ofLp) index) = _
  rw [grad, coeff pos mem]

end Cartan.RoundJacobiChartDivergence
