import Cartan.Lib.BindingDiskCapCoordinates
import Cartan.Lib.BindingDiskDensityDifferentials
import Cartan.Lib.DefiningFunctionMeanTrace
import Cartan.Lib.SphericalMeanOnOverlaps
import Cartan.Lib.RoundSurfaceBridge
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskPatchJets

open Round BindingGateMatrixDisk BindingDiskGraphAlgebra BindingDiskCapCoordinates
open BindingDiskDensityDifferentials SphericalPatchMeanPairings

def defining (dim : ℕ) (height : Vec 5 → ℝ) (point : Vec (dim + 6)) :=
  scalarRead dim point - height (matrixRead dim point)

theorem defining_smooth {dim : ℕ} {height : Vec 5 → ℝ} {point : Vec (dim + 6)}
    (reg : ContDiffAt ℝ ∞ height (matrixRead dim point)) : ContDiffAt ℝ ∞ (defining dim height) point :=
  (scalarRead dim).contDiff.contDiffAt.sub (reg.comp point (matrixRead dim).contDiff.contDiffAt)

theorem defining_first {dim : ℕ} {height : Vec 5 → ℝ} {point : Vec (dim + 6)}
    (reg : ContDiffAt ℝ ∞ height (matrixRead dim point)) (vec : Vec (dim + 6)) :
    fderiv ℝ (defining dim height) point vec = scalarRead dim vec -
      ⟪gradient height (matrixRead dim point), matrixRead dim vec⟫_ℝ := by
  have diff := (scalarRead dim).hasFDerivAt.sub ((reg.differentiableAt (by simp)).hasFDerivAt.comp point (matrixRead dim).hasFDerivAt)
  rw [inner_gradient_left]
  exact congrArg (fun linear : Vec (dim + 6) →L[ℝ] ℝ => linear vec) diff.fderiv

theorem defining_second {dim : ℕ} {height : Vec 5 → ℝ} {point : Vec (dim + 6)}
    (reg : ContDiffAt ℝ ∞ height (matrixRead dim point)) (left right : Vec (dim + 6)) :
    fderiv ℝ (fderiv ℝ (defining dim height)) point left right =
      -⟪fderiv ℝ (gradient height) (matrixRead dim point) (matrixRead dim left), matrixRead dim right⟫_ℝ := by
  have smooth := defining_smooth reg
  have grad := smooth_gradient reg
  have near : ∀ᶠ other in 𝓝 point, ContDiffAt ℝ 2 height (matrixRead dim other) :=
    (matrixRead dim).continuous.continuousAt.tendsto.eventually ((reg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp))
  have agree : (fun other => fderiv ℝ (defining dim height) other right) =ᶠ[𝓝 point]
      fun other => scalarRead dim right - ⟪matrixRead dim right, gradient height (matrixRead dim other)⟫_ℝ := by
    filter_upwards [near] with other hs
    have diff := (scalarRead dim).hasFDerivAt.sub ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp other (matrixRead dim).hasFDerivAt)
    rw [real_inner_comm, inner_gradient_left]
    exact congrArg (fun linear : Vec (dim + 6) →L[ℝ] ℝ => linear right) diff.fderiv
  have leftDiff := (smooth.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have leftRule := leftDiff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) right point)
  have rightRule := (hasFDerivAt_const (𝕜 := ℝ) (scalarRead dim right) point).sub
    ((innerSL ℝ (matrixRead dim right)).hasFDerivAt.comp point ((grad.differentiableAt (by simp)).hasFDerivAt.comp point (matrixRead dim).hasFDerivAt))
  have eqn := congrArg (fun linear : Vec (dim + 6) →L[ℝ] ℝ => linear left)
    (leftRule.fderiv.symm.trans (agree.fderiv_eq.trans rightRule.fderiv))
  simpa [real_inner_comm (matrixRead dim right)] using eqn

theorem up_cont {dim : ℕ} (direction : Vec dim) {height : Vec 5 → ℝ} {matrix : Vec 5}
    (reg : ContDiffAt ℝ ∞ height matrix) (inside : 0 < radiusSq matrix (height matrix)) :
    ContinuousAt (fun pos => up direction pos (height pos) (gradient height pos)) matrix := by
  have slope := (smooth_gradient reg).continuousAt
  have scalar := reg.continuousAt
  have pair : ContinuousAt (fun pos => radialPair pos (height pos) (gradient height pos)) matrix :=
    scalar.sub (continuousAt_id.inner slope)
  have length : ContinuousAt (fun pos => lengthSq pos (height pos) (gradient height pos)) matrix :=
    (continuousAt_const.add (slope.norm.pow 2)).sub (pair.pow 2)
  have front : ContinuousAt (fun pos => raw (dim := dim) (gradient height pos)) matrix :=
    assemble_cont continuousAt_const slope.neg continuousAt_const
  exact (length.sqrt.inv₀ (Real.sqrt_pos.mpr (lengthSq_pos inside _)).ne').smul
    (front.sub (pair.smul (cap_cont direction scalar)))

theorem patch_jets {dim : ℕ} {surface : FoldedGateImages.Surface dim} {radius slab : ℝ} {height : Vec 5 → ℝ}
    (graph : GraphOn surface radius slab height) (positive : 0 < slab) {matrix : Vec 5}
    (member : matrix ∈ ball 0 radius) (inside : 0 < radiusSq matrix (height matrix))
    (reg : ContDiffAt ℝ ∞ height matrix) (direction : Vec dim) {patch : Patch (dim + 4) (dim + 6)}
    (here : patch.At (inSpace (surface : Set _)) (cap direction matrix (height matrix))) :
    let slope := gradient height matrix
    let bend := fderiv ℝ (gradient height) matrix
    let conormal := raw (dim := dim) slope
    let frame := first patch.chart patch.base
    NormalAt patch (up direction matrix (height matrix) slope) ∧
    ∀ row col, ⟪second patch.chart patch.base row col, conormal⟫_ℝ =
      ⟪bend (matrixRead dim (frame row)), matrixRead dim (frame col)⟫_ℝ := by
  let value := height matrix
  let slope := gradient height matrix
  let point := cap direction matrix value
  let length := √(lengthSq matrix value slope)
  let pair := radialPair matrix value slope
  let conormal := raw (dim := dim) slope
  have hm : matrixRead dim point = matrix := by simp [point, cap_assemble]
  have hv : scalarRead dim point = value := by simp [point, cap_assemble]
  have regAt : ContDiffAt ℝ ∞ height (matrixRead dim point) := hm ▸ reg
  have unit : ∀ other ∈ inSpace (dim := dim + 4) (surface : Set _), ‖other‖ = 1 := fun _ hit => RoundVar.norm_of_mem_inSpace hit
  have pointNorm : ‖point‖ = 1 := unit _ (at_mem here)
  have radiusJets := sphere_jets unit here
  have chartReg : ContDiffAt ℝ 2 (defining dim height) (patch.chart patch.base) := by
    rw [here.1]; exact (defining_smooth regAt).of_le (by simp)
  have vanishes : ∀ᶠ coord in 𝓝 patch.base, defining dim height (patch.chart coord) = 0 := by
    have towards : Tendsto patch.chart (𝓝 patch.base) (𝓝[inSpace (surface : Set _)] point) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [here.1, point, value] using here.smoothAt.continuousAt.tendsto, here.locally_mem⟩
    exact (towards.eventually (graph_germ graph positive member inside direction)).mono fun _ eqn => sub_eq_zero.mpr eqn
  have jets := defining_orders' patch.chart patch.base (here.smoothAt.of_le (by simp)) (defining dim height) chartReg vanishes
  have df (vec : Vec (dim + 6)) : fderiv ℝ (defining dim height) (patch.chart patch.base) vec = ⟪vec, conormal⟫_ℝ := by
    rw [real_inner_comm, raw_inner, here.1, defining_first regAt, hm]
  have rawTangent (index) : ⟪first patch.chart patch.base index, conormal⟫_ℝ = 0 := (df _).symm.trans (jets.1 index)
  have rc : ⟪conormal, point⟫_ℝ = pair := by rw [raw_inner, hm, hv, real_inner_comm matrix slope]; rfl
  have cr : ⟪point, conormal⟫_ℝ = pair := (real_inner_comm conormal point).trans rc
  have rr : ⟪point, point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, pointNorm, one_pow]
  have nn : ⟪conormal, conormal⟫_ℝ = 1 + ‖slope‖ ^ 2 := by
    rw [raw_inner]; simp [conormal, raw, real_inner_self_eq_norm_sq]
  have pos : 0 < length := Real.sqrt_pos.mpr (lengthSq_pos inside slope)
  have lenSq : length ^ 2 = 1 + ‖slope‖ ^ 2 - pair ^ 2 := Real.sq_sqrt (lengthSq_pos inside slope).le
  have rawLen : ‖conormal - pair • point‖ = length := by
    apply (sq_eq_sq₀ (norm_nonneg _) pos.le).mp
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      nn, rc, cr, rr, lenSq]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change ‖length⁻¹ • (conormal - pair • point)‖ = 1
    rw [norm_smul, rawLen, norm_inv, Real.norm_eq_abs, abs_of_pos pos, inv_mul_cancel₀ pos.ne']
  · change ⟪patch.chart patch.base, length⁻¹ • (conormal - pair • point)⟫_ℝ = 0
    rw [here.1]
    change ⟪point, _⟫_ℝ = _
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, cr, rr, mul_one, sub_self, mul_zero]
  · intro index
    change ⟪_, length⁻¹ • (conormal - pair • point)⟫_ℝ = _
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, rawTangent, radiusJets.1]
    ring
  · intro row col
    have eqn := jets.2 row col
    rw [df, here.1, defining_second regAt, hm] at eqn
    linarith only [eqn]

end Cartan.BindingDiskPatchJets
