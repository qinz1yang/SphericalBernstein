import Cartan.Lib.PhysicalJetLinearization
import Cartan.Lib.NormalTubePatch

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff Matrix

namespace Cartan.HessianGradientForms

open Round

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {dim : ℕ}

abbrev Tensor (dim : ℕ) := Space dim →L[ℝ] Space dim

local instance (size : ℕ) : TopologicalSpace (Tensor size) :=
  (inferInstance : PseudoMetricSpace (Tensor size)).toUniformSpace.toTopologicalSpace
local instance (size : ℕ) : AddCommMonoid (Tensor size) :=
  (inferInstance : NormedAddCommGroup (Tensor size)).toAddCommGroup.toAddCommMonoid
local instance (size : ℕ) : Module ℝ (Tensor size) :=
  (inferInstance : NormedSpace ℝ (Tensor size)).toModule
local instance (size : ℕ) : TopologicalSpace (Tensor size →L[ℝ] ℝ) :=
  (inferInstance : PseudoMetricSpace (Tensor size →L[ℝ] ℝ)).toUniformSpace.toTopologicalSpace
local instance (size : ℕ) : AddCommMonoid (Tensor size →L[ℝ] ℝ) :=
  (inferInstance : NormedAddCommGroup (Tensor size →L[ℝ] ℝ)).toAddCommGroup.toAddCommMonoid
local instance (size : ℕ) : Module ℝ (Tensor size →L[ℝ] ℝ) :=
  (inferInstance : NormedSpace ℝ (Tensor size →L[ℝ] ℝ)).toModule

abbrev Pairing (dim : ℕ) := Tensor dim →L[ℝ] Tensor dim →L[ℝ] ℝ

def entry (row col : Fin dim) : Tensor dim →L[ℝ] ℝ :=
  (EuclideanSpace.proj row).comp (ContinuousLinearMap.apply ℝ _ (axis col))

def contraction (matrix : Square dim) : Tensor dim →L[ℝ] ℝ :=
  ∑ row, ∑ col, matrix row col • entry row col

def diagonal : Tensor dim →L[ℝ] ℝ := ∑ index, entry index index

def frozen (matrix : Square dim) : Pairing dim :=
  ∑ component : Fin dim, ∑ row : Fin dim, ∑ col : Fin dim,
    matrix row col • (entry component col).smulRight (entry component row)

def systemForm (base matrix : Square dim) : Pairing dim :=
  frozen base + ((contraction matrix - contraction base).smulRight (diagonal (dim := dim)))

theorem contraction_apply (matrix : Square dim) (tensor : Tensor dim) :
    contraction matrix tensor = ∑ row, ∑ col, matrix row col * entry row col tensor := by
  simp only [contraction, sum_apply, smul_apply, smul_eq_mul]

theorem diagonal_apply (tensor : Tensor dim) : diagonal tensor = ∑ index, entry index index tensor := by
  simp only [diagonal, sum_apply]

theorem frozen_apply (matrix : Square dim) (left right : Tensor dim) :
    frozen matrix left right = ∑ component, ∑ row, ∑ col,
      matrix row col * (entry component col left * entry component row right) := by
  simp only [frozen, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem systemForm_apply (base matrix : Square dim) (left right : Tensor dim) :
    systemForm base matrix left right = frozen base left right +
      (contraction matrix left - contraction base left) * diagonal right := by
  simp only [systemForm, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

theorem frozen_positive {matrix : Square dim} (positive : matrix.PosDef) {tensor : Tensor dim}
    (nonzero : tensor ≠ 0) : 0 < frozen matrix tensor tensor := by
  classical
  let rowVec (component : Fin dim) := fun index => entry component index tensor
  have rowForm (component : Fin dim) : (∑ row, ∑ col, matrix row col *
      (entry component col tensor * entry component row tensor)) =
      star (rowVec component) ⬝ᵥ (matrix *ᵥ rowVec component) := by
    simp only [rowVec, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have existsRow : ∃ component, rowVec component ≠ 0 := by
    by_contra! allZero
    apply nonzero
    apply ContinuousLinearMap.ext
    intro vector
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vector]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, zero_apply]
    apply Finset.sum_eq_zero
    intro index _
    have zero : tensor (EuclideanSpace.single index 1) = 0 := by
      ext component
      exact congrFun (allZero component) index
    rw [zero, smul_zero]
  obtain ⟨component, nontrivial⟩ := existsRow
  rw [frozen_apply]
  simp_rw [rowForm]
  exact Finset.sum_pos' (fun index _ => positive.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨component, Finset.mem_univ _, Matrix.posDef_iff_dotProduct_mulVec.mp positive |>.2 nontrivial⟩

theorem coercive_near {Base : Type*} [TopologicalSpace Base] {point : Base}
    {matrix : Base → Square dim} (regular : ∀ row col, ContinuousAt (fun loc => matrix loc row col) point)
    (positive : (matrix point).PosDef) : ∃ lower : ℝ, 0 < lower ∧ ∀ᶠ loc in 𝓝 point,
      ∀ tensor, lower * ‖tensor‖ ^ 2 ≤ systemForm (matrix point) (matrix loc) tensor tensor := by
  let original := frozen (matrix point)
  have cont : Continuous (fun tensor : Tensor dim => original tensor tensor) :=
    original.continuous.clm_apply continuous_id
  obtain ⟨bound, boundPos, onSphere⟩ := (isCompact_sphere (0 : Tensor dim) 1).exists_forall_le'
    cont.continuousOn (fun tensor member => frozen_positive positive (ne_zero_of_mem_unit_sphere ⟨_, member⟩))
  have boundAll (tensor : Tensor dim) : bound * ‖tensor‖ ^ 2 ≤ original tensor tensor := by
    by_cases zero : tensor = 0
    · simp [zero]
    let unit := ‖tensor‖⁻¹ • tensor
    have normUnit : ‖unit‖ = 1 := by simp [unit, norm_smul, zero]
    have estimate := onSphere unit (by simpa [mem_sphere_zero_iff_norm] using normUnit)
    have recover : ‖tensor‖ • unit = tensor := by simp [unit, smul_smul, zero]
    calc
      _ ≤ original unit unit * ‖tensor‖ ^ 2 := mul_le_mul_of_nonneg_right estimate (sq_nonneg _)
      _ = original (‖tensor‖ • unit) (‖tensor‖ • unit) := by simp [smul_apply]; ring
      _ = _ := by rw [recover]
  let remainder := fun loc => contraction (matrix loc) - contraction (matrix point)
  have contracted : ContinuousAt (fun loc => contraction (matrix loc)) point := by
    exact tendsto_finsetSum _ fun row _ => tendsto_finsetSum _ fun col _ =>
      (regular row col).tendsto.smul tendsto_const_nhds
  have small : ∀ᶠ loc in 𝓝 point, ‖remainder loc‖ * ‖diagonal (dim := dim)‖ < bound / 2 := by
    have reg : ContinuousAt remainder point := contracted.sub continuousAt_const
    have normReg : ContinuousAt (fun loc => ‖remainder loc‖) point :=
      (continuous_norm (E := Tensor dim →L[ℝ] ℝ)).continuousAt.comp reg
    apply (normReg.mul (continuousAt_const (y := ‖diagonal (dim := dim)‖))).eventually_lt continuousAt_const
    change ‖remainder point‖ * _ < bound / 2
    have vanishes : ‖remainder point‖ = 0 := by
      apply le_antisymm _ (ContinuousLinearMap.opNorm_nonneg (remainder point))
      apply ContinuousLinearMap.opNorm_le_bound (remainder point) (le_refl 0)
      intro tensor
      simp [remainder]
    rw [vanishes, zero_mul]; exact half_pos boundPos
  refine ⟨bound / 2, half_pos boundPos, ?_⟩
  filter_upwards [small] with loc locSmall tensor
  have estimate := mul_le_mul ((remainder loc).le_opNorm tensor) (diagonal.le_opNorm tensor)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have negBound := neg_le_abs (remainder loc tensor * diagonal tensor)
  rw [abs_mul] at negBound
  simp only [Real.norm_eq_abs] at estimate
  change bound / 2 * ‖tensor‖ ^ 2 ≤ original tensor tensor + remainder loc tensor * diagonal tensor
  have := mul_le_mul_of_nonneg_right locSmall.le (sq_nonneg ‖tensor‖)
  nlinarith only [estimate, negBound, this, boundAll tensor]

end Cartan.HessianGradientForms
