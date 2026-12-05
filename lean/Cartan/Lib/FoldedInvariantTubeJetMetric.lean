import Cartan.Lib.BindingMeridianBlockAlgebra
import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedTubeHeightPairing
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Set hiding center
open Function hiding extend
open Filter Matrix Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedInvariantTubeJetMetric

open BindingCayleyColumns BindingMeridianBlockAlgebra

abbrev Triple := Coords 3
def full (pos : Triple) := center (pos 0) (pos 1) (pos 2)
def read (coord : Coords 6) : Triple := fun index => coord (index.castAdd 3)

theorem read_full (pos : Triple) : read (full pos) = pos := by funext index; fin_cases index <;> rfl

theorem full_update (pos : Triple) (index : Fin 3) (value : ℝ) :
    update (full pos) (index.castAdd 3) value = full (update pos index value) := by
  funext slot; fin_cases index <;> fin_cases slot <;> simp [full,center,update,Fin.castAdd]

variable {Base Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Value] [NormedSpace ℝ Value]

def velocity (field : Base × Triple → Value) (arg : Base × Triple) (index : Fin 3) :=
  fderiv ℝ field arg (0,Pi.single index 1)

theorem velocity_cont {field : Base × Triple → Value} {arg : Base × Triple} (regular : ContDiffAt ℝ 1 field arg)
    (index : Fin 3) : ContinuousAt (fun pos => velocity field pos index) arg :=
  ((regular.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt

theorem velocity_deriv {field : Base × Triple → Value} {arg : Base × Triple} (regular : DifferentiableAt ℝ field arg)
    {actual : Triple → Value} (agree : (fun pos => field (arg.1,pos)) =ᶠ[𝓝 arg.2] actual) (index : Fin 3) :
    HasDerivAt (fun value => actual (update arg.2 index value)) (velocity field arg index) (arg.2 index) := by
  have path := hasDerivAt_update arg.2 index (arg.2 index)
  have atPos : update arg.2 index (arg.2 index) = arg.2 := update_eq_self ..
  have chain := regular.hasFDerivAt.comp_hasDerivAt_of_eq (arg.2 index)
    ((hasDerivAt_const (arg.2 index) arg.1).prodMk path) (by simp only [atPos,Prod.mk.eta])
  apply chain.congr_of_eventuallyEq
  have tends : Tendsto (update arg.2 index) (𝓝 (arg.2 index)) (𝓝 arg.2) := by simpa only [atPos] using path.continuousAt.tendsto
  filter_upwards [tends agree] with value eqn using eqn.symm

theorem active_column {ray : Base × Triple → Vec 3} {arg : Base × Triple} {points : Field (Vec 3)}
    (regular : DifferentiableAt ℝ ray arg)
    (agree : (fun pos => ray (arg.1,pos)) =ᶠ[𝓝 arg.2] fun pos => parallelSlice points (pos 0) (pos 1) (pos 2))
    (index : Fin 3) : coordinateDeriv (tubeChart points) (full arg.2) (index.castAdd 3) = insertMeridian (velocity ray arg index) := by
  have hd := insertMeridian.hasFDerivAt.comp_hasDerivAt (arg.2 index) (velocity_deriv regular agree index)
  have base : full arg.2 (index.castAdd 3) = arg.2 index := congrFun (read_full _) index
  simp only [coordinateDeriv,full_update,base]
  simpa only [full,chart_center,Function.comp_def] using hd.deriv

theorem invariant_covector {field : Base × Triple → ℝ} {arg : Base × Triple} {actual : Triple → ℝ}
    (reg : DifferentiableAt ℝ field arg) (agree : (fun pos => field (arg.1,pos)) =ᶠ[𝓝 arg.2] actual) :
    coordinateDeriv (actual ∘ read) (full arg.2) = extend (velocity field arg) := by
  have active (idx : Fin 3) : coordinateDeriv (actual ∘ read) (full arg.2) (idx.castAdd 3) = velocity field arg idx := by
    have base : full arg.2 (idx.castAdd 3) = arg.2 idx := congrFun (read_full _) idx
    simpa only [coordinateDeriv,Function.comp_apply,full_update,read_full,base] using (velocity_deriv reg agree idx).deriv
  have passive (idx : Fin 3) : coordinateDeriv (actual ∘ read) (full arg.2) (idx.natAdd 3) = 0 := by
    have same (value : ℝ) : read (update (full arg.2) (idx.natAdd 3) value) = arg.2 := by
      funext slot; fin_cases idx <;> fin_cases slot <;> simp [read,full,center,update,Fin.natAdd,Fin.castAdd]
    simp only [coordinateDeriv,Function.comp_apply,same,deriv_const]
  funext idx
  fin_cases idx
  · exact active 0
  · exact active 1
  · exact active 2
  · exact passive 0
  · exact passive 1
  · exact passive 2

def gramBlock (rate : ℝ) (columns : Fin 3 → Vec 3) : SqMat 3 :=
  Matrix.of fun row col => ⟪columns row,columns col⟫_ℝ + if row = 0 ∧ col = 0 then rate⁻¹ ^ 2 else 0

theorem gram_positive {rate : ℝ} {columns : Fin 3 → Vec 3} (nonzero : rate ≠ 0)
    (independent : ∀ first second : ℝ, first • columns 1 + second • columns 2 = 0 → first = 0 ∧ second = 0) :
    (gramBlock rate columns).PosDef := by
  let clock : Coords 3 := fun idx => if idx = 0 then rate⁻¹ else 0
  have split : gramBlock rate columns = gram ℝ columns + gram ℝ clock := by
    ext row col
    simp only [gramBlock,Matrix.of_apply,Matrix.add_apply,gram_apply,clock,Real.inner_apply]
    by_cases first : row = 0 <;> by_cases second : col = 0 <;> simp [first,second,sq]
  rw [split]
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(isHermitian_gram ℝ columns).add (isHermitian_gram ℝ clock), ?_⟩
  intro weights nz
  rw [add_mulVec,dotProduct_add,star_dotProduct_gram_mulVec,star_dotProduct_gram_mulVec,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have clockSum : (∑ idx, weights idx • clock idx) = weights 0 * rate⁻¹ := by simp [clock,smul_eq_mul,mul_ite]
  rw [clockSum]
  by_cases ht : weights 0 = 0
  · have ns : ∑ index, weights index • columns index ≠ 0 := by
      intro vanishes
      rw [Fin.sum_univ_three,ht,zero_smul,zero_add] at vanishes
      obtain ⟨first,second⟩ := independent _ _ vanishes
      exact nz (funext (fun idx => by fin_cases idx <;> assumption))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ns)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero ht (inv_ne_zero nonzero))))

theorem block_action {points : Field (Vec 3)} {pos : Triple} {columns : Fin 3 → Vec 3} (param : ℝ)
    (active : ∀ idx : Fin 3, coordinateDeriv (tubeChart points) (full pos) (idx.castAdd 3) = insertMeridian (columns idx))
    (vec : Coords 3) : tubeMetric points param (full pos) *ᵥ extend vec =
      extend (gramBlock (timeRate param (pos 0)) columns *ᵥ vec) := by
  apply invariant_block
  · intro row col
    simp only [tubeMetric,of_apply,active,inner_insert,gramBlock]
    fin_cases row <;> fin_cases col <;> rfl
  · intro row col
    have perp := orbit_orthogonal points (pos 0) (pos 1) (pos 2) row (columns col)
    simp only [tubeMetric,of_apply,active]
    change ⟪_,_⟫_ℝ + _ = 0
    rw [full,perp]; fin_cases row <;> simp [Fin.natAdd]

theorem inverse_restrict {metric : SqMat 6} {block : SqMat 3}
    (action : ∀ vec, metric *ᵥ extend vec = extend (block *ᵥ vec)) (unitBlock : IsUnit block.det)
    (unitMetric : IsUnit metric.det) (vec : Coords 3) : quadratic metric⁻¹ (extend vec) = quadratic block⁻¹ vec := by
  have eqn := action (block⁻¹ *ᵥ vec)
  rw [mulVec_mulVec,block.mul_nonsing_inv unitBlock,one_mulVec] at eqn
  have lifted := congrArg (fun rhs => metric⁻¹ *ᵥ rhs) eqn
  simp only [mulVec_mulVec,metric.nonsing_inv_mul unitMetric,one_mulVec] at lifted
  simp only [quadratic,← lifted]
  simp [extend,dotProduct,Fin.sum_univ_succ]

theorem gradient_le {metric : SqMat 6} {block : SqMat 3}
    (action : ∀ vec, metric *ᵥ extend vec = extend (block *ᵥ vec)) (unitBlock : IsUnit block.det) (vec : Coords 3) :
    √(quadratic metric⁻¹ (extend vec)) ≤ √(quadratic block⁻¹ vec) := by
  by_cases unitMetric : IsUnit metric.det
  · exact (congrArg Real.sqrt (inverse_restrict action unitBlock unitMetric vec)).le
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ unitMetric]
    simp [quadratic]

end Cartan.FoldedInvariantTubeJetMetric
