import Cartan.Lib.PhysicalOffsetMeridianFrame

noncomputable section

open Set Matrix
open scoped InnerProductSpace ContDiff

namespace Cartan.PhysicalOffsetMeridianOperator

open PhysicalOffsetSectionPotential PhysicalOffsetMeridianFrame PhysicalChamberJets PhysicalChamberForms
  PhysicalTubeTransfer

def combine (cols : Fin 2 → Vec 4) (coeff : Coords 2) : Vec 4 := ∑ index, coeff index • cols index

theorem combine_inner (cols : Fin 2 → Vec 4) (left right : Coords 2) :
    inner ℝ (combine cols left) (combine cols right) = left ⬝ᵥ ((gram ℝ cols) *ᵥ right) := by
  simp [combine, dotProduct, mulVec, gram, Fin.sum_univ_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem norm_combine_shape (cols : Fin 2 → Vec 4) (shape : SqMat 2)
    (symmetric : (gram ℝ cols * shape).IsSymm) (coeff : Coords 2) :
    ‖combine cols (shape *ᵥ coeff)‖ ^ 2 ≤ (shape * shape).trace * ‖combine cols coeff‖ ^ 2 := by
  let metric := gram ℝ cols
  let adj := shape.trace • (1 : SqMat 2) - shape
  have symAdj : (metric * adj).IsSymm := by
    rw [show metric * adj = shape.trace • metric - metric * shape by simp [adj, mul_sub]]
    exact (((isHermitian_gram ℝ cols).isSymm).smul _).sub symmetric
  have contract (op : SqMat 2) (sym : (metric * op).IsSymm) :
      ‖combine cols (op *ᵥ coeff)‖ ^ 2 = coeff ⬝ᵥ (metric *ᵥ ((op * op) *ᵥ coeff)) := by
    rw [← real_inner_self_eq_norm_sq, combine_inner]
    change (op *ᵥ coeff) ⬝ᵥ (metric *ᵥ (op *ᵥ coeff)) = _
    rw [mulVec_mulVec, sym.dotProduct_mulVec_comm, ← mulVec_mulVec, ← mulVec_mulVec coeff op op]
  have identity : shape * shape + adj * adj = (shape * shape).trace • (1 : SqMat 2) := by
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [adj, trace, mul_apply, Fin.sum_univ_two, one_apply] <;> ring
  have total := congrArg (fun mat : SqMat 2 => coeff ⬝ᵥ (metric *ᵥ (mat *ᵥ coeff))) identity
  simp only [add_mulVec, mulVec_add, dotProduct_add, smul_mulVec, one_mulVec, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at total
  rw [← contract shape symmetric, ← contract adj symAdj] at total
  rw [← real_inner_self_eq_norm_sq (combine cols coeff), combine_inner]
  linarith only [total, sq_nonneg ‖combine cols (adj *ᵥ coeff)‖]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {parametrize : Parametrization dim}
  {normal : AmbientField dim} {site : ℝ × ℝ}

theorem normal_column (frame : CenterFrame dim center parametrize normal) (member : site ∈ chamber)
    (index : Fin 2) : let points := physicalPoint center
    let cols := fun axis => derivAxis axis points site.1 site.2
    let shape := sectionShape (geometry dim center site.1 site.2)
    fderiv ℝ (Function.uncurry (compactNormal points)) site (axis index) =
      -combine cols (fun row => shape row index) := by
  let points := physicalPoint center
  let nor := Function.uncurry (compactNormal points)
  let pos := Function.uncurry points
  let cols := fun axis => derivAxis axis points site.1 site.2
  let geom := geometry dim center site.1 site.2
  let shape := sectionShape geom
  have unit := (sample_units frame member).2
  have det := (metric_posDef unit dim).det_pos.ne'
  have matrixEq : geom.metric * shape = geom.secondForm :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr det)
  let basis := basisOfLinearIndependentOfCardEqFinrank (independent_frame unit) (by simp)
  apply InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) basis
  intro row
  rw [show (basis : Fin 4 → Vec 4) = fullFrame points site from coe_basisOfLinearIndependentOfCardEqFinrank ..]
  obtain ⟨radial, orth, tangential⟩ := compactNormal_derivative_pairings frame member index
  have orthCols (idx : Fin 2) : inner ℝ (nor site) (cols idx) = 0 := by
    rw [real_inner_comm]
    fin_cases idx
    · exact column_perpendicular points site 1
    · exact column_perpendicular points site 2
  have radialCols (idx : Fin 2) : inner ℝ (pos site) (cols idx) = 0 := by
    have diff := (section_jet_regularity frame member).1.differentiableAt (by norm_num)
    have eq := inner_jet_rule (left := pos) (right := pos) diff diff (constant := 1) (vel := axis idx) (by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
      rw [real_inner_self_eq_norm_sq, show ‖pos arg‖ = 1 from (sample_units frame harg).1, one_pow])
    change inner ℝ (pos site) (derivAxis idx points site.1 site.2) = 0
    rw [axis_eq_fderiv diff]
    change inner ℝ (pos site) (fderiv ℝ pos site (axis idx)) = 0
    linarith only [eq, real_inner_comm (pos site) (fderiv ℝ pos site (axis idx))]
  have tang (idx : Fin 2) : inner ℝ (cols idx) (fderiv ℝ nor site (axis index)) =
      inner ℝ (cols idx) (-combine cols fun row => shape row index) := by
    rw [tangential idx, inner_neg_right, combine, inner_sum]
    simp only [real_inner_smul_right]
    apply congrArg Neg.neg
    change geom.secondForm idx index = _
    rw [← matrixEq]
    change (∑ col, inner ℝ (cols idx) (cols col) * shape col index) = _
    exact Finset.sum_congr rfl (fun col _ => mul_comm (inner ℝ (cols idx) (cols col)) (shape col index))
  fin_cases row
  · change inner ℝ (nor site) _ = inner ℝ (nor site) (-combine cols _)
    rw [orth, inner_neg_right, combine, inner_sum]; simp [real_inner_smul_right, orthCols]
  · change inner ℝ (pos site) _ = inner ℝ (pos site) (-combine cols _)
    rw [radial, inner_neg_right, combine, inner_sum]; simp [real_inner_smul_right, radialCols]
  · exact tang 0
  · exact tang 1

theorem meridian_derivative_bound (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) (member : site ∈ chamber)
    (vel : ℝ × ℝ) : ‖fderiv ℝ (Function.uncurry (compactNormal (physicalPoint center))) site vel‖ ≤
      133 / 2 * ‖fderiv ℝ (Function.uncurry (physicalPoint center)) site vel‖ := by
  let points := physicalPoint center
  let cols := fun axis => derivAxis axis points site.1 site.2
  let geom := geometry dim center site.1 site.2
  let shape := sectionShape geom
  let coeff : Coords 2 := ![vel.1, vel.2]
  have smooth := (section_jet_regularity frame member).1
  have diff := smooth.differentiableAt (by norm_num)
  have posEq : fderiv ℝ (Function.uncurry points) site vel = combine cols coeff := by
    rw [coordinate_decomposition]; simp [combine, cols, coeff, Fin.sum_univ_two, axis_eq_fderiv diff, points]
  have norEq : fderiv ℝ (Function.uncurry (compactNormal points)) site vel = -combine cols (shape *ᵥ coeff) := by
    rw [coordinate_decomposition, normal_column frame member 0, normal_column frame member 1]
    change vel.1 • (-combine cols _) + vel.2 • (-combine cols _) = _
    simp [combine, mulVec, dotProduct, coeff, Fin.sum_univ_two, smul_add, add_smul, smul_smul]
    all_goals module
  have unit := (sample_units frame member).2
  have matrixEq : gram ℝ cols * shape = geom.secondForm :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (metric_posDef unit dim).det_pos.ne')
  have sym : (gram ℝ cols * shape).IsSymm := by
    rw [matrixEq]
    ext first second
    change inner ℝ (derivAxis second (derivAxis first points) site.1 site.2) _ =
      inner ℝ (derivAxis first (derivAxis second points) site.1 site.2) _
    rw [second_axis_eq smooth, second_axis_eq smooth, (smooth.isSymmSndFDerivAt (by norm_num)).eq]
  have bound := norm_combine_shape cols shape sym coeff
  have upper : (shape * shape).trace ≤ (133 / 2 : ℝ) ^ 2 :=
    ((potential_components frame dimension bounds member).1.le).trans (by norm_num)
  rw [norEq, posEq, norm_neg]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact bound.trans (mul_le_mul_of_nonneg_right upper (sq_nonneg _))

end Cartan.PhysicalOffsetMeridianOperator
