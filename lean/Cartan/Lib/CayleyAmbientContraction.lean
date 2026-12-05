import Cartan.Lib.CayleyFiniteCylinderJets
import Cartan.Lib.UnitCylinderTangentFrameBounds
import Cartan.Lib.ThirdCovectorContraction

noncomputable section

open Set Function Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius Kronecker ContDiff

namespace Cartan.CayleyAmbientContraction

open AngularCylinder CylinderCoordinateGramJets CylinderTangentGramExpansion FoldedSharpDistanceCharts CayleyFiniteCylinderJets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def axes : Fin 7 → Point 6 := Fin.lastCases (1,0) (fun index => (0,EuclideanSpace.single index 1))

theorem axes_sum (left right : Point 6) : ∑ index, pairing left (axes index) * pairing right (axes index) = pairing left right := by
  rw [Fin.sum_univ_castSucc]
  have last : axes (Fin.last 6) = (1,0) := Fin.lastCases_last ..
  rw [last]
  simp [axes,pairing,PiLp.inner_apply,add_comm,mul_comm]

abbrev Tri (size : ℕ) := Fin size × Fin size × Fin size

def tensorCube {m n : ℕ} (matrix : Matrix (Fin m) (Fin n) ℝ) : Matrix (Tri m) (Tri n) ℝ := matrix ⊗ₖ (matrix ⊗ₖ matrix)

private theorem cube_mul {m n k : ℕ} (first : Matrix (Fin m) (Fin n) ℝ) (second : Matrix (Fin n) (Fin k) ℝ) :
    tensorCube (first * second) = tensorCube first * tensorCube second := by simp only [tensorCube,mul_kronecker_mul]

private theorem cube_transpose {m n : ℕ} (matrix : Matrix (Fin m) (Fin n) ℝ) :
    tensorCube matrixᵀ = (tensorCube matrix)ᵀ := rfl

private theorem dot_contraction (matrix : SqMat 6) (values : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    let raw := fun idx : Tri 6 => values idx.1 idx.2.1 idx.2.2
    raw ⬝ᵥ tensorCube matrix *ᵥ raw = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
      matrix a d * matrix b e * matrix c f * values a b c * values d e f := by
  dsimp only
  simp only [tensorCube,mulVec,dotProduct,Tri,Fintype.sum_prod_type,kroneckerMap_apply,Finset.mul_sum]
  iterate 6 (apply Finset.sum_congr rfl; intro _ _)
  ring

def ambientSquare (height : Point 6 → ℝ) (point : Point 6) : ℝ :=
  ∑ idx : Tri 7, (fderiv ℝ (Contact.hessianMap height) point
    (tangent point (axes idx.1)) (tangent point (axes idx.2.1)) (tangent point (axes idx.2.2))) ^ 2

variable {chart : Coords 6 → Point 6} {height : Point 6 → ℝ} {metric : Coords 6 → SqMat 6} {pos : Coords 6}

private theorem frame_square (form : Point 6 →L[ℝ] Point 6 →L[ℝ] Point 6 →L[ℝ] ℝ)
    (cols : Fin 6 → Point 6) (proj : Fin 7 → Point 6) (lift : Matrix (Fin 6) (Fin 7) ℝ) (mat : SqMat 6)
    (raw : Tri 6 → ℝ) (values : ∀ a b c, form (cols a) (cols b) (cols c) = raw (a,b,c))
    (expand : ∀ idx, proj idx = ∑ row, lift row idx • cols row) (invEq : lift * liftᵀ = mat) :
    ∑ idx : Tri 7, (form (proj idx.1) (proj idx.2.1) (proj idx.2.2))^2 = raw ⬝ᵥ tensorCube mat *ᵥ raw := by
  let transformed := (tensorCube lift)ᵀ *ᵥ raw
  have coord (idx : Tri 7) : form (proj idx.1) (proj idx.2.1) (proj idx.2.2) = transformed idx := by
    obtain ⟨first,second,last⟩ := idx
    let idx : Tri 7 := (first,second,last)
    have linFirst (left right : Point 6) : form (proj idx.1) left right = ∑ row, lift row idx.1 * form (cols row) left right := by
      rw [expand]; simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
    have linSecond (row : Fin 6) (right : Point 6) : form (cols row) (proj idx.2.1) right = ∑ col, lift col idx.2.1 * form (cols row) (cols col) right := by
      rw [expand]; simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
    have linLast (row col : Fin 6) : form (cols row) (cols col) (proj idx.2.2) = ∑ last, lift last idx.2.2 * raw (row,col,last) := by
      rw [expand]; simp only [map_sum,map_smul,smul_eq_mul,values]
    change form (proj idx.1) (proj idx.2.1) (proj idx.2.2) = transformed idx
    simp only [linFirst,linSecond,linLast,transformed,tensorCube,mulVec,dotProduct,Tri,Fintype.sum_prod_type,transpose_apply,kronecker_apply,kroneckerMap_apply,Finset.mul_sum,idx]
    iterate 3 (apply Finset.sum_congr rfl; intro _ _)
    ring
  have contract : transformed ⬝ᵥ transformed = raw ⬝ᵥ (tensorCube mat *ᵥ raw) := by
    have matrixEq : tensorCube mat = tensorCube lift * (tensorCube lift)ᵀ := by
      calc
        tensorCube mat = tensorCube (lift * liftᵀ) := congrArg tensorCube invEq.symm
        _ = _ := (cube_mul lift liftᵀ).trans (congrArg (tensorCube lift * ·) (cube_transpose lift))
    calc
      transformed ⬝ᵥ transformed = (raw ᵥ* tensorCube lift) ⬝ᵥ transformed := congrArg (· ⬝ᵥ transformed) (mulVec_transpose (tensorCube lift) raw)
      _ = raw ⬝ᵥ tensorCube lift *ᵥ transformed := (dotProduct_mulVec ..).symm
      _ = _ := by rw [matrixEq,← mulVec_mulVec]
  calc
    ∑ idx : Tri 7, (form (proj idx.1) (proj idx.2.1) (proj idx.2.2))^2 = transformed ⬝ᵥ transformed := by
      apply Finset.sum_congr rfl
      intro idx _
      exact (congrArg (· ^ 2) (coord idx)).trans (pow_two _)
    _ = raw ⬝ᵥ tensorCube mat *ᵥ raw := contract

attribute [local irreducible] heightThird heightHessian christoffel

theorem third_square (patch : Readout chart height metric pos) (positive : (metric pos).PosDef) :
    ambientSquare height (chart pos) = heightThirdSq metric pos := by
  let cols := column chart pos
  let coframe : Matrix (Fin 6) (Fin 7) ℝ := of fun row idx => pairing (cols row) (axes idx)
  let gram := metric pos
  let lift := gram⁻¹ * coframe
  have gramEq : coframe * coframeᵀ = gram := by ext row col; exact (axes_sum (cols row) (cols col)).trans (patch.entries row col).symm
  have symm : (gram⁻¹)ᵀ = gram⁻¹ := by simpa only [conjTranspose_eq_transpose_of_trivial] using positive.inv.isHermitian.eq
  have invEq : lift * liftᵀ = gram⁻¹ := by
    change (gram⁻¹ * coframe) * (gram⁻¹ * coframe)ᵀ = _
    rw [transpose_mul,symm,Matrix.mul_assoc,← Matrix.mul_assoc coframe,gramEq,mul_nonsing_inv _ patch.rank,mul_one]
  let raw := fun idx : Tri 6 => heightThird metric pos idx.1 idx.2.1 idx.2.2
  let form := fderiv ℝ (Contact.hessianMap height) (chart pos)
  let proj := fun idx => tangent (chart pos) (axes idx)
  have expand (idx : Fin 7) : proj idx = ∑ row, lift row idx • cols row :=
    projected_expansion patch.unit.self_of_nhds patch.columns_tangent patch.entries patch.rank (axes idx)
  exact (frame_square form cols proj lift gram⁻¹ raw (fun a b c => (patch.third_entry a b c).symm) expand invEq).trans
    (dot_contraction gram⁻¹ (heightThird metric pos))

theorem gradient_square (patch : Readout chart height metric pos) (positive : (metric pos).PosDef) :
    length (grad height (chart pos)) ^ 2 = (metric pos)⁻¹ 2 2 := by
  let weights : Coords 6 := Pi.single 2 1
  have eqn : coordinateDeriv (height ∘ chart) pos = weights := by
    funext idx
    have hd := ((patch.regular.differentiableAt (by decide)).comp pos (patch.smooth.differentiableAt (by decide)))
    rw [coordinate_eq_column hd]
    change fderiv ℝ (height ∘ chart) pos (axis idx) = _
    rw [patch.reads.fderiv_eq,(hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 6) pos).fderiv]
    simp [weights,axis,Pi.single_apply,eq_comm]
  rw [UnitCylinderChartCometric.squared_gradient (patch.smooth.differentiableAt (by decide)) patch.unit
    (patch.regular.differentiableAt (by decide)) (fun row col => by rw [coordinate_eq_column (patch.smooth.differentiableAt (by decide)),coordinate_eq_column (patch.smooth.differentiableAt (by decide))]; exact patch.entries row col) positive,eqn]
  simp [quadratic,weights,dotProduct,mulVec,Pi.single_apply]

def Bounds (height : Point 6 → ℝ) (point : Point 6) (speed curvature thirdSize : ℝ) : Prop :=
  length (grad height point)^2 ≤ speed^2 ∧ (∀ vec, |Contact.hessianMap height point vec vec| ≤ curvature * pairing vec vec) ∧
  ambientSquare height point ≤ thirdSize^2

theorem bounds_iff (patch : Readout chart height metric pos) (positive : (metric pos).PosDef) (speed curvature thirdSize : ℝ)
    (nonnegative : 0 ≤ curvature) : Bounds height (chart pos) speed curvature thirdSize ↔ BoundsAt metric pos speed curvature thirdSize := by
  let form := Contact.hessianMap height (chart pos)
  let cols := column chart pos
  have q (weights) : form (UnitCylinderTangentFrameBounds.combine cols weights) (UnitCylinderTangentFrameBounds.combine cols weights) = quadratic (heightHessian metric pos) weights :=
    UnitCylinderTangentFrameBounds.form_quadratic _ _ _ (fun row col => (patch.hessian_entry row col).symm) weights
  have energy (weights) : quadratic (metric pos) weights = pairing (UnitCylinderTangentFrameBounds.combine cols weights) (UnitCylinderTangentFrameBounds.combine cols weights) :=
    (length_expansion patch.entries weights).trans (length_sq _)
  unfold Bounds
  rw [gradient_square patch positive,third_square patch positive]
  constructor
  · rintro ⟨speedSq,hess,thirdSq⟩
    exact ⟨speedSq,fun weights => by rw [← q,energy]; exact hess _,thirdSq⟩
  · intro bound
    refine ⟨bound.speed_sq,?_,bound.third_sq⟩
    intro vec
    let weights := (metric pos)⁻¹ *ᵥ (fun row => pairing (cols row) vec)
    have expand : tangent (chart pos) vec = UnitCylinderTangentFrameBounds.combine cols weights :=
      projected_expansion patch.unit.self_of_nhds patch.columns_tangent patch.entries patch.rank vec
    have val : Contact.hessianMap height (chart pos) vec vec = form (tangent (chart pos) vec) (tangent (chart pos) vec) := by
      simp only [form,Contact.hessianMap_apply,hessian,tangent_fixed (tangent_mem patch.unit.self_of_nhds _)]
    have estimate := bound.hessian weights
    rw [← q,energy,← expand] at estimate
    rw [val]
    exact estimate.trans (mul_le_mul_of_nonneg_left (UnitCylinderTangentFrameBounds.projected_square patch.unit.self_of_nhds vec) nonnegative)

end Cartan.CayleyAmbientContraction
