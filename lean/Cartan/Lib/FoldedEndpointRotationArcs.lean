import Cartan.Lib.CartanOrbitSection
import Cartan.Lib.RoundCurveTwoJet

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace Cartan.FoldedEndpointRotationArcs

open Round

def plane (pole : Fin 3) (cosine sine : ℝ) : Mat :=
  ![!![cosine,-sine,0; sine,cosine,0; 0,0,1],
    !![cosine,0,-sine; 0,1,0; sine,0,cosine],
    !![1,0,0; 0,cosine,-sine; 0,sine,cosine]] pole

theorem plane_rotation (pole : Fin 3) {cosine sine : ℝ} (unit : cosine^2+sine^2=1) :
    plane pole cosine sine ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  apply mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (mem_orthogonalGroup_iff _ _).mpr
    ext row col
    fin_cases pole <;> fin_cases row <;> fin_cases col <;>
      norm_num [plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · fin_cases pole <;> norm_num [plane, Matrix.det_fin_three] <;> nlinarith

def rotation (pole : Fin 3) (step : ℝ) : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨plane pole (Real.cos step) (Real.sin step),plane_rotation pole (Real.cos_sq_add_sin_sq step)⟩

def difference (pole : Fin 3) (values : Fin 3 → ℝ) : ℝ :=
  ![values 0 - values 1,values 0 - values 2,values 1 - values 2] pole

def drift (pole : Fin 3) : Mat :=
  ![!![-1,0,0; 0,1,0; 0,0,0],!![-1,0,0; 0,0,0; 0,0,1],!![0,0,0; 0,-1,0; 0,0,1]] pole

def offAxis (pole : Fin 3) : Mat :=
  ![!![0,1,0; 1,0,0; 0,0,0],!![0,0,1; 0,0,0; 1,0,0],!![0,0,0; 0,0,1; 0,1,0]] pole

theorem turned_diagonal (pole : Fin 3) (values : Fin 3 → ℝ) {cosine sine : ℝ} (unit : cosine^2 + sine^2 = 1) :
    plane pole cosine sine * diagonal values * (plane pole cosine sine)ᵀ = diagonal values +
      sine^2 • (difference pole values • drift pole) + (sine * cosine) • (difference pole values • offAxis pole) := by
  ext row col
  fin_cases pole <;> fin_cases row <;> fin_cases col <;>
    norm_num [plane,drift,difference,offAxis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply]
  all_goals first | solve | ring | linear_combination values 0 * unit | linear_combination values 1 * unit | linear_combination values 2 * unit

theorem rotation_jet (pole : Fin 3) (values : Fin 3 → ℝ) :
    CurveJet (fun step => (rotation pole step).val * diagonal values * (rotation pole step).valᵀ)
      (diagonal values) (difference pole values • offAxis pole) ((2 : ℝ) • (difference pole values • drift pole)) := by
  have cosine : CurveJet Real.cos 1 0 (-1) := by
    refine ⟨Real.cos_zero,fun step => -Real.sin step,by simp,Eventually.of_forall Real.hasDerivAt_cos,?_⟩
    simpa [Pi.neg_def] using (Real.hasDerivAt_sin 0).neg
  have sine : CurveJet Real.sin 0 1 0 :=
    ⟨Real.sin_zero,Real.cos,Real.cos_zero,Eventually.of_forall Real.hasDerivAt_sin,by simpa using Real.hasDerivAt_cos 0⟩
  have square : CurveJet (fun step => Real.sin step ^ 2) 0 0 2 := by
    convert sine.smul sine using 1 <;> first | rfl | norm_num [Pi.smul_def',smul_eq_mul,pow_two,Pi.mul_def]
  have mixed : CurveJet (fun step => Real.sin step * Real.cos step) 0 1 0 := by
    convert sine.smul cosine using 1 <;> first | rfl | norm_num [Pi.smul_def',smul_eq_mul,Pi.mul_def]
  have jet := ((CurveJet.const (diagonal values)).add (square.smul (CurveJet.const (difference pole values • drift pole)))).add
    (mixed.smul (CurveJet.const (difference pole values • offAxis pole)))
  simp only [Pi.smul_def',Pi.add_def,zero_smul,one_smul,smul_zero,zero_add,add_zero] at jet
  apply jet.congr
  exact Eventually.of_forall fun step => turned_diagonal pole values (Real.cos_sq_add_sin_sq step)

def pairing (left right : Mat) := ∑ row, ∑ col, left row col * right row col

theorem drift_pair (pole : Fin 3) (normal : Fin 3 → ℝ) : pairing (drift pole) (diagonal normal) = -difference pole normal := by
  fin_cases pole <;> simp [pairing,drift,difference,Fin.sum_univ_three] <;> ring

theorem normalized_pairing (pole : Fin 3) (values normal : Fin 3 → ℝ) (distinct : difference pole values ≠ 0) :
    let speed := difference pole values • offAxis pole
    let acceleration := (2 : ℝ) • (difference pole values • drift pole)
    pairing acceleration (diagonal normal) / pairing speed speed = -(difference pole normal / difference pole values) := by
  dsimp only
  have mul_left (scale : ℝ) (left right : Mat) : pairing (scale • left) right = scale * pairing left right := by
    simp [pairing,Finset.mul_sum, mul_assoc]
  have mul_right (scale : ℝ) (left right : Mat) : pairing left (scale • right) = scale * pairing left right := by
    simp [pairing,Finset.mul_sum,mul_left_comm]
  have normSq : pairing (offAxis pole) (offAxis pole) = 2 := by fin_cases pole <;> norm_num [pairing,offAxis,Fin.sum_univ_three]
  rw [mul_left,mul_left,mul_left,mul_right,normSq,drift_pair]
  field_simp

theorem gap_ratio (pole : Fin 3) (normal point : Vec 4) :
    difference pole (Polar.eigenvalues normal) / difference pole (Polar.eigenvalues point) =
      gap normal.ofLp pole / gap point.ofLp pole := by
  have root : √(6:ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have value (coord : Vec 4) : difference pole (Polar.eigenvalues coord) =
      (![2,1,-1] pole : ℝ) / √2 * gap coord.ofLp pole := by
    have two := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have three := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    fin_cases pole <;> simp [difference,Polar.eigenvalues,gap,root] <;>
      field_simp <;> ring_nf <;> simp only [two,three]
  rw [value,value,mul_div_mul_left]
  fin_cases pole <;> norm_num

end Cartan.FoldedEndpointRotationArcs
