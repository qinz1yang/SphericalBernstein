import Cartan.Lib.AngularCylinderContactHessian
import Cartan.Lib.UnitCylinderChartCometric

noncomputable section

open Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CylinderCoordinateGramJets

open AngularCylinder

abbrev axis (index : Fin 6) : Coords 6 := Pi.single index 1

def column {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (chart : Coords 6 → Target) (coord : Coords 6) (index : Fin 6) := fderiv ℝ chart coord (axis index)

def acceleration (chart : Coords 6 → Point 6) (coord : Coords 6) (first second : Fin 6) :=
  column (fun pos => column chart pos second) coord first

def gramField (chart : Coords 6 → Point 6) (pos : Coords 6) : SqMat 6 :=
  Matrix.of fun row col => pairing (column chart pos row) (column chart pos col)

theorem coordinate_eq_column {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Coords 6 → Target} {pos : Coords 6} (diff : DifferentiableAt ℝ field pos) (index : Fin 6) :
    coordinateDeriv field pos index = column field pos index :=
  (diff.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update pos index (pos index))
    (Function.update_eq_self ..).symm).deriv

theorem column_diff {chart : Coords 6 → Point 6} {pos : Coords 6} (smooth : ContDiffAt ℝ 3 chart pos)
    (index : Fin 6) : DifferentiableAt ℝ (fun coord => column chart coord index) pos :=
  (((smooth.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := axis index))).differentiableAt (by norm_num))

theorem acceleration_symm {chart : Coords 6 → Point 6} {pos : Coords 6}
    (smooth : ContDiffAt ℝ 3 chart pos) (first second : Fin 6) :
    acceleration chart pos first second = acceleration chart pos second first := by
  have diff := (smooth.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  simp [acceleration, column, Contact.eval_deriv diff (differentiableAt_const _),
    smooth.isSymmSndFDerivAt (by norm_num) (axis first) (axis second)]

theorem tangent_column {chart : Coords 6 → Point 6} {pos : Coords 6} (diff : DifferentiableAt ℝ chart pos)
    (sphere : ∀ᶠ coord in 𝓝 pos, ‖(chart coord).2‖ = 1) (index : Fin 6) :
    IsCylTangent (chart pos) (column chart pos index) := by
  have sndRate := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp pos diff.hasFDerivAt
  have flat : (fun coord => ‖(chart coord).2‖ ^ 2) =ᶠ[𝓝 pos] fun _ => (1 : ℝ) := by
    filter_upwards [sphere] with coord h using by simp [h]
  have value := DFunLike.congr_fun ((sndRate.norm_sq).unique
    ((hasFDerivAt_const (1 : ℝ) pos).congr_of_eventuallyEq flat)) (axis index)
  have twice : inner ℝ (chart pos).2 (column chart pos index).2 + inner ℝ (chart pos).2 (column chart pos index).2 = 0 := by
    simpa [two_smul, column] using value
  unfold IsCylTangent; linarith only [twice]

theorem matrix_diff {field : Coords 6 → SqMat 6} {pos : Coords 6}
    (entries : ∀ row col, DifferentiableAt ℝ (fun coord => field coord row col) pos) :
    DifferentiableAt ℝ field pos := by
  let pack : (Fin 6 → Fin 6 → ℝ) →L[ℝ] SqMat 6 := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact pack.differentiableAt.comp pos (differentiableAt_pi.mpr fun row => differentiableAt_pi.mpr (entries row))

theorem matrix_entry {field : Coords 6 → SqMat 6} {pos : Coords 6}
    (diff : DifferentiableAt ℝ field pos) (index row col : Fin 6) :
    coordinateDeriv field pos index row col = column (fun coord => field coord row col) pos index := by
  let entry := (Matrix.entryLinearMap ℝ ℝ row col).toContinuousLinearMap
  rw [coordinate_eq_column diff]
  exact (DFunLike.congr_fun (entry.hasFDerivAt.comp pos diff.hasFDerivAt).fderiv (axis index)).symm

theorem pair_diff {left right : Coords 6 → Point 6} {pos : Coords 6}
    (leftDiff : DifferentiableAt ℝ left pos) (rightDiff : DifferentiableAt ℝ right pos) :
    DifferentiableAt ℝ (fun coord => pairing (left coord) (right coord)) pos :=
  ((Contact.cylPairMap.differentiableAt.comp pos leftDiff).clm_apply rightDiff)

theorem pair_column {left right : Coords 6 → Point 6} {pos : Coords 6}
    (leftDiff : DifferentiableAt ℝ left pos) (rightDiff : DifferentiableAt ℝ right pos) (index : Fin 6) :
    column (fun coord => pairing (left coord) (right coord)) pos index =
      pairing (left pos) (column right pos index) + pairing (column left pos index) (right pos) := by
  change fderiv ℝ (fun coord => Contact.cylPairMap (left coord) (right coord)) pos (axis index) = _
  have formDiff : DifferentiableAt ℝ (fun coord => Contact.cylPairMap (left coord)) pos :=
    Contact.cylPairMap.differentiableAt.comp pos leftDiff
  rw [Contact.eval_deriv formDiff rightDiff]
  have chain := DFunLike.congr_fun (Contact.cylPairMap.hasFDerivAt.comp pos leftDiff.hasFDerivAt).fderiv (axis index)
  rw [show fderiv ℝ (fun coord => Contact.cylPairMap (left coord)) pos (axis index) = _ from chain]
  rfl

variable {chart : Coords 6 → Point 6} {pos : Coords 6} {metric : Coords 6 → SqMat 6}

theorem gram_diff (smooth : ContDiffAt ℝ 3 chart pos) : DifferentiableAt ℝ (gramField chart) pos :=
  matrix_diff (fun row col => pair_diff (column_diff smooth row) (column_diff smooth col))

theorem connection (smooth : ContDiffAt ℝ 3 chart pos) (agrees : metric =ᶠ[𝓝 pos] gramField chart)
    (row col : Fin 6) : (fun upper => christoffel metric pos upper row col) =
      (metric pos)⁻¹ *ᵥ fun lower => pairing (column chart pos lower) (acceleration chart pos row col) := by
  have diff := (gram_diff smooth).congr_of_eventuallyEq agrees
  have entry (index left right : Fin 6) : coordinateDeriv metric pos index left right =
      pairing (column chart pos left) (acceleration chart pos index right) +
      pairing (acceleration chart pos index left) (column chart pos right) := by
    rw [matrix_entry diff]
    have eqv : (fun coord => metric coord left right) =ᶠ[𝓝 pos]
        fun coord => pairing (column chart coord left) (column chart coord right) :=
      agrees.mono fun coord h => congrFun (congrFun h left) right
    change fderiv ℝ (fun coord => metric coord left right) pos (axis index) = _
    rw [eqv.fderiv_eq]
    exact pair_column (column_diff smooth left) (column_diff smooth right) index
  have koszul (lower : Fin 6) : coordinateDeriv metric pos row lower col + coordinateDeriv metric pos col lower row -
      coordinateDeriv metric pos lower row col = 2 * pairing (column chart pos lower) (acceleration chart pos row col) := by
    rw [entry, entry, entry, acceleration_symm smooth col row, acceleration_symm smooth lower col,
      acceleration_symm smooth lower row, dot_comm (acceleration chart pos col lower) (column chart pos row)]
    ring
  ext upper
  simp only [christoffel, Matrix.mulVec, dotProduct, koszul,
    show ∀ left right : ℝ, left * (2 * right) = 2 * (left * right) by intros; ring, ← Finset.mul_sum]
  ring

end Cartan.CylinderCoordinateGramJets
