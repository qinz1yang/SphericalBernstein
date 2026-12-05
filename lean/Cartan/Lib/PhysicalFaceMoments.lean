import Cartan.Lib.PhysicalSharedFaceMeans

noncomputable section

open Set
open scoped ContDiff Matrix

namespace Cartan.PhysicalFaceMoments

open PhysicalChamberForms PhysicalFaceCoordinates PhysicalSharedFaceMeans FaceProductMeans FacePowerMeans

attribute [local fun_prop] Real.contDiff_arctan

theorem pull_smooth {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) :
    ContDiff ℝ 1 (pull cell test).uncurry := by
  change ContDiff ℝ 1 (test.val ∘ fun pair : ℝ × ℝ => point cell pair.1 pair.2)
  apply ((test_regular test).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
  unfold point coord
  fun_prop

theorem partial_continuous {field : Field ℝ} (smooth : ContDiff ℝ 1 field.uncurry) (axis : Fin 2) :
    Continuous (derivAxis axis field).uncurry := by
  have formula (pair : ℝ × ℝ) : derivAxis axis field pair.1 pair.2 =
      fderiv ℝ field.uncurry pair (if axis = 0 then (1, 0) else (0, 1)) := by
    obtain ⟨time, angle⟩ := pair
    have diff := smooth.differentiable (by decide)
    fin_cases axis
    · exact ((diff (time, angle)).hasFDerivAt.comp_hasDerivAt time
        ((hasDerivAt_id time).prodMk (hasDerivAt_const time angle))).deriv
    · exact ((diff (time, angle)).hasFDerivAt.comp_hasDerivAt angle
        ((hasDerivAt_const angle time).prodMk (hasDerivAt_id angle))).deriv
  change Continuous (fun pair : ℝ × ℝ => derivAxis axis field pair.1 pair.2)
  simp_rw [formula]
  exact (smooth.continuous_fderiv (by decide)).clm_apply continuous_const

theorem pull_variance {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) :
    let field := pull cell test
    cell.average (fun time angle => (field time angle - cell.average field)^2) ≤
      (cell.average (fun time angle => (derivAxis 0 field time angle)^2) +
       cell.average (fun time angle => (derivAxis 1 field time angle)^2)) / 2 := by
  dsimp only
  simp_rw [cell_average_eq]
  have smooth := pull_smooth cell test
  exact variance_bound _ _ _ _ _ smooth.continuous (partial_continuous smooth 0)
    (partial_continuous smooth 1) (fun angle => smooth.comp (contDiff_id.prodMk contDiff_const))
    (fun time => smooth.comp (contDiff_const.prodMk contDiff_id)) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem angular_moment (radial angular : Axis) (field diff : ℝ × ℝ → ℝ) (kernel : ℝ → ℝ)
    (endpoint : ℝ) (hf : Continuous field)
    (moment : ∀ time, angular.avg (fun angle => kernel angle * diff (time, angle)) =
      field (time, endpoint) - angular.avg (fun angle => field (time, angle))) :
    mean radial angular (fun pair => kernel pair.2 * diff pair) =
      radial.avg (fun time => field (time, endpoint)) - mean radial angular field := by
  unfold mean
  simp_rw [moment]
  apply radial.avg_sub
  · exact hf.comp (continuous_id.prodMk continuous_const)
  · exact angular.average_param (field := fun time angle => field (time, angle)) hf

private theorem radial_moment (radial angular : Axis) (field diff : ℝ × ℝ → ℝ) (kernel : ℝ → ℝ)
    (endpoint : ℝ) (hf : Continuous field) (hd : Continuous diff) (hk : Continuous kernel)
    (moment : ∀ angle, radial.avg (fun time => kernel time * diff (time, angle)) =
      field (endpoint, angle) - radial.avg (fun time => field (time, angle))) :
    mean radial angular (fun pair => kernel pair.1 * diff pair) =
      angular.avg (fun angle => field (endpoint, angle)) - mean radial angular field := by
  rw [mean_swap radial angular (field := fun pair => kernel pair.1 * diff pair)
    ((hk.comp continuous_fst).mul hd), mean_swap radial angular hf]
  exact angular_moment angular radial (fun pair => field pair.swap) (fun pair => diff pair.swap)
    kernel endpoint (hf.comp continuous_swap) moment

theorem shape_eq {dim : ℕ} (dim_pos : 0 < dim) (cell : Cell (.physical dim)) (face : Fin 4) (time angle : ℝ) :
    cell.shape face time angle = if !cell.present face then 0 else
      match face.val with
      | 0 => (time - 1) / (radial dim cell.row).factor
      | 1 => time / (radial dim cell.row).factor
      | 2 => (angle - 1) / (angular cell.col).factor
      | _ => angle / (angular cell.col).factor := by
  have dim_eq : ((dim - 1 : ℕ) : ℝ) + 1 = dim := by exact_mod_cast (Nat.sub_add_cancel dim_pos)
  have hr : cell.row.val < 512 := cell.row.isLt
  have hc : cell.col.val < 128 := cell.col.isLt
  have cases' : face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 := by fin_cases face <;> decide
  rcases cases' with rfl | rfl | rfl | rfl <;>
    by_cases first : cell.row.val = 0 <;> by_cases last : cell.row.val + 1 = 512 <;>
    by_cases endCol : cell.col.val + 1 = 128 <;>
    simp [Cell.shape, Cell.present, Mesh.rows, Mesh.cols, radial, angular, Axis.factor, dim_eq,
      first, last, endCol] at * <;> first | rfl | omega | norm_num

set_option maxHeartbeats 1600000 in
theorem moment {dim : ℕ} (dim_pos : 0 < dim) (cell : Cell (.physical dim)) (test : tests) (face : Fin 4) :
    cell.average (fun time angle => cell.shape face time angle * derivAxis (faceAxis face) (pull cell test) time angle) =
      localFace cell test face - (if cell.present face then cell.average (pull cell test) else 0) := by
  let field := pull cell test
  let raxis := radial dim cell.row
  let aaxis := angular cell.col
  have smooth := pull_smooth cell test
  have rsmooth (angle : ℝ) : ContDiff ℝ 1 (fun time => field time angle) := smooth.comp (contDiff_id.prodMk contDiff_const)
  have asmooth (time : ℝ) : ContDiff ℝ 1 (field time) := smooth.comp (contDiff_const.prodMk contDiff_id)
  have step (scale : ℝ) (parts row : ℕ) : coord scale parts (row+1) 0 = coord scale parts row 1 := by simp [coord]
  by_cases present : cell.present face = true
  · simp only [present, ↓reduceIte, cell_average_eq, shape_eq dim_pos, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have cases' : face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 := by fin_cases face <;> decide
    rcases cases' with rfl | rfl | rfl | rfl
    · have pos : 0 < cell.row.val := by simpa [Cell.present] using present
      have eligible : raxis.reverse = true ∨ raxis.power = 0 := by
        unfold raxis radial; rw [if_neg pos.ne']; split <;> simp
      refine (radial_moment raxis aaxis field.uncurry (derivAxis 0 field).uncurry
        (fun time => (time - 1) / raxis.factor) 0 smooth.continuous (partial_continuous smooth 0)
        (by fun_prop) (fun angle => raxis.left_moment eligible (rsmooth angle))).trans ?_
      simp [localFace, present, radialTrace, field, pull, point, aaxis, raxis]
    · have pos : cell.row.val + 1 < 512 := of_decide_eq_true present
      have eligible : raxis.reverse = false ∨ raxis.power = 0 := by
        by_cases first : cell.row.val = 0 <;> simp [raxis, radial, first, pos.ne]
      refine (radial_moment raxis aaxis field.uncurry (derivAxis 0 field).uncurry
        (fun time => time / raxis.factor) 1 smooth.continuous (partial_continuous smooth 0)
        (by fun_prop) (fun angle => raxis.right_moment eligible (rsmooth angle))).trans ?_
      simp [localFace, present, radialTrace, field, pull, point, aaxis, raxis, step]
    · have eligible : aaxis.reverse = true ∨ aaxis.power = 0 := by unfold aaxis angular; split <;> simp
      refine (angular_moment raxis aaxis field.uncurry (derivAxis 1 field).uncurry
        (fun angle => (angle-1) / aaxis.factor) 0 smooth.continuous
        (fun time => aaxis.left_moment eligible (asmooth time))).trans ?_
      simp [localFace, present, angularTrace, field, pull, point, aaxis, raxis]
    · have pos : cell.col.val + 1 < 128 := of_decide_eq_true present
      have eligible : aaxis.reverse = false ∨ aaxis.power = 0 := by simp [aaxis, angular, pos.ne]
      refine (angular_moment raxis aaxis field.uncurry (derivAxis 1 field).uncurry
        (fun angle => angle / aaxis.factor) 1 smooth.continuous
        (fun time => aaxis.right_moment eligible (asmooth time))).trans ?_
      simp [localFace, present, angularTrace, field, pull, point, aaxis, raxis, step]
  · simp [localFace, Cell.shape, present, Cell.average, squareIntegral]

end Cartan.PhysicalFaceMoments
