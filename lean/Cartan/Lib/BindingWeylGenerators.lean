import Cartan.Lib.BindingDiagonalTrace
import Cartan.Lib.TracePlaneDifferentialFactors
import Cartan.Lib.TracePlaneMatrixLift

noncomputable section

open scoped ContDiff Topology

namespace Cartan.BindingWeylGenerators

open BindingDiagonalTrace Polar Polar.TracePlane

abbrev Disk := Vec 2

def embed (point : Disk) : Vec 4 := !₂[point 0, point 1, 0, 0]

def encode (point : Disk) : Plane := project (embed point)

def decode (point : Plane) : Disk := planePart (fromPlane point)

theorem decode_encode (point : Disk) : decode (encode point) = point := by
  rw [decode, encode, fromPlane_project]
  ext entry; fin_cases entry <;> rfl

theorem encode_permute (perm : Equiv.Perm (Fin 3)) (point : Disk) :
    encode (permute perm point) = move (perm, 1) (encode point) := by
  have he : embed (permute perm point) = reorder (embed point) perm 1 := by
    ext entry; fin_cases entry <;> simp [embed, permute, planePart, reorder]
  rw [encode, he]
  ext entry; fin_cases entry
  · change eigenvalues (reorder _ _ _) 0 = roots (project _) _
    rw [eigenvalues_reorder, roots_project]; rfl
  · change eigenvalues (reorder _ _ _) 1 = roots (project _) _
    rw [eigenvalues_reorder, roots_project]; rfl
  · simp [project, move, encode, embed, reorder]
  · rfl

theorem decode_move (symmetry : Weyl) (point : Plane) :
    decode (move symmetry point) = permute symmetry.1 (decode point) := by
  rw [decode, fromPlane_move]
  have he : eigenvalues (embed (decode point)) = eigenvalues (fromPlane point) := by
    simp [eigenvalues, embed, decode, planePart]
  change planePart (reorder _ _ _) = planePart (reorder (embed _) _ _)
  simp [planePart, reorder, he]

theorem smooth_encode : ContDiff ℝ ∞ encode := by
  apply contDiff_pi.mpr; intro entry
  fin_cases entry <;> simp [encode, project, embed, eigenvalues] <;> fun_prop

theorem smooth_decode : ContDiff ℝ ∞ decode := by
  apply contDiff_euclidean.mpr; intro entry
  fin_cases entry <;> simp [decode, planePart, fromPlane, coordOfValues, roots] <;> fun_prop

def radial (point : Disk) := point 0 ^ 2 + point 1 ^ 2

def cubic (point : Disk) := 3 * point 0 ^ 2 * point 1 - point 1 ^ 3

theorem norm_sq (point : Disk) : ‖point‖ ^ 2 = radial point := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

theorem encoded_radial (point : Disk) : generator 0 (encode point) = radial point / 2 := by
  simp [generator, encode, project, embed, eigenvalues, radial]
  field_simp <;> ring_nf <;> norm_num <;> ring

theorem encoded_cubic (point : Disk) : generator 1 (encode point) = (-1 / √6) * (cubic point / 3) := by
  simp [generator, encode, project, embed, eigenvalues, cubic]
  field_simp <;> ring_nf <;> norm_num <;> ring

theorem invariants_permute (perm : Equiv.Perm (Fin 3)) (point : Disk) :
    radial (permute perm point) = radial point ∧ cubic (permute perm point) = cubic point := by
  have he (index : Fin 4) := symmetric_generator index (perm, 1) (encode point)
  simp only [← encode_permute] at he
  have hr := he 0
  have hc := he 1
  rw [encoded_radial, encoded_radial] at hr
  rw [encoded_cubic, encoded_cubic] at hc
  have hn : (-1 / √6 : ℝ) ≠ 0 := by positivity
  exact ⟨by linarith, by linarith [mul_left_cancel₀ hn hc]⟩

theorem norm_permute (perm : Equiv.Perm (Fin 3)) (point : Disk) : ‖permute perm point‖ = ‖point‖ :=
  (sq_eq_sq₀ (by positivity) (by positivity)).mp (by simpa only [norm_sq] using (invariants_permute perm point).1)

theorem permute_neg (perm : Equiv.Perm (Fin 3)) (point : Disk) : permute perm (-point) = -permute perm point := by
  have he (entry : Fin 3) : eigenvalues (embed (-point)) entry = -eigenvalues (embed point) entry := by
    fin_cases entry <;> simp [eigenvalues, embed] <;> ring
  change planePart (reorder (embed (-point)) perm 1) = -planePart (reorder (embed point) perm 1)
  ext entry; fin_cases entry <;> simp [planePart, reorder, he] <;> ring

def coord (entry : Fin 2) : Disk →L[ℝ] ℝ := EuclideanSpace.proj entry

def radialForm (point : Disk) : Disk →L[ℝ] ℝ := point 0 • coord 0 + point 1 • coord 1

def cubicForm (point : Disk) : Disk →L[ℝ] ℝ :=
  (2 * point 0 * point 1) • coord 0 + (point 0 ^ 2 - point 1 ^ 2) • coord 1

theorem radial_deriv (point : Disk) : HasFDerivAt (fun arg => radial arg / 2) (radialForm point) point := by
  simp only [div_eq_mul_inv]
  have hd := (((coord 0).hasFDerivAt (x := point) |>.pow 2).add ((coord 1).hasFDerivAt.pow 2)).mul_const (2 : ℝ)⁻¹
  convert hd using 1
  · rfl
  · ext dir; simp [radialForm, coord]; ring

theorem cubic_deriv (point : Disk) : HasFDerivAt (fun arg => cubic arg / 3) (cubicForm point) point := by
  simp only [div_eq_mul_inv]
  have hd := (((((coord 0).hasFDerivAt (x := point) |>.pow 2).const_mul 3).mul (coord 1).hasFDerivAt).sub
    ((coord 1).hasFDerivAt.pow 3)).mul_const (3 : ℝ)⁻¹
  convert hd using 1
  · rfl
  · ext dir; simp [cubicForm, coord]; ring

def Invariant (field : Disk → ℝ) : Prop := ∀ perm point, field (permute perm point) = field point

theorem differential_factors {field : Disk → ℝ} (smooth : ContDiff ℝ ∞ field) (symm : Invariant field) :
    ∃ first second : Disk → ℝ, (ContDiff ℝ ∞ first ∧ Invariant first) ∧
      (ContDiff ℝ ∞ second ∧ Invariant second) ∧ ∀ point, HasFDerivAt field
        (first point • radialForm point + second point • cubicForm point) point := by
  have hinv : Symmetric (field ∘ decode) := fun symmetry point => by
    simp only [Function.comp_apply, decode_move]; exact symm _ _
  obtain ⟨coef, hcoef, hd⟩ := symmetric_differential_factors (smooth.comp smooth_decode) hinv
  have inv (index : Fin 4) : Invariant (coef index ∘ encode) := fun perm point => by
    simp only [Function.comp_apply, encode_permute]; exact (hcoef index).2 _ _
  refine ⟨coef 0 ∘ encode, fun point => coef 1 (encode point) * (-1 / √6),
    ⟨(hcoef 0).1.comp smooth_encode, inv 0⟩, ⟨((hcoef 1).1.comp smooth_encode).mul contDiff_const,
      fun perm point => congrArg (· * (-1 / √6)) (inv 1 perm point)⟩, ?_⟩
  intro point
  let encD := fderiv ℝ encode point
  have encH : HasFDerivAt encode encD point := (smooth_encode.differentiable (by simp) point).hasFDerivAt
  have pull (index : Fin 4) := (((contDiff_generator index).differentiable (by simp) (encode point)).hasFDerivAt.comp point encH).fderiv
  have hzero : generator 0 ∘ encode = fun arg => radial arg / 2 := funext encoded_radial
  have hone : generator 1 ∘ encode = fun arg => (-1 / √6) * (cubic arg / 3) := funext encoded_cubic
  have htwo : generator 2 ∘ encode = fun _ => 0 := by funext arg; simp [generator, encode, project, embed]
  have hthree : generator 3 ∘ encode = fun _ => 0 := rfl
  have hfun : (field ∘ decode) ∘ encode = field := funext fun arg => by simp [decode_encode]
  have calcD := (hd (encode point)).comp point encH
  rw [hfun] at calcD
  convert calcD using 1
  ext dir
  have pullAt (index : Fin 4) := DFunLike.congr_fun (pull index) dir
  simp only [ContinuousLinearMap.comp_apply] at pullAt
  simp only [Fin.sum_univ_four, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ← pullAt]
  rw [hzero, hone, htwo, hthree, (radial_deriv point).fderiv, ((cubic_deriv point).const_mul _).fderiv]
  simp; ring

end Cartan.BindingWeylGenerators
