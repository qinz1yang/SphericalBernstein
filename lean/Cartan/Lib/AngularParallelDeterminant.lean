import Cartan.Lib.AngularScalarAreaJet
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Filter Topology Matrix Cartan.Round Cartan.Variation
open scoped ContDiff Matrix

namespace Cartan.Angular

variable {dim : ℕ}

def parallelMatrix (shape : Square dim) (angle : ℝ) : Square dim :=
  Real.cos angle • (1 : Square dim) - Real.sin angle • shape

theorem parallelMatrix_zero (shape : Square dim) : parallelMatrix shape 0 = 1 := by simp [parallelMatrix]

theorem contDiffAt_parallelMatrix (shape : Square dim) (angle : ℝ) (i j : Fin dim) :
    ContDiffAt ℝ ∞ (fun s => parallelMatrix shape s i j) angle := by
  simp only [parallelMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop

private def pencil (shape : Square dim) (x : ℝ) := ((1 : Square dim) + x • shape).det

private theorem pencil_smooth (shape : Square dim) : ContDiffAt ℝ 2 (pencil shape) 0 := by
  apply contDiffAt_coordinateDet (field := fun x : ℝ => 1 + x • shape)
  intro i j; change ContDiffAt ℝ 2 (fun x : ℝ => (1 : Square dim) i j + x * shape i j) 0; fun_prop

private theorem pencil_first (shape : Square dim) : deriv (pencil shape) 0 = shape.trace := by
  let poly := (det (1 + (Polynomial.X : Polynomial ℝ) • shape.map Polynomial.C)).divX.divX
  have heq : pencil shape = fun x => 1 + shape.trace*x + poly.eval x * x^2 :=
    funext fun x => Matrix.det_one_add_smul x shape
  rw [heq]
  have hh := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul shape.trace)).add
      ((poly.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2))
  simpa [Pi.add_def, Pi.mul_def, Pi.pow_def, id_def] using hh.deriv

private theorem pencilJet (shape : Square dim) : Jet (pencil shape) 1 shape.trace
    (shape.trace ^ 2 - (shape * shape).trace) := by
  have jp (mat : Square dim) : Jet (pencil mat) 1 mat.trace (iteratedDeriv 2 (pencil mat) 0) :=
    ⟨pencil_smooth mat, by simp [pencil], pencil_first mat, rfl⟩
  have negJet : Jet (fun x : ℝ => -x) 0 (-1) 0 := by
    simpa using (Jet.const (-1)).mul Jet.id
  have negSq : Jet (fun x : ℝ => -(x*x)) 0 0 (-2) := by
    convert negJet.comp (show Jet (fun t : ℝ => t*t) 0 0 2 by simpa using Jet.id.mul Jet.id) using 1 <;> ring
  have hleft := (jp shape).mul ((jp shape).comp negJet)
  have hright := (jp (shape*shape)).comp negSq
  have heq : (fun x => pencil shape x * pencil shape (-x)) = (fun x => pencil (shape*shape) (-(x*x))) := by
    funext x
    simp only [pencil, ← det_mul]; congr 1
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm,
      add_assoc]
  rw [heq] at hleft
  exact ⟨(jp _).smooth, (jp _).val_eq, (jp _).slope_eq, by linarith only [hleft.accel_eq.symm.trans hright.accel_eq]⟩

private theorem cosPowJet (dim : ℕ) : Jet (fun t => Real.cos t ^ dim) 1 0 (-dim) := by
  induction dim with
  | zero => simpa using Jet.const 1
  | succ n ih => simpa [pow_succ, Nat.cast_succ, sub_eq_add_neg, neg_add, add_comm] using ih.mul Jet.cos

theorem parallelMatrix_det_jet (shape : Square dim) (height : ℝ) :
    Jet (fun t => (parallelMatrix shape (t*height)).det) 1 (-shape.trace * height)
      (((-shape.trace)^2 - (shape*shape).trace - dim) * height^2) := by
  have ht : Jet Real.tan 0 1 0 := by
    refine ⟨Real.contDiffAt_tan.mpr (by simp), by simp, by simp [Real.deriv_tan], ?_⟩
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv Real.tan = fun x => (1 / Real.cos x ^ 2) from funext Real.deriv_tan]
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div ((Real.hasDerivAt_cos 0).pow 2) (by simp)).deriv
  have hneg : Jet (fun x => -Real.tan x) 0 (-1) 0 := by simpa using (Jet.const (-1)).mul ht
  have hbase := (cosPowJet dim).mul ((pencilJet shape).comp hneg)
  have hparallel : (fun angle => (parallelMatrix shape angle).det) =ᶠ[𝓝 0]
      (fun angle => Real.cos angle ^ dim * pencil shape (-Real.tan angle)) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne (show Real.cos 0 ≠ 0 by simp)] with t ht'
    have hscale : parallelMatrix shape t = Real.cos t • ((1 : Square dim) + (-Real.tan t) • shape) := by
      rw [smul_add, smul_smul, Real.tan_eq_sin_div_cos, mul_neg,
        show Real.cos t * (Real.sin t / Real.cos t) = Real.sin t by field_simp, neg_smul, ← sub_eq_add_neg]; rfl
    rw [hscale, det_smul, Fintype.card_fin]; rfl
  have hdim := (hbase.congr hparallel).comp (by simpa using Jet.id.mul (Jet.const height))
  convert hdim using 1 <;> ring

end Cartan.Angular
