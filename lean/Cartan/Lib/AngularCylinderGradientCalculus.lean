import Cartan.Lib.AngularProductCylinder

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder

variable {size : ℕ} {field : Point size → ℝ} {point : Point size}

theorem gradSmoothAt (hf : ContDiffAt ℝ ∞ field point) : ContDiffAt ℝ ∞ (grad field) point := by
  have ht := (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1, 0) : Point size)))
  have hs : ContDiffAt ℝ ∞ (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
    exact hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun pos : Point size => gradient (fun vec => field (pos.1, vec)) pos.2) point :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ hs
  exact ht.prodMk (hg.sub (((contDiffAt_snd.inner ℝ hg).smul contDiffAt_snd)))

theorem pairing_grad_apply (hf : DifferentiableAt ℝ field point) (vec : Point size)
    (hv : inner ℝ point.2 vec.2 = 0) : pairing (grad field point) vec = fderiv ℝ field point vec := by
  have hs := hf.hasFDerivAt.comp (f := fun pos : Vector size => (point.1, pos)) point.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 point.2)
  have hg : inner ℝ (gradient (fun pos => field (point.1, pos)) point.2) vec.2 =
      fderiv ℝ field point (0, vec.2) := by
    rw [inner_gradient_left]
    exact DFunLike.congr_fun hs.fderiv _
  have hv' : vec = vec.1 • ((1, 0) : Point size) + (0, vec.2) := by ext <;> simp
  simp only [pairing, grad, tangent, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero, hg]
  conv_rhs => rw [hv', map_add, map_smul]
  simp [mul_comm]

theorem grad_radial_inner (hunit : inner ℝ point.2 point.2 = 1) :
    inner ℝ (grad field point).2 point.2 = 0 := by
  simp only [grad, tangent, inner_sub_left, real_inner_smul_left, hunit, mul_one]
  rw [real_inner_comm point.2]
  ring

end Cartan.AngularCylinder
