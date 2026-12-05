import Cartan.Lib.NormalMatrixInverse

/-!
The time derivative at zero of the mean curvature of the normal graph of `t u`, written in terms
of the jets of the chart, the normal and the height at the base point.
-/

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Matrix

namespace Cartan.NormalTube

/-- The jets at a point entering the mean curvature of a normal graph. -/
structure JetData (E : Type*) (n : ℕ) where
  x : E
  ν : E
  Xf : Fin n → E
  Nf : Fin n → E
  Xs : Fin n → Fin n → E
  Ns : Fin n → Fin n → E
  u0 : ℝ
  du : Fin n → ℝ
  ddu : Fin n → Fin n → ℝ

namespace JetData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (J : JetData E n)

/-- The normal direction of the graph at time `t`. -/
def D (t : ℝ) : E := -Real.sin (t * J.u0) • J.x + Real.cos (t * J.u0) • J.ν

/-- The first derivatives of the graph chart at time `t`. -/
def A (j : Fin n) (t : ℝ) : E :=
  Real.cos (t * J.u0) • J.Xf j + Real.sin (t * J.u0) • J.Nf j + (t * J.du j) • J.D t

/-- The second derivatives of the graph chart at time `t`. -/
def S (i j : Fin n) (t : ℝ) : E :=
  Real.cos (t * J.u0) • J.Xs i j + Real.sin (t * J.u0) • J.Ns i j +
    (t * J.du i) • (-Real.sin (t * J.u0) • J.Xf j + Real.cos (t * J.u0) • J.Nf j) +
    (t * J.du j) • (-Real.sin (t * J.u0) • J.Xf i + Real.cos (t * J.u0) • J.Nf i) -
    ((t * J.du i) * (t * J.du j)) • (Real.cos (t * J.u0) • J.x + Real.sin (t * J.u0) • J.ν) +
    (t * J.ddu i j) • J.D t

def gm (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪J.A i t, J.A j t⟫_ℝ

def wv (t : ℝ) : Fin n → ℝ := fun c => ⟪J.A c t, J.D t⟫_ℝ

def Pr (t : ℝ) : E := J.D t - ∑ k, ((J.gm t)⁻¹ *ᵥ J.wv t) k • J.A k t

def nu (t : ℝ) : E := ‖J.Pr t‖⁻¹ • J.Pr t

def H (t : ℝ) : ℝ := ((J.gm t)⁻¹ * Matrix.of fun i j => ⟪J.S i j t, J.nu t⟫_ℝ).trace

/-! Derivative values. -/

def Gi : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun i j => ⟪J.Xf i, J.Xf j⟫_ℝ)⁻¹

def Ad (j : Fin n) : E := J.u0 • J.Nf j + J.du j • J.ν

def gd : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪J.Xf i, J.Ad j⟫_ℝ + ⟪J.Ad i, J.Xf j⟫_ℝ

def wd : Fin n → ℝ := fun c => ⟪J.Xf c, -J.u0 • J.x⟫_ℝ + ⟪J.Ad c, J.ν⟫_ℝ

def Prd : E := -J.u0 • J.x - ∑ k, (J.Gi *ᵥ J.wd) k • J.Xf k

def Sd (i j : Fin n) : E := J.u0 • J.Ns i j + J.du i • J.Nf j + J.du j • J.Nf i + J.ddu i j • J.ν

def Hd : ℝ := ∑ i, ∑ j, ((-(J.Gi * J.gd * J.Gi)) i j * ⟪J.Xs j i, J.ν⟫_ℝ +
  J.Gi i j * (⟪J.Xs j i, J.Prd⟫_ℝ + ⟪J.Sd j i, J.ν⟫_ℝ))

/-! Values at zero. -/

@[simp] theorem D_zero : J.D 0 = J.ν := by simp [D]
@[simp] theorem A_zero (j : Fin n) : J.A j 0 = J.Xf j := by simp [A]
@[simp] theorem S_zero (i j : Fin n) : J.S i j 0 = J.Xs i j := by simp [S]
theorem gm_zero : J.gm 0 = Matrix.of fun i j => ⟪J.Xf i, J.Xf j⟫_ℝ := by
  ext i j; simp [gm]

/-! Derivatives. -/

theorem hasDerivAt_sin_mul : HasDerivAt (fun t => Real.sin (t * J.u0)) J.u0 0 :=
  ((hasDerivAt_id' (0 : ℝ)).mul_const J.u0).sin.congr_deriv (by simp)

theorem hasDerivAt_cos_mul : HasDerivAt (fun t => Real.cos (t * J.u0)) 0 0 :=
  ((hasDerivAt_id' (0 : ℝ)).mul_const J.u0).cos.congr_deriv (by simp)

theorem hasDerivAt_lin (c : ℝ) : HasDerivAt (fun t : ℝ => t * c) c 0 :=
  ((hasDerivAt_id' (0 : ℝ)).mul_const c).congr_deriv (by simp)

theorem hasDerivAt_D : HasDerivAt J.D (-J.u0 • J.x) 0 := by
  have := (J.hasDerivAt_sin_mul.neg.smul_const J.x).add (J.hasDerivAt_cos_mul.smul_const J.ν)
  unfold D
  exact this.congr_deriv (by simp)

theorem hasDerivAt_A (j : Fin n) : HasDerivAt (J.A j) (J.Ad j) 0 := by
  have := ((J.hasDerivAt_cos_mul.smul_const (J.Xf j)).add
    (J.hasDerivAt_sin_mul.smul_const (J.Nf j))).add ((hasDerivAt_lin (J.du j)).smul J.hasDerivAt_D)
  unfold A
  exact this.congr_deriv (by simp [Ad])

theorem hasDerivAt_S (i j : Fin n) : HasDerivAt (J.S i j) (J.Sd i j) 0 := by
  have hv1 := ((J.hasDerivAt_sin_mul.neg.smul_const (J.Xf j)).add
    (J.hasDerivAt_cos_mul.smul_const (J.Nf j)))
  have hv2 := ((J.hasDerivAt_sin_mul.neg.smul_const (J.Xf i)).add
    (J.hasDerivAt_cos_mul.smul_const (J.Nf i)))
  have hv3 := ((J.hasDerivAt_cos_mul.smul_const J.x).add (J.hasDerivAt_sin_mul.smul_const J.ν))
  have := (((((J.hasDerivAt_cos_mul.smul_const (J.Xs i j)).add
    (J.hasDerivAt_sin_mul.smul_const (J.Ns i j))).add ((hasDerivAt_lin (J.du i)).smul hv1)).add
    ((hasDerivAt_lin (J.du j)).smul hv2)).sub
    (((hasDerivAt_lin (J.du i)).mul (hasDerivAt_lin (J.du j))).smul hv3)).add
    ((hasDerivAt_lin (J.ddu i j)).smul J.hasDerivAt_D)
  unfold S
  exact this.congr_deriv (by simp [Sd])

theorem hasDerivAt_gm (i j : Fin n) : HasDerivAt (fun t => J.gm t i j) (J.gd i j) 0 := by
  have := (J.hasDerivAt_A i).inner ℝ (J.hasDerivAt_A j)
  simp only [gm, Matrix.of_apply]
  exact this.congr_deriv (by simp [gd])

theorem hasDerivAt_ginv (hdet : IsUnit (Matrix.of fun i j => ⟪J.Xf i, J.Xf j⟫_ℝ).det) (i j : Fin n) :
    HasDerivAt (fun t => (J.gm t)⁻¹ i j) ((-(J.Gi * J.gd * J.Gi)) i j) 0 := by
  have := hasDerivAt_inv_entry (g := J.gm) (g' := J.gd) J.hasDerivAt_gm
    (by rw [gm_zero]; exact hdet) i j
  rw [gm_zero] at this
  exact this

theorem hasDerivAt_wv (c : Fin n) : HasDerivAt (fun t => J.wv t c) (J.wd c) 0 := by
  have := (J.hasDerivAt_A c).inner ℝ J.hasDerivAt_D
  simp only [wv]
  exact this.congr_deriv (by simp [wd])

variable (hdet : IsUnit (Matrix.of fun i j => ⟪J.Xf i, J.Xf j⟫_ℝ).det)
  (hXν : ∀ i, ⟪J.Xf i, J.ν⟫_ℝ = 0) (hν : ‖J.ν‖ = 1) (hxν : ⟪J.x, J.ν⟫_ℝ = 0)
include hdet hXν

theorem wv_zero : J.wv 0 = 0 := by
  funext c; simp [wv, hXν]

theorem hasDerivAt_coeff (k : Fin n) :
    HasDerivAt (fun t => ((J.gm t)⁻¹ *ᵥ J.wv t) k) ((J.Gi *ᵥ J.wd) k) 0 := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
    (J.hasDerivAt_ginv hdet k l).mul (J.hasDerivAt_wv l)
  simp only [Matrix.mulVec, dotProduct]
  refine this.congr_deriv ?_
  have h0 := J.wv_zero hdet hXν
  simp only [h0, Pi.zero_apply, mul_zero, zero_add, gm_zero, Gi]

theorem Pr_zero : J.Pr 0 = J.ν := by
  simp [Pr, J.wv_zero hdet hXν]

theorem hasDerivAt_Pr : HasDerivAt J.Pr J.Prd 0 := by
  have := J.hasDerivAt_D.sub (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    (J.hasDerivAt_coeff hdet hXν k).smul (J.hasDerivAt_A k))
  unfold Pr
  refine this.congr_deriv ?_
  have h0 := J.wv_zero hdet hXν
  simp [Prd, h0]

include hν hxν in
theorem inner_ν_Prd : ⟪J.ν, J.Prd⟫_ℝ = 0 := by
  have hνx : ⟪J.ν, J.x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxν
  have hνX : ∀ i, ⟪J.ν, J.Xf i⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact hXν i
  simp [Prd, inner_sub_right, inner_smul_right, inner_sum, hνx, hνX]

include hν hxν in
theorem hasDerivAt_nu : HasDerivAt J.nu J.Prd 0 := by
  have hP0 := J.Pr_zero hdet hXν
  have hPd := J.hasDerivAt_Pr hdet hXν
  have hsq := hPd.norm_sq
  have hne : (fun t => ‖J.Pr t‖ ^ 2) 0 ≠ 0 := by simp [hP0, hν]
  have hsqrt := hsq.sqrt hne
  have hnorm : (fun t => √(‖J.Pr t‖ ^ 2)) = fun t => ‖J.Pr t‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [hnorm] at hsqrt
  have hinv := hsqrt.inv (by simp [hP0, hν])
  have := hinv.smul hPd
  unfold nu
  refine this.congr_deriv ?_
  have h1 := J.inner_ν_Prd hdet hXν hν hxν
  simp [hP0, hν, h1]

include hν hxν in
theorem hasDerivAt_H : HasDerivAt J.H J.Hd 0 := by
  have hnu := J.hasDerivAt_nu hdet hXν hν hxν
  have hnu0 : J.nu 0 = J.ν := by simp [nu, J.Pr_zero hdet hXν, hν]
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (J.hasDerivAt_ginv hdet i j).mul ((J.hasDerivAt_S j i).inner ℝ hnu)
  have e : J.H = fun t => ∑ i, ∑ j, (J.gm t)⁻¹ i j * ⟪J.S j i t, J.nu t⟫_ℝ := by
    funext t; simp [H, Matrix.trace, Matrix.mul_apply]
  rw [e]
  refine this.congr_deriv ?_
  simp only [Hd, hnu0, gm_zero, Gi, S_zero]

end JetData

end Cartan.NormalTube
