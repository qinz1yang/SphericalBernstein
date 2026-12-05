import Cartan.Lib.AngularCylinderFrameBasis

noncomputable section

namespace Cartan.AngularCylinder

variable {dim size : ℕ}

def pairingForm : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ pairing (by intros; simp [pairing, inner_add_left, add_mul]; ring)
    (by intros; simp [pairing, real_inner_smul_left, mul_add, mul_assoc])
    (by intros; simp [pairing, inner_add_right, mul_add]; ring)
    (by intros; simp [pairing, real_inner_smul_right, mul_add]; ring)

def tangentLinear (point : Point size) : Point size →ₗ[ℝ] Point size where
  toFun := tangent point
  map_add' left right := by
    apply Prod.ext
    · rfl
    · simp [tangent, inner_add_right, add_smul]; abel
  map_smul' scale vec := by
    apply Prod.ext
    · rfl
    · simp [tangent, real_inner_smul_right, smul_sub, smul_smul]

def tracedProjection (field : Point size → ℝ) (point : Point size) : Point size →ₗ[ℝ] Point size :=
  let normal := unitNormal field point
  (tangentLinear point).comp ((LinearMap.id - (pairingForm.flip normal).smulRight normal).comp
    (tangentLinear point))

theorem tangentLinear_fixed (point vec : Point size) (hv : inner ℝ point.2 vec.2 = 0) :
    tangentLinear point vec = vec := by simp [tangentLinear, tangent, hv]

theorem parallelTrace_adapted (field : Point (dim + 2) → ℝ) (point : Point (dim + 2))
    (drift : ℝ → ℝ) (speed : ℝ) (normal : Vector (dim + 2)) (axes : Fin dim → Vector (dim + 2))
    (hgrad : grad field point = (-speed, normal))
    (hrr : inner ℝ point.2 point.2 = 1) (hnn : inner ℝ normal normal = 1)
    (hrn : inner ℝ point.2 normal = 0) (her : ∀ i, inner ℝ (axes i) point.2 = 0)
    (hen : ∀ i, inner ℝ (axes i) normal = 0) (hon : Orthonormal ℝ axes) :
    parallelTrace drift field point =
      -(pairing (fderiv ℝ (grad field) point (1, speed • normal)) (1, speed • normal) /
        (1 + speed ^ 2) + ∑ i, pairing (fderiv ℝ (grad field) point (0, axes i)) (0, axes i)) +
        drift point.1 * speed := by
  classical
  let gradientVec : Point (dim + 2) := (-speed, normal)
  let timeVec : Point (dim + 2) := (1, speed • normal)
  let sq := 1 + speed ^ 2
  let mag := Real.sqrt sq
  have hs : 0 < sq := by dsimp [sq]; positivity
  have hm : 0 < mag := Real.sqrt_pos.2 hs
  have hmm : mag * mag = sq := Real.mul_self_sqrt hs.le
  have hmag : length (grad field point) = mag := by
    rw [hgrad]; simp only [length, pairing, hnn]; congr 1; dsimp [sq]; ring
  have hunit : unitNormal field point = mag⁻¹ • gradientVec := by rw [unitNormal, hmag, hgrad]
  let proj := tracedProjection field point
  let derivMap := fderiv ℝ (grad field) point
  let diag := fun vec : Point (dim + 2) => pairing (derivMap vec) vec
  have diagScale (scale : ℝ) (vec : Point (dim + 2)) :
      diag (scale • vec) = scale ^ 2 * diag vec := by
    change pairingForm (derivMap (scale • vec)) (scale • vec) = _
    simp only [map_smul, LinearMap.smul_apply]
    change scale * (scale * diag vec) = _
    ring
  have hgt : tangentLinear point gradientVec = gradientVec := tangentLinear_fixed _ _ hrn
  have hproj (vec : Point (dim + 2)) (hv : inner ℝ point.2 vec.2 = 0) :
      proj vec = vec - (pairing vec gradientVec / sq) • gradientVec := by
    have ht := tangentLinear_fixed point vec hv
    change tangentLinear point (tangentLinear point vec -
      pairingForm (tangentLinear point vec) (unitNormal field point) • unitNormal field point) = _
    rw [ht, hunit, map_smul, smul_smul, map_sub, ht, map_smul, hgt]
    congr 2
    change mag⁻¹ * pairing vec gradientVec * mag⁻¹ = _
    rw [← hmm]; field_simp
  have ht : proj (1, 0) = (1 / sq) • timeVec := by
    rw [hproj _ (by simp)]
    apply Prod.ext
    · simp [pairing, gradientVec, timeVec]; dsimp [sq]; field_simp <;> ring
    · simp [pairing, gradientVec, timeVec, smul_smul, div_eq_mul_inv, mul_comm]
  have hn : proj (0, normal) = (speed / sq) • timeVec := by
    rw [hproj _ hrn]
    apply Prod.ext
    · change 0 - ((0 * -speed + inner ℝ normal normal) / sq) * -speed = speed / sq * 1
      rw [hnn]; ring
    · change normal - ((0 * -speed + inner ℝ normal normal) / sq) • normal =
        (speed / sq) • speed • normal
      rw [hnn, zero_mul, zero_add, smul_smul]
      calc
        _ = (1 - 1 / sq) • normal := by rw [sub_smul, one_smul]
        _ = _ := by congr 1; field_simp [hs.ne'] <;> dsimp [sq] <;> ring
  have hr : proj (0, point.2) = 0 := by
    have ht : tangentLinear point (0, point.2) = 0 := by
      change ((0 : ℝ), point.2 - inner ℝ point.2 point.2 • point.2) = 0
      rw [hrr, one_smul, sub_self]; rfl
    change tangentLinear point (tangentLinear point (0, point.2) -
      pairingForm (tangentLinear point (0, point.2)) _ • _) = _
    simp [ht]
  have he (i : Fin dim) : proj (0, axes i) = (0, axes i) := by
    rw [hproj _ ((real_inner_comm ..).trans (her i))]
    simp [gradientVec, pairing, hen]
  let incl := proj.comp (LinearMap.inr ℝ ℝ (Vector (dim + 2)))
  let form := pairingForm.compl₁₂ (derivMap.toLinearMap.comp incl) incl
  have hframe := frameBasisOrthonormal hon hrr hnn hrn her hen
  have sumEq := sum_frame_diag (EuclideanSpace.basisFun (Fin (dim + 2)) ℝ) (fullFrameBasis hframe) form
  change (∑ i : Fin (dim + 2), diag (proj (0, EuclideanSpace.basisFun _ ℝ i))) =
    ∑ i : Fin (dim + 2), diag (proj (0, fullFrameBasis hframe i)) at sumEq
  simp only [EuclideanSpace.basisFun_apply, fullFrameBasis, OrthonormalBasis.coe_mk] at sumEq
  conv_rhs at sumEq => rw [Fin.sum_univ_succ]; arg 2; rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hr, hn, he] at sumEq
  have hzero : diag 0 = 0 := by simp [diag, pairing]
  rw [hzero, zero_add, diagScale] at sumEq
  have hratio : (1 / sq) ^ 2 + (speed / sq) ^ 2 = 1 / sq := by
    field_simp [hs.ne'] <;> dsimp [sq] <;> ring
  change length (grad field point) * (0 - (diag (proj (1, 0)) +
    ∑ i : Fin (dim + 2), diag (proj (0, EuclideanSpace.single i 1))) / length (grad field point) -
    drift point.1 * (unitNormal field point).1) = -(diag timeVec / sq + ∑ i, diag (0, axes i)) + _
  rw [hmag, hunit, ht, diagScale, sumEq]
  change mag * (0 - _ / mag - drift point.1 * (mag⁻¹ * -speed)) = _
  rw [← add_assoc, ← add_mul, hratio]
  field_simp [hm.ne', hs.ne'] <;> ring

end Cartan.AngularCylinder
