import Cartan.Lib.AngularProductCylinder

noncomputable section

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ}

theorem pair_comm (u v : Point size) : pairing u v = pairing v u := by
  simp only [pairing, real_inner_comm v.2 u.2, mul_comm v.1 u.1]

@[simp] theorem pair_add_left (u v z : Point size) :
    pairing (u + v) z = pairing u z + pairing v z := by
  simp [pairing, inner_add_left, add_mul] <;> ring

@[simp] theorem pair_sub_left (u v z : Point size) :
    pairing (u - v) z = pairing u z - pairing v z := by
  simp [pairing, inner_sub_left, sub_mul] <;> ring

@[simp] theorem pair_smul_left (r : ℝ) (u v : Point size) :
    pairing (r • u) v = r * pairing u v := by
  simp [pairing, real_inner_smul_left, mul_add, mul_assoc]

@[simp] theorem pair_add_right (u v z : Point size) :
    pairing u (v + z) = pairing u v + pairing u z := by
  rw [pair_comm, pair_add_left, pair_comm v, pair_comm z]

@[simp] theorem pair_sub_right (u v z : Point size) :
    pairing u (v - z) = pairing u v - pairing u z := by
  rw [pair_comm, pair_sub_left, pair_comm v, pair_comm z]

@[simp] theorem pair_smul_right (r : ℝ) (u v : Point size) :
    pairing u (r • v) = r * pairing u v := by
  rw [pair_comm, pair_smul_left, pair_comm v]

theorem pair_self (u : Point size) : pairing u u = u.1 ^ 2 + ‖u.2‖ ^ 2 := by
  simp [pairing, real_inner_self_eq_norm_sq, pow_two]

theorem len_nonneg (u : Point size) : 0 ≤ length u := Real.sqrt_nonneg _

theorem len_sq (u : Point size) : length u ^ 2 = pairing u u :=
  Real.sq_sqrt (by rw [pair_self]; positivity)

theorem snd_le_len (u : Point size) : ‖u.2‖ ≤ length u := by
  apply (sq_le_sq₀ (norm_nonneg _) (len_nonneg _)).mp
  rw [len_sq, pair_self]
  linarith [sq_nonneg u.1]

theorem len_smul (r : ℝ) (u : Point size) : length (r • u) = |r| * length u := by
  apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (abs_nonneg _) (len_nonneg _))).mp
  simp [len_sq, mul_pow, sq_abs] <;> ring

@[simp] theorem tan_add (x u v : Point size) : tangent x (u + v) = tangent x u + tangent x v := by
  ext1 <;> simp [tangent, inner_add_right, add_smul] <;> abel

@[simp] theorem tan_smul (x : Point size) (r : ℝ) (v : Point size) :
    tangent x (r • v) = r • tangent x v := by
  ext1 <;> simp [tangent, real_inner_smul_right, smul_sub, smul_smul]

def tanMap (x : Point size) : Point size →ₗ[ℝ] Point size where
  toFun := tangent x
  map_add' := tan_add x
  map_smul' := tan_smul x

def pairMap (u : Point size) : Point size →ₗ[ℝ] ℝ where
  toFun := pairing u
  map_add' := pair_add_right u
  map_smul' r v := pair_smul_right r u v

theorem tan_pair (x u v : Point size) : pairing (tangent x u) v = pairing u (tangent x v) := by
  simp [pairing, tangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x.2 u.2] <;> ring

theorem tan_grad (x : Point size) (hx : ‖x.2‖ = 1) (a : Point size → ℝ) :
    tangent x (grad a x) = grad a x := by
  ext1 <;> simp [grad, tangent, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx]

theorem tan_normal (x : Point size) (hx : ‖x.2‖ = 1) (g : Point size → ℝ) :
    tangent x (unitNormal g x) = unitNormal g x := by simp [unitNormal, tan_grad x hx]

theorem pair_normal (x : Point size) (g : Point size → ℝ) (hg : length (grad g x) ≠ 0) :
    pairing (unitNormal g x) (unitNormal g x) = 1 := by
  unfold unitNormal
  rw [pair_smul_left, pair_smul_right, ← len_sq]
  field_simp

def projMap (x : Point size) (g : Point size → ℝ) : Point size →ₗ[ℝ] Point size :=
  tanMap x - ((pairMap (unitNormal g x)).comp (tanMap x)).smulRight (unitNormal g x)

theorem proj_apply (x v : Point size) (g : Point size → ℝ) :
    projMap x g v = levelProjection g x v := by
  change tangent x v - pairing (unitNormal g x) (tangent x v) • _ = _
  rw [pair_comm]; rfl

theorem residual_sq (u n : Point size) (hn : pairing n n = 1) :
    length (u - pairing u n • n) ^ 2 = length u ^ 2 - pairing u n ^ 2 := by
  simp only [len_sq, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hn,
    pair_comm n u]
  ring

theorem pair_unit_le (u n : Point size) (hn : pairing n n = 1) :
    |pairing u n| ≤ length u := by
  apply (sq_le_sq₀ (abs_nonneg _) (len_nonneg _)).mp
  rw [sq_abs]
  linarith [residual_sq u n hn, sq_nonneg (length (u - pairing u n • n))]

abbrev timeAxis (size : ℕ) : Point size := (1, 0)

@[simp] theorem tan_time (x : Point size) : tangent x (timeAxis size) = timeAxis size := by
  simp [tangent, timeAxis]

@[simp] theorem pair_time (v : Point size) : pairing (timeAxis size) v = v.1 := by
  simp [pairing, timeAxis]

theorem proj_time_len (x : Point size) (g : Point size → ℝ)
    (hn : pairing (unitNormal g x) (unitNormal g x) = 1) :
    length (levelProjection g x (timeAxis size)) ≤ 1 := by
  apply (sq_le_sq₀ (len_nonneg _) zero_le_one).mp
  unfold levelProjection
  rw [tan_time, residual_sq _ _ hn, len_sq, pair_time, pair_time]
  nlinarith [sq_nonneg (unitNormal g x).1]

end Cartan.AngularCylinder.Contact
