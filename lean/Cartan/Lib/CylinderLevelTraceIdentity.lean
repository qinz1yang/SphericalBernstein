import Cartan.Lib.CylinderLiftHessian
import Cartan.Lib.DefiningFunctionMeanTrace

/-!
The trace identity: at a lifted point `location t θ dir`, the Hessian trace of the defining
function of the lifted level over the tangent space equals `cosh² t` times the cylinder level
expression `levelTrace + drift · ∂ₜ`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

/-! ### Generic sums over the standard basis -/

lemma sum_inner_axis_inner' {N : ℕ} (P R : Space N) :
    ∑ b, ⟪P, axis b⟫_ℝ * ⟪R, axis b⟫_ℝ = ⟪P, R⟫_ℝ := by
  have := sum_inner_axis_mul (innerSL ℝ R) P
  simp only [innerSL_apply_apply] at this
  rw [this, real_inner_comm]

lemma sum_inner_axis_sq' {N : ℕ} (P : Space N) : ∑ b, ⟪P, axis b⟫_ℝ ^ 2 = ‖P‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← sum_inner_axis_inner']
  simp [sq]

/-- Sum of a bilinear form over the projections of the basis on the complement of an
orthonormal pair. -/
lemma sum_bilinear_proj' {N : ℕ} (B : Space N →L[ℝ] Space N →L[ℝ] ℝ) (r n : Space N)
    (hr : ‖r‖ = 1) (hn : ‖n‖ = 1) (hrn : ⟪r, n⟫_ℝ = 0) :
    ∑ c, B (axis c - ⟪axis c, r⟫_ℝ • r - ⟪axis c, n⟫_ℝ • n)
        (axis c - ⟪axis c, r⟫_ℝ • r - ⟪axis c, n⟫_ℝ • n) =
      ∑ c, B (axis c) (axis c) - B r r - B n n := by
  have e1 : ∑ c, ⟪axis c, r⟫_ℝ * B (axis c) r = B r r := by
    have := sum_inner_axis_mul (B.flip r) r
    simpa [real_inner_comm] using this
  have e2 : ∑ c, ⟪axis c, n⟫_ℝ * B (axis c) n = B n n := by
    have := sum_inner_axis_mul (B.flip n) n
    simpa [real_inner_comm] using this
  have e3 : ∑ c, ⟪axis c, r⟫_ℝ * B r (axis c) = B r r := by
    have := sum_inner_axis_mul (B r) r
    simpa [real_inner_comm] using this
  have e4 : ∑ c, ⟪axis c, n⟫_ℝ * B n (axis c) = B n n := by
    have := sum_inner_axis_mul (B n) n
    simpa [real_inner_comm] using this
  have e5 : ∑ c, ⟪axis c, r⟫_ℝ * ⟪axis c, r⟫_ℝ = 1 := by
    have := sum_inner_axis_inner' r r
    rw [real_inner_self_eq_norm_sq, hr] at this
    simpa [real_inner_comm] using this
  have e6 : ∑ c, ⟪axis c, n⟫_ℝ * ⟪axis c, n⟫_ℝ = 1 := by
    have := sum_inner_axis_inner' n n
    rw [real_inner_self_eq_norm_sq, hn] at this
    simpa [real_inner_comm] using this
  have e7 : ∑ c, ⟪axis c, r⟫_ℝ * ⟪axis c, n⟫_ℝ = 0 := by
    have := sum_inner_axis_inner' r n
    rw [hrn] at this
    simpa [real_inner_comm] using this
  have hexp : ∀ c, B (axis c - ⟪axis c, r⟫_ℝ • r - ⟪axis c, n⟫_ℝ • n)
      (axis c - ⟪axis c, r⟫_ℝ • r - ⟪axis c, n⟫_ℝ • n) =
      B (axis c) (axis c) - ⟪axis c, r⟫_ℝ * B (axis c) r - ⟪axis c, n⟫_ℝ * B (axis c) n
      - ⟪axis c, r⟫_ℝ * B r (axis c) + (⟪axis c, r⟫_ℝ * ⟪axis c, r⟫_ℝ) * B r r
      + (⟪axis c, r⟫_ℝ * ⟪axis c, n⟫_ℝ) * (B r n + B n r)
      - ⟪axis c, n⟫_ℝ * B n (axis c) + (⟪axis c, n⟫_ℝ * ⟪axis c, n⟫_ℝ) * B n n := by
    intro c
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, e1, e2, e3,
    e4, e5, e6, e7]
  ring

/-! ### Inner products with the axial and nonaxial parts -/

lemma inner_nonaxial' {dim : ℕ} (z : Space 6) (v : Space (dim + 6)) :
    ⟪z, nonaxial dim v⟫_ℝ = ⟪join (0 : Space dim) z, v⟫_ℝ := by
  conv_rhs => rw [← join_axialPart_nonaxial' v]
  rw [inner_join']
  simp

lemma inner_axialPart' {dim : ℕ} (z : Space dim) (v : Space (dim + 6)) :
    ⟪z, axialPart dim v⟫_ℝ = ⟪join z (0 : Space 6), v⟫_ℝ := by
  conv_rhs => rw [← join_axialPart_nonaxial' v]
  rw [inner_join']
  simp

lemma norm_nonaxial_sq' {dim : ℕ} (v : Space (dim + 6)) :
    ‖nonaxial dim v‖ ^ 2 = ∑ j : Fin 6, ⟪join (0 : Space dim) (axis j), v⟫_ℝ ^ 2 := by
  rw [← sum_inner_axis_sq']
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_comm, inner_nonaxial']

lemma norm_axialPart_sq' {dim : ℕ} (v : Space (dim + 6)) :
    ‖axialPart dim v‖ ^ 2 = ∑ j : Fin dim, ⟪join (axis j) (0 : Space 6), v⟫_ℝ ^ 2 := by
  rw [← sum_inner_axis_sq']
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_comm, inner_axialPart']

lemma norm_axis' {N : ℕ} (j : Fin N) : ‖(axis j : Space N)‖ = 1 := by
  simp [axis]

lemma sum_norm_nonaxial_sq' (dim : ℕ) :
    ∑ b : Fin (dim + 6), ‖nonaxial dim (axis b)‖ ^ 2 = 6 := by
  simp only [norm_nonaxial_sq']
  rw [Finset.sum_comm]
  have : ∀ j : Fin 6, ∑ b : Fin (dim + 6), ⟪join (0 : Space dim) (axis j), axis b⟫_ℝ ^ 2 = 1 := by
    intro j
    rw [sum_inner_axis_sq', ← real_inner_self_eq_norm_sq, inner_join', real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_axis']
    simp
  simp [this]

lemma sum_norm_axialPart_sq' (dim : ℕ) :
    ∑ b : Fin (dim + 6), ‖axialPart dim (axis b)‖ ^ 2 = dim := by
  simp only [norm_axialPart_sq']
  rw [Finset.sum_comm]
  have : ∀ j : Fin dim, ∑ b : Fin (dim + 6), ⟪join (axis j) (0 : Space 6), axis b⟫_ℝ ^ 2 = 1 := by
    intro j
    rw [sum_inner_axis_sq', ← real_inner_self_eq_norm_sq, inner_join', real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_axis']
    simp
  simp [this]

/-! ### Linear algebra of the tangent map -/

/-- The adjoint of `liftTangent`. -/
def liftAdjoint (dim : ℕ) (t : ℝ) (θ : Space 6) (dir : Space dim) (w : Space 7) :
    Space (dim + 6) :=
  join (axial w • dir)
    (Real.cosh t • (horizontal w - ⟪θ, horizontal w⟫_ℝ • θ) - (Real.sinh t * axial w) • θ)

lemma space7_ext' {p q : Space 7} (h1 : horizontal p = horizontal q) (h2 : axial p = axial q) :
    p = q := by
  rw [← appendReal_horizontal_axial p, ← appendReal_horizontal_axial q, h1, h2]

lemma horizontal_add' (p q : Space 7) : horizontal (p + q) = horizontal p + horizontal q :=
  map_add horizontalL p q
lemma horizontal_sub' (p q : Space 7) : horizontal (p - q) = horizontal p - horizontal q :=
  map_sub horizontalL p q
lemma horizontal_smul' (c : ℝ) (p : Space 7) : horizontal (c • p) = c • horizontal p :=
  map_smul horizontalL c p
lemma axial_add' (p q : Space 7) : axial (p + q) = axial p + axial q := map_add axialL p q
lemma axial_sub' (p q : Space 7) : axial (p - q) = axial p - axial q := map_sub axialL p q
lemma axial_smul' (c : ℝ) (p : Space 7) : axial (c • p) = c * axial p := map_smul axialL c p
lemma nonaxial_add'' {dim : ℕ} (p q : Space (dim + 6)) :
    nonaxial dim (p + q) = nonaxial dim p + nonaxial dim q := map_add (nonaxialL dim) p q
lemma nonaxial_smul'' {dim : ℕ} (c : ℝ) (p : Space (dim + 6)) :
    nonaxial dim (c • p) = c • nonaxial dim p := map_smul (nonaxialL dim) c p
lemma axialPart_add'' {dim : ℕ} (p q : Space (dim + 6)) :
    axialPart dim (p + q) = axialPart dim p + axialPart dim q := map_add (axialPartL dim) p q
lemma axialPart_smul'' {dim : ℕ} (c : ℝ) (p : Space (dim + 6)) :
    axialPart dim (c • p) = c • axialPart dim p := map_smul (axialPartL dim) c p

lemma inner_liftTangent_adjoint {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim)
    (v : Space (dim + 6)) (w : Space 7) :
    ⟪liftTangent dim t θ dir v, w⟫_ℝ = ⟪v, liftAdjoint dim t θ dir w⟫_ℝ := by
  conv_rhs => rw [← join_axialPart_nonaxial' v]
  rw [liftAdjoint, inner_join', inner_space7, liftTangent, horizontal_appendReal,
    axial_appendReal]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm,
    RCLike.conj_to_real]
  ring

lemma liftTangent_add' {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim) (v v' : Space (dim + 6)) :
    liftTangent dim t θ dir (v + v') = liftTangent dim t θ dir v + liftTangent dim t θ dir v' := by
  apply space7_ext'
  · simp only [horizontal_add', liftTangent, horizontal_appendReal, nonaxial_add'', inner_add_right]
    (module)
  · simp only [axial_add', liftTangent, axial_appendReal, nonaxial_add'', axialPart_add'',
      inner_add_right]
    ring

lemma liftTangent_smul' {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim) (c : ℝ)
    (v : Space (dim + 6)) :
    liftTangent dim t θ dir (c • v) = c • liftTangent dim t θ dir v := by
  apply space7_ext'
  · simp only [horizontal_smul', liftTangent, horizontal_appendReal, nonaxial_smul'',
      inner_smul_right]
    (module)
  · simp only [axial_smul', liftTangent, axial_appendReal, nonaxial_smul'', axialPart_smul'',
      inner_smul_right]
    ring

def liftTangentL (dim : ℕ) (t : ℝ) (θ : Space 6) (dir : Space dim) :
    Space (dim + 6) →L[ℝ] Space 7 :=
  LinearMap.toContinuousLinearMap
    { toFun := liftTangent dim t θ dir
      map_add' := liftTangent_add' t θ dir
      map_smul' := liftTangent_smul' t θ dir }

@[simp] lemma liftTangentL_apply {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim)
    (v : Space (dim + 6)) : liftTangentL dim t θ dir v = liftTangent dim t θ dir v := rfl

lemma liftTangent_adjoint {dim : ℕ} (t : ℝ) {θ : Space 6} (hθ : ‖θ‖ = 1) {dir : Space dim}
    (hdir : ‖dir‖ = 1) (w : Space 7) :
    liftTangent dim t θ dir (liftAdjoint dim t θ dir w) =
      Real.cosh t ^ 2 • (w - ⟪w, appendReal θ 0⟫_ℝ • appendReal θ 0) := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hdd : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir]; norm_num
  have hwr : ⟪w, appendReal θ 0⟫_ℝ = ⟪horizontal w, θ⟫_ℝ := by
    rw [inner_space7]; simp
  have hh : horizontal (Real.cosh t ^ 2 • (w - ⟪w, appendReal θ 0⟫_ℝ • appendReal θ 0)) =
      Real.cosh t ^ 2 • (horizontal w - ⟪horizontal w, θ⟫_ℝ • θ) := by
    rw [hwr, ← horizontalL_apply, map_smul, map_sub, map_smul, horizontalL_apply,
      horizontalL_apply, horizontal_appendReal]
  have ha : axial (Real.cosh t ^ 2 • (w - ⟪w, appendReal θ 0⟫_ℝ • appendReal θ 0)) =
      Real.cosh t ^ 2 * axial w := by
    rw [← axialL_apply, map_smul, map_sub, map_smul, axialL_apply, axialL_apply, axial_appendReal]
    simp
  apply space7_ext'
  · rw [hh]
    simp only [liftTangent, liftAdjoint, horizontal_appendReal,
      nonaxial_join', inner_sub_right, inner_smul_right, hθθ, real_inner_comm θ (horizontal w)]
    (module)
  · rw [ha]
    simp only [liftTangent, liftAdjoint, axial_appendReal, nonaxial_join',
      axialPart_join', inner_sub_right, inner_smul_right, hθθ, hdd,
      real_inner_comm θ (horizontal w), smul_eq_mul]
    rw [Real.cosh_sq]
    ring

/-- `∑ B(L eᵦ, L eᵦ) = cosh² t (tr B - B(rad, rad))`. -/
lemma sum_hessian_liftTangent {dim : ℕ} (t : ℝ) {θ : Space 6} (hθ : ‖θ‖ = 1) {dir : Space dim}
    (hdir : ‖dir‖ = 1) (B : Space 7 →L[ℝ] Space 7 →L[ℝ] ℝ) :
    ∑ b, B (liftTangent dim t θ dir (axis b)) (liftTangent dim t θ dir (axis b)) =
      Real.cosh t ^ 2 * (∑ c, B (axis c) (axis c) - B (appendReal θ 0) (appendReal θ 0)) := by
  have h1 : ∀ b, B (liftTangentL dim t θ dir (axis b)) (liftTangentL dim t θ dir (axis b)) =
      ∑ c, ⟪liftTangentL dim t θ dir (axis b), axis c⟫_ℝ *
        B (axis c) (liftTangentL dim t θ dir (axis b)) := by
    intro b
    have := sum_inner_axis_mul (B.flip (liftTangentL dim t θ dir (axis b)))
      (liftTangentL dim t θ dir (axis b))
    simpa using this.symm
  have h2 : ∀ c, ∑ b, ⟪liftTangentL dim t θ dir (axis b), axis c⟫_ℝ *
      B (axis c) (liftTangentL dim t θ dir (axis b)) =
      B (axis c) (liftTangentL dim t θ dir (liftAdjoint dim t θ dir (axis c))) := by
    intro c
    have := sum_inner_axis_mul ((B (axis c)).comp (liftTangentL dim t θ dir))
      (liftAdjoint dim t θ dir (axis c))
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [liftTangentL_apply, inner_liftTangent_adjoint, real_inner_comm]
  have h3 : ∑ b, B (liftTangent dim t θ dir (axis b)) (liftTangent dim t θ dir (axis b)) =
      ∑ c, B (axis c) (liftTangentL dim t θ dir (liftAdjoint dim t θ dir (axis c))) := by
    have e : ∀ b, B (liftTangent dim t θ dir (axis b)) (liftTangent dim t θ dir (axis b)) =
        B (liftTangentL dim t θ dir (axis b)) (liftTangentL dim t θ dir (axis b)) := fun b => rfl
    simp only [e, h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => h2 c)
  rw [h3]
  simp only [liftTangentL_apply, liftTangent_adjoint t hθ hdir, map_smul, map_sub, smul_eq_mul]
  have e1 : ∑ c, ⟪axis c, appendReal θ 0⟫_ℝ * B (axis c) (appendReal θ 0) =
      B (appendReal θ 0) (appendReal θ 0) := by
    have := sum_inner_axis_mul (B.flip (appendReal θ 0)) (appendReal θ 0)
    simpa [real_inner_comm] using this
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, e1]

end Cartan.Cylinder
