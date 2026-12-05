import Cartan.Lib.EquatorLatitudeCoordinates
import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Set Metric NormedSpace
open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar.Latitude

open Cartan.Round

theorem scalar_block {dim : ℕ} (point : Vec (dim + 6)) : (coordinates dim point).snd.snd = scalar point := rfl

theorem scalar_act {dim : ℕ} (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orth : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) :
    scalar (act rot orth point) = scalar point := by
  rw [← scalar_block, act, (coordinates dim).apply_symm_apply]; rfl

theorem scalar_reflect {dim : ℕ} (point : Vec (dim + 6)) : scalar (reflection dim point) = -scalar point := by
  have hs (x : Vec (dim + 6)) : scalar x = (split dim 6 x).snd (Fin.last 5) := rfl
  rw [hs, reflection, LinearIsometryEquiv.trans_apply, (split dim 6).apply_symm_apply]; rfl

theorem act_mem_base {dim : ℕ} (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orth : Matrix.orthogonalGroup (Fin dim) ℝ) {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    act rot orth point ∈ inSpace (equator dim) := by simpa only [mem_base, norm_polar_act, scalar_act] using hp

theorem reflection_mem_base {dim : ℕ} {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    reflection dim point ∈ inSpace (equator dim) := by simpa only [mem_base, LinearIsometryEquiv.norm_map,
      scalar_reflect, neg_eq_zero] using hp

private theorem act_mix {dim : ℕ} (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orth : Matrix.orthogonalGroup (Fin dim) ℝ) (a b : ℝ) (x y : Vec (dim + 6)) :
    act rot orth (a • x + b • y) = a • act rot orth x + b • act rot orth y := by
  apply (coordinates dim).injective
  simp only [act, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change (orth.val.mulVec (a • (coordinates dim x).fst.ofLp + b • (coordinates dim y).fst.ofLp)) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change rot.val * (a • (coordinates dim x).snd.fst.val + b • (coordinates dim y).snd.fst.val) * rot.valᵀ =
        a • (rot.val * (coordinates dim x).snd.fst.val * rot.valᵀ) + b • (rot.val * (coordinates dim y).snd.fst.val * rot.valᵀ)
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    · rfl

private theorem scalar_axis {dim : ℕ} (point : Vec (dim + 6)) : scalar (equatorUnitNormal dim point) = 1 := by
  simp [scalar, equatorUnitNormal, axis]

private theorem front_axis {dim : ℕ} (point : Vec (dim + 6)) : front (equatorUnitNormal dim point) = 0 := by
  apply PiLp.ext; intro pos; simp [front, equatorUnitNormal, axis]

private theorem axis_norm {dim : ℕ} (point : Vec (dim + 6)) : ‖equatorUnitNormal dim point‖ = 1 := by
  simp [equatorUnitNormal, axis]

private theorem front_eq_zero {dim : ℕ} {point : Vec (dim + 6)} (hn : ‖point‖ = 1) (hs : scalar point ^ 2 = 1) :
    front point = 0 := by
  have he := norm_sq point
  rw [hn, hs, one_pow] at he
  apply norm_eq_zero.mp; nlinarith

theorem act_normal_position {dim : ℕ} (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orth : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) (ht : ℝ) :
    act rot orth (normalPoint point (equatorUnitNormal dim point) ht) =
      normalPoint (act rot orth point) (equatorUnitNormal dim (act rot orth point)) ht := by
  have hf : act rot orth (equatorUnitNormal dim point) = equatorUnitNormal dim (act rot orth point) := by
    apply ext
    · rw [front_axis]; apply front_eq_zero
      · rw [norm_polar_act, axis_norm]
      · rw [scalar_act, scalar_axis, one_pow]
    · rw [scalar_act, scalar_axis, scalar_axis]
  simp only [normalPoint, act_mix, hf]

theorem reflect_normal_position {dim : ℕ} (point : Vec (dim + 6)) (ht : ℝ) :
    reflection dim (normalPoint point (equatorUnitNormal dim point) ht) =
      normalPoint (reflection dim point) (equatorUnitNormal dim (reflection dim point)) (-ht) := by
  have hf : reflection dim (equatorUnitNormal dim point) = -equatorUnitNormal dim (reflection dim point) := by
    apply ext
    · have hn : front (-equatorUnitNormal dim (reflection dim point)) = -front (equatorUnitNormal dim (reflection dim point)) := rfl
      rw [hn, front_axis, neg_zero]; apply front_eq_zero
      · rw [LinearIsometryEquiv.norm_map, axis_norm]
      · rw [scalar_reflect, scalar_axis]; norm_num
    · change scalar (reflection dim (equatorUnitNormal dim point)) = -scalar (equatorUnitNormal dim (reflection dim point))
      rw [scalar_reflect, scalar_axis, scalar_axis]
  simp only [normalPoint, map_add, map_smul, hf, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg]

theorem normal_mem_graph {dim : ℕ} (height : Vec (dim + 6) → ℝ)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    normalPoint point (equatorUnitNormal dim point) (height point) ∈
      inSpace (graph (equator dim) (equatorUnitNormal dim) height) := by
  let pos := normalPoint point (equatorUnitNormal dim point) (height point)
  have hn : ‖pos‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [norm_sq, normalPoint_front, normalPoint_scalar hp, norm_smul, norm_front hp, mul_one, Real.norm_eq_abs,
      sq_abs, one_pow, add_comm, Real.sin_sq_add_cos_sq]
  exact ⟨⟨pos, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨point, hp, rfl⟩, rfl⟩

theorem height_at_normal_mem {dim : ℕ} {height : Vec (dim + 6) → ℝ}
    (hsmall : ∀ point ∈ inSpace (equator dim), |height point| < Real.pi / 2)
    {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) {angle : ℝ} (ha : |angle| < Real.pi / 2)
    (hm : normalPoint point (equatorUnitNormal dim point) angle ∈ inSpace (graph (equator dim) (equatorUnitNormal dim) height)) :
    height point = angle := by
  obtain ⟨spherePoint, ⟨other, ho, he⟩, he'⟩ := hm
  have heq := he.trans he'
  have hangle {value : ℝ} (hv : |value| < Real.pi / 2) : -(Real.pi / 2) < value ∧ value < Real.pi / 2 := abs_lt.mp hv
  have hcos {value : ℝ} (hv : |value| < Real.pi / 2) : 0 < Real.cos value :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hangle hv).1], (hangle hv).2⟩
  have horizontal := congrArg (fun x => NormedSpace.normalize (front x)) heq
  simp only [normalPoint_front, normalize_smul_of_pos (hcos (hsmall _ ho)), normalize_smul_of_pos (hcos ha),
    normalize_eq_self_of_norm_eq_one (norm_front hp), normalize_eq_self_of_norm_eq_one (norm_front ho)] at horizontal
  have heqp : other = point := ext horizontal ((mem_base.mp ho).2.trans (mem_base.mp hp).2.symm)
  subst other
  have hs := congrArg (fun x => Real.arcsin (scalar x)) heq
  have readback {a : ℝ} (h : |a| < Real.pi / 2) : Real.arcsin (Real.sin a) = a :=
    Real.arcsin_sin (by linarith [(hangle h).1]) (hangle h).2.le
  simpa only [normalPoint_scalar hp, readback (hsmall _ hp), readback ha] using hs

end Cartan.Polar.Latitude
