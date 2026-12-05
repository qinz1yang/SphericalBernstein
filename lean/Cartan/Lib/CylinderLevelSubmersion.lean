import Cartan.Lib.LevelCylinderGeometry

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

private def horizontalLinear : Space 7 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := horizontal
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def levelConstraints (equation : Space 7 → ℝ) (pos : Space 7) : ℝ × ℝ :=
  (‖horizontal pos‖ ^ 2, equation pos)

theorem contDiffAt_levelConstraints {equation : Space 7 → ℝ} {pos : Space 7}
    (smooth : ContDiffAt ℝ ∞ equation pos) : ContDiffAt ℝ ∞ (levelConstraints equation) pos :=
  (horizontalLinear.contDiff.contDiffAt.norm_sq ℝ).prodMk smooth

theorem levels_near_constraints {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    {point : Space 7} (opened : IsOpen domain) (member : point ∈ levels domain equation) :
    ∀ᶠ pos in 𝓝 point, pos ∈ levels domain equation ↔ levelConstraints equation pos = levelConstraints equation point := by
  obtain ⟨hp, ht, hu, hz⟩ := member
  have timeNear : ∀ᶠ pos in 𝓝 point, 0 < axial pos :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).continuous).mem_nhds ht
  filter_upwards [opened.mem_nhds hp, timeNear] with pos hd ht'
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_, _) = (_, _)
  simp only [hd, ht', true_and, hu, one_pow, hz, Prod.mk.injEq]
  have hn := norm_nonneg (horizontal pos)
  constructor
  · rintro ⟨h, hzero⟩
    exact ⟨by rw [h]; norm_num, hzero⟩
  · rintro ⟨h, hzero⟩
    exact ⟨by nlinarith, hzero⟩

private theorem inner_radial (vec : Space 6) (vel : Space 7) :
    ⟪appendReal vec 0, vel⟫_ℝ = ⟪vec, horizontal vel⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, appendReal, horizontal]
  right
  apply Fin.snoc_last

private theorem horizontal_radial (vec : Space 6) : horizontal (appendReal vec 0) = vec := by
  apply PiLp.ext
  intro index
  simp [horizontal, appendReal]

theorem levelConstraints_full {equation : Space 7 → ℝ} {point : Space 7}
    (smooth : ContDiffAt ℝ ∞ equation point) (unit : ‖horizontal point‖ = 1)
    (nonzero : productGradient equation point ≠ 0) :
    Function.Surjective (fderiv ℝ (levelConstraints equation) point) := by
  let differential := fderiv ℝ equation point
  let ambient : Space 7 := WithLp.toLp 2 (first equation point)
  let radial := appendReal (horizontal point) 0
  let tangent := productGradient equation point
  have ambientRep : (InnerProductSpace.toDual ℝ (Space 7)).symm differential = ambient := by
    apply PiLp.ext
    intro index
    have he := InnerProductSpace.toDual_symm_apply (x := axis index) (y := differential)
    change _ = differential (axis index)
    rw [← he]
    simp [axis, EuclideanSpace.inner_single_right, -InnerProductSpace.toDual_symm_apply]
  have evalDiff (vel) : differential vel = ⟪ambient, vel⟫_ℝ := by
    rw [← ambientRep, InnerProductSpace.toDual_symm_apply]
  have radialUnit : ⟪radial, radial⟫_ℝ = 1 := by
    dsimp only [radial]
    rw [inner_radial, horizontal_radial, real_inner_self_eq_norm_sq, unit, one_pow]
  have ortho : ⟪radial, tangent⟫_ℝ = 0 := by
    change ⟪radial, ambient - ⟪ambient, radial⟫_ℝ • radial⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, radialUnit, mul_one, real_inner_comm radial ambient, sub_self]
  have tangentEval : differential tangent ≠ 0 := by
    have pair : ⟪tangent, tangent⟫_ℝ = ⟪ambient, tangent⟫_ℝ := by
      change ⟪ambient - ⟪ambient, radial⟫_ℝ • radial, tangent⟫_ℝ = _
      rw [inner_sub_left, real_inner_smul_left, ortho, mul_zero, sub_zero]
    rw [evalDiff, ← pair, real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr nonzero)
  have hd := (horizontalLinear.hasFDerivAt (x := point)).norm_sq.prodMk
    (smooth.differentiableAt (by simp)).hasFDerivAt
  have formula (vel) : fderiv ℝ (levelConstraints equation) point vel =
      (2 * ⟪radial, vel⟫_ℝ, differential vel) := by
    rw [show fderiv ℝ (levelConstraints equation) point = _ from hd.fderiv]
    apply Prod.ext
    · change (2 : ℕ) • ⟪horizontal point, horizontal vel⟫_ℝ = 2 * ⟪radial, vel⟫_ℝ
      rw [inner_radial, two_smul, two_mul]
    · rfl
  rintro ⟨radialValue, levelValue⟩
  let factor := (levelValue - (radialValue / 2) * differential radial) / differential tangent
  refine ⟨(radialValue / 2) • radial + factor • tangent, ?_⟩
  rw [formula, inner_add_right, real_inner_smul_right, real_inner_smul_right, ortho, radialUnit,
    map_add, map_smul, map_smul]
  apply Prod.ext
  · dsimp
    ring
  · change radialValue / 2 * differential radial + factor * differential tangent = levelValue
    dsimp [factor]
    field_simp [tangentEval] <;> ring

end Cartan.Cylinder
