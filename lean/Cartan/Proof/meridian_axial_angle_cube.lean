import Cartan.Spec.meridian_axial_angle_cube

noncomputable section

open Set Real
open Cartan.MeridianAngularCube

namespace Cartan.Proof

private def angle {dim : ℕ} (scale : ℝ) (coord : Vec (dim + 1)) : ℝ :=
  scale * coord 0

private def tail {dim : ℕ} (coord : Vec (dim + 1)) : Vec dim :=
  WithLp.toLp 2 (fun index => coord index.succ)

private def prepend {dim : ℕ} (head : ℝ) (rest : Vec dim) : Vec (dim + 1) :=
  WithLp.toLp 2 (Fin.cons head (fun index => rest index))

@[simp] private theorem tail_apply {dim : ℕ} (coord : Vec (dim + 1)) (index : Fin dim) :
    tail coord index = coord index.succ := rfl

@[simp] private theorem prepend_zero {dim : ℕ} (head : ℝ) (rest : Vec dim) :
    prepend head rest 0 = head := rfl

@[simp] private theorem prepend_succ {dim : ℕ} (head : ℝ) (rest : Vec dim) (index : Fin dim) :
    prepend head rest index.succ = rest index := rfl

private theorem angle_smooth {dim : ℕ} (scale : ℝ) :
    ContDiff ℝ 1 (angle (dim := dim) scale) :=
  contDiff_const.mul (contDiff_piLp_apply 2)

private theorem tail_smooth {dim : ℕ} : ContDiff ℝ 1 (tail (dim := dim)) :=
  (contDiff_piLp 2).2 fun _ => contDiff_piLp_apply 2

private theorem coordinate_deriv {dim codim : ℕ} {func : Vec dim → Vec codim}
    {coord velocity : Vec dim} (smooth : DifferentiableAt ℝ func coord) (index : Fin codim) :
    fderiv ℝ (fun point => func point index) coord velocity =
      fderiv ℝ func coord velocity index := by
  change fderiv ℝ ((fun vec : Vec codim => vec index) ∘ func) coord velocity = _
  rw [((PiLp.hasFDerivAt_apply 2 (func coord) index).comp coord smooth.hasFDerivAt).fderiv]
  rfl

private theorem angle_slope {dim : ℕ} (scale : ℝ) (coord velocity : Vec (dim + 1)) :
    fderiv ℝ (angle scale) coord velocity = scale * velocity 0 := by
  unfold angle
  rw [((PiLp.hasFDerivAt_apply 2 coord 0).const_mul scale).fderiv]
  rfl

private theorem tail_slope {dim : ℕ} (coord velocity : Vec (dim + 1)) :
    fderiv ℝ tail coord velocity = tail velocity := by
  apply PiLp.ext
  intro index
  rw [← coordinate_deriv (tail_smooth.differentiable (by decide) coord)]
  change fderiv ℝ (fun point : Vec (dim + 1) => point index.succ) coord velocity = _
  rw [(PiLp.hasFDerivAt_apply 2 coord index.succ).fderiv]
  rfl

private theorem unit_iff_sq {dim : ℕ} (direction : Vec dim) :
    ‖direction‖ = 1 ↔ ∑ index, direction index ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro condition <;> nlinarith [norm_nonneg direction]

private theorem vec_eq_of_head_tail {dim : ℕ} {first second : Vec (dim + 1)}
    (head_eq : first 0 = second 0) (tail_eq : tail first = tail second) : first = second := by
  apply PiLp.ext
  intro index
  exact Fin.cases head_eq (fun idx => congrArg (fun vec : Vec dim => vec idx) tail_eq) index

private def circle (coord : Vec 1) : Vec 2 :=
  WithLp.toLp 2 ![cos (angle (2 * π) coord), sin (angle (2 * π) coord)]

private theorem circle_smooth : ContDiff ℝ 1 circle := by
  apply (contDiff_piLp 2).2
  intro index
  fin_cases index
  · exact (angle_smooth _).cos
  · exact (angle_smooth _).sin

private theorem circle_covers (direction : Vec 2) (unit : ‖direction‖ = 1) :
    ∃ coord ∈ closedCube 1, circle coord = direction := by
  have squares := (unit_iff_sq direction).1 unit
  rw [Fin.sum_univ_two] at squares
  let theta := arccos (direction 0)
  have cosine : cos theta = direction 0 := cos_arccos (by nlinarith) (by nlinarith)
  have sine_nonneg : 0 ≤ sin theta := sin_nonneg_of_mem_Icc
    ⟨arccos_nonneg _, arccos_le_pi _⟩
  have sine_sq : sin theta ^ 2 = direction 1 ^ 2 := by
    linarith [sin_sq_add_cos_sq theta, congrArg (· ^ 2) cosine]
  suffices ∃ phi ∈ Icc 0 (2 * π), cos phi = direction 0 ∧ sin phi = direction 1 by
    obtain ⟨phi, bounds, hcos, hsin⟩ := this
    have scale_pos : 0 < 2 * π := by positivity
    let coord : Vec 1 := WithLp.toLp 2 (fun _ => phi / (2 * π))
    have coord_angle : angle (2 * π) coord = phi := by
      change 2 * π * (phi / (2 * π)) = phi
      field_simp
    refine ⟨coord, fun _ => ⟨div_nonneg bounds.1 scale_pos.le,
      div_le_one_of_le₀ bounds.2 scale_pos.le⟩, ?_⟩
    apply PiLp.ext
    intro index
    fin_cases index
    · exact (congrArg cos coord_angle).trans hcos
    · exact (congrArg sin coord_angle).trans hsin
  have lower := arccos_nonneg (direction 0)
  have upper := arccos_le_pi (direction 0)
  by_cases positive : 0 ≤ direction 1
  · exact ⟨theta, ⟨lower, by linarith [pi_pos]⟩, cosine,
      (sq_eq_sq₀ sine_nonneg positive).mp sine_sq⟩
  · have negative : sin theta = -direction 1 :=
      (sq_eq_sq₀ sine_nonneg (by linarith)).mp (by simpa using sine_sq)
    refine ⟨2 * π - theta, ⟨by linarith [pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [cos_sub, cos_two_pi, sin_two_pi]
      simpa using cosine
    · rw [sin_sub, sin_two_pi, cos_two_pi, negative]
      ring

private theorem circle_inj : InjOn circle (openCube 1) := by
  intro first first_open second second_open equal
  have cos_eq : cos (angle (2 * π) first) = cos (angle (2 * π) second) :=
    congrArg (fun vec : Vec 2 => vec 0) equal
  have sin_eq : sin (angle (2 * π) first) = sin (angle (2 * π) second) :=
    congrArg (fun vec : Vec 2 => vec 1) equal
  have diff_cos : cos (angle (2 * π) first - angle (2 * π) second) = 1 := by
    rw [cos_sub, cos_eq, sin_eq]
    nlinarith [sin_sq_add_cos_sq (angle (2 * π) second)]
  have bounds_first := first_open 0
  have bounds_second := second_open 0
  have lower : -(2 * π) < angle (2 * π) first - angle (2 * π) second := by
    unfold angle
    nlinarith [bounds_first.1, bounds_second.2, pi_pos,
      mul_pos pi_pos bounds_first.1, mul_pos pi_pos (sub_pos.mpr bounds_second.2)]
  have upper : angle (2 * π) first - angle (2 * π) second < 2 * π := by
    unfold angle
    nlinarith [bounds_second.1, bounds_first.2, pi_pos,
      mul_pos pi_pos bounds_second.1, mul_pos pi_pos (sub_pos.mpr bounds_first.2)]
  have diff_zero := (cos_eq_one_iff_of_lt_of_lt lower upper).mp diff_cos
  apply PiLp.ext
  intro index
  fin_cases index
  exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (sub_eq_zero.mp diff_zero)

private def circleChart : AxisChart 1 where
  axis := circle
  smooth := circle_smooth
  unit coord := (unit_iff_sq _).2 (by
    rw [Fin.sum_univ_two]
    exact cos_sq_add_sin_sq _)
  covers := circle_covers
  injOn := circle_inj
  rank coord _ := by
    apply (injective_iff_map_eq_zero (fderiv ℝ circle coord)).2
    intro velocity kernel
    have derivative (index : Fin 2) := coordinate_deriv
      (velocity := velocity) (circle_smooth.differentiable (by decide) coord) index
    have diff := (angle_smooth (dim := 0) (2 * π)).differentiable (by decide) coord
    have cos_zero := derivative 0
    have sin_zero := derivative 1
    rw [kernel] at cos_zero sin_zero
    change fderiv ℝ (fun point => cos (angle (2 * π) point)) coord velocity = 0 at cos_zero
    change fderiv ℝ (fun point => sin (angle (2 * π) point)) coord velocity = 0 at sin_zero
    rw [diff.hasFDerivAt.cos.fderiv, smul_apply, angle_slope] at cos_zero
    rw [diff.hasFDerivAt.sin.fderiv, smul_apply, angle_slope] at sin_zero
    simp only [smul_eq_mul] at cos_zero sin_zero
    have slope_zero : (2 * π) * velocity 0 = 0 := by
      by_contra nonzero
      have hsin := (mul_eq_zero.mp cos_zero).resolve_right nonzero
      have hcos := (mul_eq_zero.mp sin_zero).resolve_right nonzero
      have identity := sin_sq_add_cos_sq (angle (2 * π) coord)
      simp [neg_eq_zero.mp hsin, hcos] at identity
    apply PiLp.ext
    intro index
    fin_cases index
    exact (mul_eq_zero.mp slope_zero).resolve_left (by positivity)

private def extendAxis {dim : ℕ} (chart : AxisChart dim) (coord : Vec (dim + 1)) : Vec (dim + 2) :=
  prepend (cos (angle π coord)) (sin (angle π coord) • chart.axis (tail coord))

private theorem extend_smooth {dim : ℕ} (chart : AxisChart dim) : ContDiff ℝ 1 (extendAxis chart) := by
  apply (contDiff_piLp 2).2
  intro index
  refine Fin.cases ?_ (fun idx => ?_) index
  · exact (angle_smooth _).cos
  · exact (angle_smooth _).sin.mul ((contDiff_piLp 2).1 (chart.smooth.comp tail_smooth) idx)

private theorem angle_closed {dim : ℕ} {coord : Vec (dim + 1)} (bounds : coord ∈ closedCube (dim + 1)) :
    angle π coord ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le (bounds 0).1,
    by simpa [angle] using mul_le_mul_of_nonneg_left (bounds 0).2 pi_pos.le⟩

private theorem angle_sin_pos {dim : ℕ} {coord : Vec (dim + 1)} (bounds : coord ∈ openCube (dim + 1)) :
    0 < sin (angle π coord) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (bounds 0).1)
    (by simpa [angle] using mul_lt_mul_of_pos_left (bounds 0).2 pi_pos)

private theorem extend_covers {dim : ℕ} (chart : AxisChart dim) (direction : Vec (dim + 2))
    (unit : ‖direction‖ = 1) : ∃ coord ∈ closedCube (dim + 1), extendAxis chart coord = direction := by
  have squares := (unit_iff_sq direction).1 unit
  rw [Fin.sum_univ_succ] at squares
  change direction 0 ^ 2 + (∑ index, tail direction index ^ 2) = 1 at squares
  rw [← EuclideanSpace.real_norm_sq_eq] at squares
  let theta := arccos (direction 0)
  have cosine : cos theta = direction 0 := cos_arccos (by nlinarith) (by nlinarith)
  have bounds : theta ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have sine_norm : sin theta = ‖tail direction‖ := by
    apply (sq_eq_sq₀ (sin_nonneg_of_mem_Icc bounds) (norm_nonneg _)).mp
    linarith [sin_sq_add_cos_sq theta, congrArg (· ^ 2) cosine]
  suffices ∃ rest ∈ closedCube dim, sin theta • chart.axis rest = tail direction by
    obtain ⟨rest, rest_closed, tail_eq⟩ := this
    let coord := prepend (theta / π) rest
    have coord_angle : angle π coord = theta := by
      change π * (theta / π) = theta
      field_simp
    have coord_tail : tail coord = rest := by
      apply PiLp.ext
      intro index
      rfl
    have coord_closed : coord ∈ closedCube (dim + 1) := fun index =>
      Fin.cases ⟨div_nonneg bounds.1 pi_pos.le, div_le_one_of_le₀ bounds.2 pi_pos.le⟩
        (fun idx => rest_closed idx) index
    refine ⟨coord, coord_closed, ?_⟩
    · apply vec_eq_of_head_tail
      · simpa [extendAxis, coord_angle] using cosine
      · apply PiLp.ext
        intro index
        change (sin (angle π coord) • chart.axis (tail coord)) index = tail direction index
        rw [coord_angle, coord_tail, tail_eq]
  by_cases pole : sin theta = 0
  · refine ⟨0, fun index => by simp [PiLp.zero_apply], ?_⟩
    rw [pole, zero_smul, eq_comm, ← norm_eq_zero, ← sine_norm, pole]
  · let directionTail := (sin theta)⁻¹ • tail direction
    have normalized : ‖directionTail‖ = 1 := by
      dsimp [directionTail]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sin_nonneg_of_mem_Icc bounds), ← sine_norm,
        inv_mul_cancel₀ pole]
    obtain ⟨rest, rest_closed, equal⟩ := chart.covers directionTail normalized
    refine ⟨rest, rest_closed, ?_⟩
    rw [equal, smul_smul, mul_inv_cancel₀ pole, one_smul]

private def extendChart {dim : ℕ} (chart : AxisChart dim) : AxisChart (dim + 1) where
  axis := extendAxis chart
  smooth := extend_smooth chart
  unit coord := by
    apply (unit_iff_sq _).2
    rw [Fin.sum_univ_succ]
    change cos (angle π coord) ^ 2 +
      (∑ index, (sin (angle π coord) * chart.axis (tail coord) index) ^ 2) = 1
    simp_rw [mul_pow, ← Finset.mul_sum, (unit_iff_sq _).1 (chart.unit (tail coord)), mul_one]
    exact cos_sq_add_sin_sq _
  covers := extend_covers chart
  injOn := by
    intro first first_open second second_open equal
    have cos_eq : cos (angle π first) = cos (angle π second) :=
      congrArg (fun vec : Vec (dim + 2) => vec 0) equal
    have angle_eq := strictAntiOn_cos.injOn
      (angle_closed fun index => ⟨(first_open index).1.le, (first_open index).2.le⟩)
      (angle_closed fun index => ⟨(second_open index).1.le, (second_open index).2.le⟩) cos_eq
    apply vec_eq_of_head_tail (mul_left_cancel₀ pi_ne_zero angle_eq)
    apply chart.injOn (fun index => first_open index.succ) (fun index => second_open index.succ)
    apply PiLp.ext
    intro index
    have tail_eq := congrArg (fun vec : Vec (dim + 2) => vec index.succ) equal
    change sin (angle π first) * chart.axis (tail first) index =
      sin (angle π second) * chart.axis (tail second) index at tail_eq
    rw [← angle_eq] at tail_eq
    exact mul_left_cancel₀ (angle_sin_pos first_open).ne' tail_eq
  rank coord bounds := by
    apply (injective_iff_map_eq_zero (fderiv ℝ (extendAxis chart) coord)).2
    intro velocity kernel
    have derivative (index : Fin (dim + 2)) := coordinate_deriv
      (velocity := velocity) ((extend_smooth chart).differentiable (by decide) coord) index
    have angle_diff := (angle_smooth (dim := dim) π).differentiable (by decide) coord
    have head_zero := derivative 0
    rw [kernel] at head_zero
    change fderiv ℝ (fun point => cos (angle π point)) coord velocity = 0 at head_zero
    rw [angle_diff.hasFDerivAt.cos.fderiv, smul_apply, angle_slope] at head_zero
    have velocity_zero : velocity 0 = 0 := by
      apply (mul_eq_zero.mp ((mul_eq_zero.mp head_zero).resolve_left
        (neg_ne_zero.mpr (angle_sin_pos bounds).ne'))).resolve_left pi_ne_zero
    have tail_diff := tail_smooth.differentiable (by decide) coord
    have chart_diff := chart.smooth.differentiable (by decide) (tail coord)
    have rank_tail := chart.rank (tail coord) (fun index => bounds index.succ)
    have tail_zero : tail velocity = 0 := by
      apply rank_tail
      rw [map_zero]
      apply PiLp.ext
      intro index
      have tail_coordinate := derivative index.succ
      rw [kernel] at tail_coordinate
      change fderiv ℝ ((fun point => sin (angle π point)) *
        (((fun vec : Vec (dim + 1) => vec index) ∘ chart.axis) ∘ tail))
        coord velocity = 0 at tail_coordinate
      have axis_coord_diff := (PiLp.hasFDerivAt_apply 2 (chart.axis (tail coord)) index).comp
        (tail coord) chart_diff.hasFDerivAt
      rw [(angle_diff.hasFDerivAt.sin.mul (axis_coord_diff.comp coord tail_diff.hasFDerivAt)).fderiv]
        at tail_coordinate
      simp [angle_slope, velocity_zero, tail_slope, smul_eq_mul,
        (angle_sin_pos bounds).ne'] at tail_coordinate
      simpa [PiLp.zero_apply] using tail_coordinate
    apply vec_eq_of_head_tail velocity_zero
    exact tail_zero

theorem meridian_axial_angle_cube : Cartan.Spec.meridian_axial_angle_cube := by
  intro dim allowed
  let chartThree := extendChart (extendChart circleChart)
  rcases allowed with rfl | rfl
  · exact ⟨chartThree⟩
  · exact ⟨extendChart (extendChart chartThree)⟩

end Cartan.Proof
