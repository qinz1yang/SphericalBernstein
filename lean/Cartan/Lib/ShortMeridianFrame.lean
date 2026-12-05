import Cartan.Defs

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace Cartan.ShortMeridianFrame

private theorem inner_dot (first second : Vec 3) :
    ⟪first, second⟫_ℝ = first.ofLp ⬝ᵥ second.ofLp := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem normal_orthogonal (point velocity : Vec 3) :
    ⟪direction (crossVec point velocity), direction velocity⟫_ℝ = 0 := by
  simp only [direction, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm velocity (crossVec point velocity), inner_dot]
  simp [crossVec, dot_cross_self]

theorem direction_norm_le (value : Vec 3) : ‖direction value‖ ≤ 1 := by
  by_cases hv : value = 0
  · simp [hv, direction]
  · exact (NormedSpace.norm_normalize_eq_one_iff.mpr hv).le

private theorem cross_unit (point tangent : Vec 3) (hp : ‖point‖ = 1)
    (ht : ‖tangent‖ = 1) (ho : ⟪point, tangent⟫_ℝ = 0) :
    ‖crossVec point tangent‖ = 1 := by
  have hp' := real_inner_self_eq_norm_sq point
  have ht' := real_inner_self_eq_norm_sq tangent
  have hn := real_inner_self_eq_norm_sq (crossVec point tangent)
  rw [hp, one_pow, inner_dot] at hp'
  rw [ht, one_pow, inner_dot] at ht'
  rw [inner_dot] at ho
  rw [inner_dot] at hn
  simp only [crossVec, WithLp.ofLp_toLp, cross_dot_cross, hp', ht', ho, one_mul,
    zero_mul, sub_zero] at hn
  change 1 = ‖crossVec point tangent‖ ^ 2 at hn
  nlinarith [norm_nonneg (crossVec point tangent)]

private theorem gram_identity (point tangent vector : Vec 3) :
    ⟪crossVec point tangent, vector⟫_ℝ ^ 2 =
      (⟪point, point⟫_ℝ * ⟪tangent, tangent⟫_ℝ - ⟪point, tangent⟫_ℝ ^ 2) * ⟪vector, vector⟫_ℝ -
      ⟪tangent, tangent⟫_ℝ * ⟪point, vector⟫_ℝ ^ 2 -
      ⟪point, point⟫_ℝ * ⟪tangent, vector⟫_ℝ ^ 2 +
      2 * ⟪point, tangent⟫_ℝ * ⟪point, vector⟫_ℝ * ⟪tangent, vector⟫_ℝ := by
  simp only [inner_dot, crossVec, cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

private theorem split_norm (point tangent vector : Vec 3) (hp : ‖point‖ = 1)
    (ht : ‖tangent‖ = 1) (ho : ⟪point, tangent⟫_ℝ = 0) :
    ‖vector‖ ^ 2 = ⟪point, vector⟫_ℝ ^ 2 + ⟪tangent, vector⟫_ℝ ^ 2 +
      ⟪crossVec point tangent, vector⟫_ℝ ^ 2 := by
  rw [gram_identity, ho]
  simp only [real_inner_self_eq_norm_sq, hp, ht, one_pow]
  ring

private theorem perpendicular_deriv {curve : ℝ → Vec 3} {label : ℝ}
    (hd : DifferentiableAt ℝ curve label) (hu : ∀ᶠ z in 𝓝 label, ‖curve z‖ = 1) :
    ⟪curve label, deriv curve label⟫_ℝ = 0 := by
  have he : (fun z => ⟪curve z, curve z⟫_ℝ) =ᶠ[𝓝 label] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with z hz
    simp [hz]
  have hh := (hd.hasDerivAt.inner ℝ hd.hasDerivAt).deriv
  rw [he.deriv_eq, deriv_const] at hh
  linarith [real_inner_comm (curve label) (deriv curve label)]

theorem tangent_bound {domain : Set ℝ} (hdomain : IsOpen domain) {curve : ℝ → Vec 3}
    (hs : ∀ z ∈ domain, ContDiffAt ℝ 2 curve z) (hu : ∀ z ∈ domain, ‖curve z‖ = 1)
    (hreg : ∀ z ∈ domain, deriv curve z ≠ 0) {label : ℝ} (hl : label ∈ domain)
    (hcurv : (⟪deriv (deriv curve) label, direction (crossVec (curve label) (deriv curve label))⟫_ℝ /
      ‖deriv curve label‖ ^ 2) ^ 2 ≤ 25) :
    ‖deriv (fun z => direction (deriv curve z)) label‖ ≤ 6 * ‖deriv curve label‖ := by
  let velocity := deriv curve
  let tangent := fun z => direction (velocity z)
  let speed := fun z => ‖velocity z‖
  let normal := crossVec (curve label) (tangent label)
  have hvel : DifferentiableAt ℝ velocity label :=
    ((hs label hl).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsp : 0 < speed label := norm_pos_iff.mpr (hreg label hl)
  have hsd : DifferentiableAt ℝ speed label := hvel.norm ℝ (hreg label hl)
  have htd : DifferentiableAt ℝ tangent label := (hsd.inv hsp.ne').smul hvel
  have htunit : ∀ z ∈ domain, ‖tangent z‖ = 1 := fun z hz =>
    NormedSpace.norm_normalize_eq_one_iff.mpr (hreg z hz)
  have horth : ∀ z ∈ domain, ⟪curve z, tangent z⟫_ℝ = 0 := by
    intro z hz
    have hperp := perpendicular_deriv ((hs z hz).differentiableAt (by norm_num))
      (Filter.eventually_of_mem (hdomain.mem_nhds hz) hu)
    simp [tangent, velocity, direction, real_inner_smul_right, hperp]
  have hprod : ∀ z, speed z • tangent z = velocity z := fun z =>
    NormedSpace.norm_smul_normalize (velocity z)
  have hnorm := cross_unit _ _ (hu label hl) (htunit label hl) (horth label hl)
  have heq : direction (crossVec (curve label) (velocity label)) = normal := by
    rw [← hprod label]
    have hcross : crossVec (curve label) (speed label • tangent label) = speed label • normal := by
      ext idx
      change crossProduct _ (speed label • (tangent label).ofLp) idx = _
      rw [map_smul]
      rfl
    rw [hcross]
    change NormedSpace.normalize (speed label • normal) = normal
    rw [NormedSpace.normalize_smul_of_pos hsp, NormedSpace.normalize_eq_self_of_norm_eq_one hnorm]
  change (⟪deriv velocity label, direction (crossVec (curve label) (velocity label))⟫_ℝ /
    speed label ^ 2) ^ 2 ≤ 25 at hcurv
  rw [heq] at hcurv
  have htder := perpendicular_deriv htd
    (Filter.eventually_of_mem (hdomain.mem_nhds hl) htunit)
  have hradial : ⟪curve label, deriv tangent label⟫_ℝ = -(speed label) := by
    have he : (fun z => ⟪curve z, tangent z⟫_ℝ) =ᶠ[𝓝 label] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hdomain.mem_nhds hl) horth
    have hh := (((hs label hl).differentiableAt (by norm_num)).hasDerivAt.inner ℝ htd.hasDerivAt).deriv
    rw [he.deriv_eq, deriv_const] at hh
    change 0 = _ + ⟪velocity label, tangent label⟫_ℝ at hh
    rw [← hprod label, real_inner_smul_left, real_inner_self_eq_norm_sq, htunit label hl] at hh
    linarith
  have hnormal : ⟪deriv velocity label, normal⟫_ℝ = speed label * ⟪normal, deriv tangent label⟫_ℝ := by
    have hh := (hsd.hasDerivAt.smul htd.hasDerivAt).deriv
    change deriv (fun z => speed z • tangent z) label = _ at hh
    rw [show (fun z => speed z • tangent z) = velocity from funext hprod] at hh
    have hzero : ⟪normal, tangent label⟫_ℝ = 0 := by
      rw [← heq]
      exact normal_orthogonal _ _
    rw [real_inner_comm, hh]
    simp [inner_add_right, real_inner_smul_right, hzero]
  rw [hnormal, show speed label * ⟪normal, deriv tangent label⟫_ℝ / speed label ^ 2 =
    ⟪normal, deriv tangent label⟫_ℝ / speed label by field_simp [hsp.ne'], div_pow] at hcurv
  have hsquare : ⟪normal, deriv tangent label⟫_ℝ ^ 2 ≤ 25 * speed label ^ 2 := by
    exact (div_le_iff₀ (sq_pos_of_pos hsp)).mp hcurv
  have hsplit := split_norm _ _ (deriv tangent label) (hu label hl) (htunit label hl) (horth label hl)
  change _ = _ + _ + ⟪normal, deriv tangent label⟫_ℝ ^ 2 at hsplit
  rw [htder, hradial] at hsplit
  change ‖deriv tangent label‖ ≤ 6 * speed label
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 6 * speed label)).mp
  nlinarith only [hsplit, hsquare, sq_nonneg (speed label)]

end Cartan.ShortMeridianFrame
