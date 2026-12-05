import Cartan.Spec.buffered_meridian_signed_axial_slope

noncomputable section

namespace Cartan.Proof

open Set Filter
open scoped Topology

theorem buffered_meridian_signed_axial_slope : Cartan.Spec.buffered_meridian_signed_axial_slope := by
  intro sectionMap descent site site_mem smooth
  rcases site_mem with ⟨⟨beta_pos, beta_le⟩, label_mem⟩
  let axial : ℝ → ℝ := fun beta => sectionMap beta site.2 2
  let radius : ℝ → ℝ := fun beta => Real.sin beta ^ 2
  let square : ℝ → ℝ := fun radial => axial (Real.arcsin (Real.sqrt radial)) ^ 2
  let cap := Real.pi / 2
  have cap_pos : 0 < cap := by dsimp [cap]; positivity
  have axial_diff : HasDerivAt axial (deriv axial site.1) site.1 := by
    apply DifferentiableAt.hasDerivAt
    have line : DifferentiableAt ℝ (fun beta : ℝ => (beta, site.2)) site.1 :=
      differentiableAt_id.prodMk (differentiableAt_const site.2)
    have section_diff : DifferentiableAt ℝ (Function.uncurry sectionMap) (site.1, site.2) :=
      smooth.differentiableAt (by decide)
    have slice_diff : DifferentiableAt ℝ (fun beta => sectionMap beta site.2) site.1 :=
      (section_diff.comp site.1 line : DifferentiableAt ℝ
        (Function.uncurry sectionMap ∘ fun beta : ℝ => (beta, site.2)) site.1)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt.comp site.1
      slice_diff
  obtain ⟨_, cap_zero, axial_positive, square_negative⟩ := descent site.2 label_mem
  change axial (Real.arcsin (Real.sqrt 1)) = 0 at cap_zero
  have axial_cap : axial cap = 0 := by simpa [cap] using cap_zero
  have square_cap : square 1 = 0 := by
    simp only [square, Real.sqrt_one, Real.arcsin_one]
    change axial cap ^ 2 = 0
    simp [axial_cap]
  change ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin square (Icc 0 1) radial < 0 at square_negative
  have square_diff {radial : ℝ} (mem : radial ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt square (derivWithin square (Icc 0 1) radial) (Icc 0 1) radial := by
    apply DifferentiableWithinAt.hasDerivWithinAt
    by_contra missing
    exact (ne_of_lt (square_negative radial mem))
      (derivWithin_zero_of_not_differentiableWithinAt missing)
  have undo_radius {beta : ℝ} (pos : 0 < beta) (le_cap : beta ≤ cap) :
      Real.arcsin (Real.sqrt (radius beta)) = beta := by
    rw [show radius beta = Real.sin beta ^ 2 from rfl,
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi pos.le (by dsimp [cap] at le_cap; linarith))]
    exact Real.arcsin_sin (by dsimp [cap] at cap_pos; linarith) le_cap
  have radius_mem {beta : ℝ} (mem : beta ∈ Ioo 0 cap) : radius beta ∈ Ioo (0 : ℝ) 1 := by
    have sin_pos := Real.sin_pos_of_pos_of_lt_pi mem.1 (by dsimp [cap] at mem; linarith [mem.2, Real.pi_pos])
    have cos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [mem.1], mem.2⟩
    exact ⟨pow_pos sin_pos _, by dsimp [radius]; nlinarith [Real.sin_sq_add_cos_sq beta, sq_pos_of_pos cos_pos]⟩
  have axial_pos {beta : ℝ} (mem : beta ∈ Ioo 0 cap) : 0 < axial beta := by
    have positive := axial_positive (radius beta) (radius_mem mem)
    change 0 < axial (Real.arcsin (Real.sqrt (radius beta))) at positive
    rwa [undo_radius mem.1 mem.2.le] at positive
  have square_eq {beta : ℝ} (pos : 0 < beta) (le_cap : beta ≤ cap) :
      square (radius beta) = axial beta ^ 2 := by simp only [square, undo_radius pos le_cap]
  change deriv axial site.1 < 0
  rcases lt_or_eq_of_le beta_le with interior | endpoint
  · have mem : site.1 ∈ Ioo 0 cap := ⟨beta_pos, interior⟩
    have radial_mem := radius_mem mem
    have radial_diff := (Real.hasDerivAt_sin site.1).pow 2
    have transformed := ((square_diff (Ioo_subset_Icc_self radial_mem)).hasDerivAt
      (Icc_mem_nhds radial_mem.1 radial_mem.2)).comp site.1 radial_diff
    have equal_near : (fun beta => axial beta ^ 2) =ᶠ[𝓝 site.1] square ∘ radius := by
      filter_upwards [Ioo_mem_nhds beta_pos interior] with beta inside
      exact (square_eq inside.1 inside.2.le).symm
    have derivatives := (axial_diff.pow 2).unique (transformed.congr_of_eventuallyEq equal_near)
    have sin_pos := Real.sin_pos_of_pos_of_lt_pi beta_pos (by linarith [Real.pi_pos])
    have cos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith, interior⟩
    norm_num at derivatives
    have scale_pos : 0 < (2 : ℝ) * Real.sin site.1 * Real.cos site.1 := by positivity
    have rhs_neg := mul_neg_of_neg_of_pos (square_negative _ (Ioo_subset_Icc_self radial_mem)) scale_pos
    rw [← derivatives] at rhs_neg
    have positive := axial_pos mem
    exact neg_of_mul_neg_right rhs_neg (by positivity : 0 ≤ (2 : ℝ) * axial site.1)
  · change site.1 = cap at endpoint
    rw [endpoint] at axial_diff ⊢
    let left := 𝓝[Ioo 0 cap] cap
    have : NeBot left := by dsimp [left]; rw [nhdsWithin_Ioo_eq_nhdsLT cap_pos]; infer_instance
    have cap_out : cap ∉ Ioo 0 cap := fun mem => lt_irrefl _ mem.2
    have axial_limit : Tendsto (slope axial cap) left (𝓝 (deriv axial cap)) :=
      (hasDerivWithinAt_iff_tendsto_slope' cap_out).mp axial_diff.hasDerivWithinAt
    have cos_limit : Tendsto (slope Real.cos cap) left (𝓝 (-1 : ℝ)) := by
      apply (hasDerivWithinAt_iff_tendsto_slope' cap_out).mp
      simpa [cap] using (Real.hasDerivAt_cos cap).hasDerivWithinAt (s := Ioo 0 cap)
    have radius_cap : radius cap = 1 := by simp [radius, cap]
    have approach : Tendsto radius left (𝓝[Ioo (0 : ℝ) 1] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [← radius_cap]
        exact (Real.continuous_sin.pow 2).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin (a := cap) (s := Ioo 0 cap)] with beta mem
        exact radius_mem mem
    have square_limit : Tendsto (slope square 1 ∘ radius) left
        (𝓝 (derivWithin square (Icc 0 1) 1)) :=
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Ioo 0 1)).mp
        ((square_diff (by simp : (1 : ℝ) ∈ Icc 0 1)).mono Ioo_subset_Icc_self)).comp approach
    have slope_identity : (fun beta => (slope axial cap beta) ^ 2) =ᶠ[left]
        fun beta => -(slope square 1 (radius beta)) * (slope Real.cos cap beta) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin (a := cap) (s := Ioo 0 cap)] with beta mem
      have rad_ne : radius beta - 1 ≠ 0 := sub_ne_zero.mpr (radius_mem mem).2.ne
      have beta_ne : beta - cap ≠ 0 := sub_ne_zero.mpr mem.2.ne
      have trig : radius beta - 1 = -(Real.cos beta ^ 2) := by
        dsimp [radius]
        linarith [Real.sin_sq_add_cos_sq beta]
      simp only [slope_def_field, axial_cap, square_cap, show Real.cos cap = 0 by simp [cap],
        sub_zero, square_eq mem.1 mem.2.le, div_pow]
      field_simp [rad_ne, beta_ne]
      rw [trig]
      ring
    have squares := tendsto_nhds_unique (axial_limit.pow 2)
      (((square_limit.neg).mul (cos_limit.pow 2)).congr' slope_identity.symm)
    have nonpos : deriv axial cap ≤ 0 := by
      apply le_of_tendsto axial_limit
      filter_upwards [self_mem_nhdsWithin (a := cap) (s := Ioo 0 cap)] with beta mem
      rw [slope_def_field, axial_cap, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (axial_pos mem).le (sub_nonpos.mpr mem.2.le)
    have negative := square_negative 1 (by simp)
    apply lt_of_le_of_ne nonpos
    intro zero
    rw [zero] at squares
    norm_num at squares
    linarith

end Cartan.Proof
