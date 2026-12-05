import Cartan.Lib.EquatorStereographicPatches
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.EquatorLatitudeArea

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude

theorem regular_equator (dim : ℕ) : Regular (dim + 4) (inSpace (equator dim)) := by
  intro point hp
  let horizontal : sphere (0 : Vec (dim + 5)) 1 :=
    ⟨front point, mem_sphere_zero_iff_norm.mpr (norm_front hp)⟩
  obtain ⟨patch, _, hpatch, _⟩ := stereographic_patch horizontal
  exact ⟨patch, (lift_front hp) ▸ hpatch⟩

theorem compact_chart_neighborhood {dim amb : ℕ} {surface : Set (Vec amb)}
    {point : Vec amb} {patch : Patch dim amb} (hp : patch.At surface point) :
    ∃ domain center radius, ParametrizesOn surface patch.chart domain ∧
      closedBall center radius ⊆ domain ∧
      patch.chart '' closedBall center radius ∈ 𝓝[surface] point := by
  obtain ⟨heq, domain, hb, hparam⟩ := hp
  have hparam' := hparam
  obtain ⟨hopen, _, _, hemb, hood, hhood, himage⟩ := hparam'
  obtain ⟨radius, hpos, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hb)
  let small := ball patch.base (radius / 2)
  have hsmall : small ⊆ domain := (ball_subset_ball (by linarith)).trans hsub
  obtain ⟨zone, hzone, him⟩ := hemb.isInducing.image_eq_isOpen_inter_range
    (isOpen_ball.preimage continuous_subtype_val : IsOpen ((Subtype.val : domain → Vec dim) ⁻¹' small))
  have hrange : range (fun site : domain => patch.chart site.val) = patch.chart '' domain := by
    ext; simp
  have hlocal : patch.chart '' small = zone ∩ (surface ∩ hood) := by
    rw [← himage, ← hrange, ← him]
    ext value; constructor
    · rintro ⟨site, hs, rfl⟩; exact ⟨⟨site, hsmall hs⟩, hs, rfl⟩
    · rintro ⟨site, hs, rfl⟩; exact ⟨site.val, hs, rfl⟩
  have hpoint : point ∈ zone ∩ (surface ∩ hood) := hlocal ▸ ⟨patch.base, mem_ball_self (by linarith), heq⟩
  refine ⟨domain, patch.base, radius / 2, hparam, (closedBall_subset_ball (by linarith)).trans hsub, ?_⟩
  apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hzone.mem_nhds hpoint.1))
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hhood.mem_nhds hpoint.2.2))))
  rw [← hlocal]
  exact image_mono ball_subset_closedBall

theorem finite_regular_compact_mass {dim amb : ℕ} {surface : Set (Vec amb)}
    (hcompact : IsCompact surface) (hregular : Regular dim surface) :
    μH[(dim : ℝ)] surface < ⊤ := by
  apply hcompact.induction_on (p := fun piece => μH[(dim : ℝ)] piece < ⊤)
  · simp
  · exact fun _ _ hsub hfin => lt_of_le_of_lt (measure_mono hsub) hfin
  · exact fun _ _ hleft hright => lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hleft, hright⟩)
  intro point hp
  obtain ⟨patch, hpatch⟩ := hregular point hp
  obtain ⟨domain, center, radius, hparam, hsub, hnhds⟩ := compact_chart_neighborhood hpatch
  obtain ⟨bound, hbound⟩ := (hparam.2.1.mono hsub).exists_lipschitzOnWith (by simp)
    (convex_closedBall center radius) (isCompact_closedBall center radius)
  refine ⟨_, hnhds, lt_of_le_of_lt (hbound.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ dim)) ?_⟩
  have finiteBall : μH[(dim : ℝ)] (closedBall center radius) < ⊤ := by
    rw [show (μH[(dim : ℝ)] : Measure (Vec dim)) = PatchHausdorffArea.normalization dim • volume from
      Measure.isAddLeftInvariant_eq_smul _ _]
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (isCompact_closedBall center radius).measure_lt_top
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) finiteBall

theorem area_inSpace {dim : ℕ} (surface : Set (Sphere (dim + 5))) :
    area surface = μH[(dim : ℝ) + 4] (inSpace surface) :=
  (isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity)) surface).symm

theorem equator_area_finite (dim : ℕ) : area (equator dim) < ⊤ := by
  rw [area_inSpace]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    finite_regular_compact_mass (compact_base dim) (regular_equator dim)

end Cartan.EquatorLatitudeArea
