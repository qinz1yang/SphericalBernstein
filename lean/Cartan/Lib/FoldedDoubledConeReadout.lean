import Cartan.Lib.FoldedDoubledRayCone
import Cartan.Lib.FoldedSlabChartRayLaws

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedDoubledConeReadout

open AngularCylinder FoldedDoubledRayAtlas FoldedDoubledRayCone

private theorem norm_direction {size : ℕ} {input : Vec size} (nonzero : input ≠ 0) :
    ‖direction input‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nonzero

private theorem unit_site (time : ℝ) {input : Vec 5} (unit : ‖input‖ = 1) {amplitude : ℝ}
    (small : |amplitude| < 1 / 2 ^ 22) : (time, input, amplitude) ∈ domain :=
  ⟨mem_univ _, norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero), abs_lt.mp small⟩

private theorem cone_at_unit (ray : RayMap) (time : ℝ) {input : Vec 5} (unit : ‖input‖ = 1)
    (amplitude : ℝ) : cone ray (time, input, amplitude) = (time, ray (time, input, amplitude)) := by
  simp [cone, spatial, direction, unit]

private theorem cone_norm {ray : RayMap} (units : OnUnitRays ray (fun point _ => ‖point.2‖ = 1))
    {site : Source} (inside : site ∈ domain) : ‖(cone ray site).2‖ = ‖site.2.1‖ := by
  have unit := units site.1 (direction site.2.1) (norm_direction inside.2.1) site.2.2
    (abs_lt.mpr inside.2.2)
  change ‖‖site.2.1‖ • ray (site.1, direction site.2.1, site.2.2)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), unit, mul_one]

theorem coordinates_of_inverse {ray : RayMap} (units : OnUnitRays ray (fun point _ => ‖point.2‖ = 1))
    (even : ∀ time input amplitude, ray (-time, input, amplitude) = ray (time, input, amplitude))
    {read : Point 6 → Source} (opened : IsOpen (cone ray '' domain)) (left : LeftInvOn read (cone ray) domain)
    (smooth : ContDiffOn ℝ ∞ read (cone ray '' domain))
    (gradientLaw : ∀ field : Point 6 → ℝ,
      OnUnitRays ray (fun point amplitude => ContDiffAt ℝ ∞ field point ∧ field point = amplitude) →
      OnUnitRays ray (fun point _ => ‖(grad field point).2‖ = 1)) : Nonempty (Coordinates ray) := by
  let tube := cone ray '' domain
  let distance := fun point => (read point).2.2
  let foot : Point 6 → Point 5 := fun point => (point.1, direction (read point).2.1)
  have readMem (point : Point 6) (inside : point ∈ tube) : read point ∈ domain := by
    obtain ⟨site, member, rfl⟩ := inside
    rwa [left member]
  have readUnit (time : ℝ) (input : Vec 5) (unit : ‖input‖ = 1) (amplitude : ℝ)
      (small : |amplitude| < 1 / 2 ^ 22) :
      (time, ray (time, input, amplitude)) ∈ tube ∧
        read (time, ray (time, input, amplitude)) = (time, input, amplitude) := by
    rw [← cone_at_unit ray time unit amplitude]
    exact ⟨mem_image_of_mem _ (unit_site time unit small), left (unit_site time unit small)⟩
  have distanceSmooth : ContDiffOn ℝ ∞ distance tube := smooth.snd.snd
  have onRay := gradientLaw distance (by
    intro time input unit amplitude small
    obtain ⟨member, value⟩ := readUnit time input unit amplitude small
    exact ⟨distanceSmooth.contDiffAt (opened.mem_nhds member), congrArg (fun site : Source => site.2.2) value⟩)
  refine ⟨{ tube := tube, tube_open := opened, distance := distance, foot := foot,
            smooth_distance := distanceSmooth, smooth_foot := ?_, foot_mem := ?_, angular_unit := ?_,
            normalize := ?_, reflect := ?_, reads := ?_, covers := ?_ }⟩
  · intro point member
    have regular := (smooth.contDiffAt (opened.mem_nhds member)).snd.fst
    exact (contDiffAt_fst.prodMk (FoldedRoundSectionRegularity.direction_smooth regular
      (readMem point member).2.1)).contDiffWithinAt
  · intro point member
    exact norm_ne_zero_iff.mp ((norm_direction (readMem point member).2.1).trans_ne one_ne_zero)
  · rintro _ ⟨⟨time, input, amplitude⟩, member, rfl⟩ unit
    have inputUnit := (cone_norm units member).symm.trans unit
    rw [cone_at_unit ray time inputUnit amplitude]
    exact onRay time input inputUnit amplitude (abs_lt.mpr member.2.2)
  · rintro _ ⟨site, member, rfl⟩
    have radius := cone_norm units member
    have nonzero := norm_ne_zero_iff.mpr member.2.1
    have normalized : direction (cone ray site).2 = ray (site.1, direction site.2.1, site.2.2) := by
      change ‖(cone ray site).2‖⁻¹ • (‖site.2.1‖ • _) = _
      rw [radius, inv_smul_smul₀ nonzero]
    refine ⟨norm_ne_zero_iff.mp (radius.trans_ne nonzero), ?_⟩
    rw [normalized]
    exact (readUnit site.1 _ (norm_direction member.2.1) site.2.2 (abs_lt.mpr member.2.2)).1
  · rintro _ ⟨⟨time, input, amplitude⟩, member, rfl⟩
    have other : (-time, input, amplitude) ∈ domain := ⟨mem_univ _, member.2⟩
    have reflected : reflectTime (cone ray (time, input, amplitude)) = cone ray (-time, input, amplitude) := by
      simp [reflectTime, cone, spatial, even]
    rw [reflected]
    refine ⟨mem_image_of_mem _ other, ?_, ?_⟩
    · simp only [distance, left member, left other]
    · simp only [foot, left member, left other]
      rfl
  · intro time label valid rotation amplitude small
    let input := sourceDirection rotation label
    have unit : ‖input‖ = 1 := FoldedSlabChartRayLaws.direction_norm label rotation
    obtain ⟨member, value⟩ := readUnit time input unit amplitude small
    refine ⟨member, units time input unit amplitude small, congrArg (fun site : Source => site.2.2) value, ?_⟩
    change (time, direction (read (time, ray (time, input, amplitude))).2.1) = (time, input)
    simp [value, direction, unit]
  · rintro _ ⟨⟨time, input, amplitude⟩, member, rfl⟩ unit
    have inputUnit := (cone_norm units member).symm.trans unit
    obtain ⟨label, valid, rotation, chosen⟩ := FoldedSlabChartRayLaws.direction_presentation inputUnit
    refine ⟨label, valid, rotation, amplitude, abs_lt.mpr member.2.2, ?_⟩
    rw [cone_at_unit ray time inputUnit amplitude]
    exact congrArg (fun matrix => ray (time, matrix, amplitude)) chosen

end Cartan.FoldedDoubledConeReadout
