import Cartan.Lib.PhysicalMeridianCoordinatePaths

noncomputable section

open Set Real Metric
open scoped InnerProductSpace

namespace Cartan.PhysicalBaseIntrinsicTravel

open CompactCarrierTravelTime UnitSpeedChordComparison PhysicalOrderedPairReduction PhysicalSectionDistanceSupport
open PhysicalTubeTransfer PhysicalBaseMeridianRestriction PhysicalBaseMeridianForms PhysicalMeridianCoordinatePaths

abbrev position (center : PhysicalCenter) (pair : ℝ × ℝ) := (frameAt center pair).1

def orderedImage (center : PhysicalCenter) := position center '' domain

def distance (carrier : Set (Vec 4)) (center : PhysicalCenter) (left right : ℝ × ℝ) :=
  travelTime carrier (position center left) (position center right)

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

theorem compact_image (frame : BaseFrame dim center base normal) : IsCompact (orderedImage center) := by
  obtain ⟨extension, _, smooth, _, agrees⟩ := section_extension frame
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  exact smooth.continuous.continuousOn.congr fun pair inside => (congrArg Prod.fst (agrees pair inside)).symm

theorem trip_between (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {carrier : Set (Vec 4)} (contained : orderedImage center ⊆ carrier) {left right : ℝ × ℝ}
    (hl : left ∈ domain) (hr : right ∈ domain) : Trip carrier (position center left) (position center right) (7 * routeLength left right) := by
  obtain ⟨extension, _, smooth, _, realized⟩ := section_extension frame
  have agrees : EqOn extension (points center).uncurry domain := fun pair inside => congrArg Prod.fst (realized pair inside)
  have includes : MapsTo extension domain carrier := fun pair inside =>
    contained ⟨pair, inside, (agrees inside).symm⟩
  change Trip carrier ((points center).uncurry left) ((points center).uncurry right) _
  rw [← agrees hl, ← agrees hr]
  exact route_trip bounds smooth agrees includes hl hr

theorem distance_le (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {carrier : Set (Vec 4)} (contained : orderedImage center ⊆ carrier) {left right : ℝ × ℝ}
    (hl : left ∈ domain) (hr : right ∈ domain) :
    distance carrier center left right ≤ 7 * (Real.pi / 2 * ‖source left - source right‖) :=
  (travel_le (trip_between bounds frame contained hl hr)).trans (by gcongr; exact route_le_chord hl hr)

theorem attained (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {carrier : Set (Vec 4)} (compact : IsCompact carrier) (contained : orderedImage center ⊆ carrier)
    {left right : ℝ × ℝ} (hl : left ∈ domain) (hr : right ∈ domain) :
    Trip carrier (position center left) (position center right) (distance carrier center left right) :=
  travel_attained compact ⟨_, trip_between bounds frame contained hl hr⟩

theorem distance_continuous (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {carrier : Set (Vec 4)} (contained : orderedImage center ⊆ carrier) {anchor : ℝ × ℝ} (ha : anchor ∈ domain) :
    ContinuousOn (distance carrier center anchor) domain := by
  have triangle {left middle right : ℝ × ℝ} (hl : left ∈ domain) (hm : middle ∈ domain) (hr : right ∈ domain) :
      distance carrier center left right ≤ distance carrier center left middle + distance carrier center middle right :=
    travel_triangle ⟨_, trip_between bounds frame contained hl hm⟩ ⟨_, trip_between bounds frame contained hm hr⟩
  have control {left right : ℝ × ℝ} (hl : left ∈ domain) (hr : right ∈ domain) :
      |distance carrier center anchor left - distance carrier center anchor right| ≤
        7 * (Real.pi / 2 * ‖source left - source right‖) := by
    have forward := triangle ha hl hr
    have reverse := triangle ha hr hl
    have bound := distance_le bounds frame contained hl hr
    have commute : distance carrier center right left = distance carrier center left right := travel_comm ..
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sc : Continuous source := by
    apply (show ContDiff ℝ 1 source from ?_).continuous
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> simp [source, sourceSection] <;> fun_prop
  intro pair inside
  apply Metric.continuousWithinAt_iff.mpr
  intro eps heps
  have pos : 0 < 7 * (Real.pi / 2) := by positivity
  obtain ⟨radius, hr, small⟩ := (Metric.continuousAt_iff.mp (sc.continuousAt (x := pair))) _ (div_pos heps pos)
  refine ⟨radius, hr, fun _ harg hdist => ?_⟩
  rw [Real.dist_eq]
  apply (control harg inside).trans_lt
  have rate := (lt_div_iff₀ pos).mp (small hdist)
  rw [dist_eq_norm] at rate
  linarith only [rate]

theorem ordered_of_regular_minimizers (bounds : baseBounds dim center) (check : baseChord dim center)
    (frame : BaseFrame dim center base normal) {carrier : Set (Vec 4)} (contained : orderedImage center ⊆ carrier)
    (regular : ∀ left ∈ domain, ∀ right ∈ domain, position center right - position center left ≠ 0 →
      ∃ curve velocity accel : ℝ → Vec 4, Arc curve velocity accel (distance carrier center left right) (acceleration dim) ∧
        curve 0 = position center left ∧ curve (distance carrier center left right) = position center right ∧
        ⟪(frameAt center left).2, velocity 0⟫_ℝ = 0) : OrderedSupport center := by
  apply ordered_from_distances frame check (dist := distance carrier center)
  refine ⟨fun pair hp => travel_self (contained ⟨pair, hp, rfl⟩), fun _ ha => distance_continuous bounds frame contained ha,
    fun _ hl _ hr => distance_le bounds frame contained hl hr, ?_⟩
  intro left hl right hr different
  have nonzero : 0 < dist (position center left) (position center right) := dist_pos.mpr (sub_ne_zero.mp different).symm
  exact ⟨nonzero.trans_le (travel_ge_dist ⟨_, trip_between bounds frame contained hl hr⟩), regular left hl right hr different⟩

end Cartan.PhysicalBaseIntrinsicTravel
