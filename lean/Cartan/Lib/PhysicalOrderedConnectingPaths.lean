import Cartan.Lib.PhysicalBaseIntrinsicTravel

noncomputable section

open Set Metric
open scoped unitInterval Topology

namespace Cartan.PhysicalOrderedConnectingPaths

open CompactCarrierTravelTime PhysicalBaseIntrinsicTravel PhysicalOrderedPairReduction PhysicalSectionDistanceSupport
  PhysicalTubeTransfer PhysicalMeridianCoordinatePaths

def WithinBall {Space : Type*} [MetricSpace Space] (carrier : Set Space) (p q : Space) (radius : ℝ) :=
  ∃ path : Path p q, ∀ t, path t ∈ carrier ∧ dist p (path t) ≤ radius

theorem trip_in_ball {Space : Type*} [MetricSpace Space] {carrier : Set Space} {p q : Space} {len radius : ℝ}
    (trip : Trip carrier p q len) (bound : len + dist p q ≤ 2 * radius) : WithinBall carrier p q radius := by
  obtain ⟨hn, curve, start, finish, maps, lip⟩ := trip
  have unit : LipschitzOnWith 1 curve (Icc 0 len) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa [Real.dist_eq] using lip x hx y hy
  let time (t : unitInterval) := t.val * len
  have hm (t : unitInterval) : time t ∈ Icc 0 len := ⟨mul_nonneg t.property.1 hn, mul_le_of_le_one_left hn t.property.2⟩
  have cont : Continuous (curve ∘ time) := unit.continuousOn.comp_continuous (continuous_subtype_val.mul continuous_const) hm
  let path : Path p q := ⟨⟨curve ∘ time,cont⟩, by simpa [time] using start, by simpa [time] using finish⟩
  refine ⟨path,fun t => ⟨maps (hm t),?_⟩⟩
  change dist p (curve (time t)) ≤ radius
  have left := lip 0 (left_mem_Icc.mpr hn) (time t) (hm t)
  have right := lip len (right_mem_Icc.mpr hn) (time t) (hm t)
  rw [start,zero_sub,abs_neg,abs_of_nonneg (hm t).1] at left
  rw [finish,abs_of_nonneg (sub_nonneg.mpr (hm t).2)] at right
  linarith only [left,right,bound,dist_triangle p q (curve (time t))]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

theorem source_path (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal) {p q : ℝ × ℝ}
    (hp : p ∈ domain) (hq : q ∈ domain) (close : dist (position center p) (position center q) ≤ 2/49)
    (small : ‖source p - source q‖ < 2 / (7 * acceleration dim)) :
    WithinBall (orderedImage center) (position center p) (position center q) (2 / acceleration dim) := by
  apply trip_in_ball (trip_between bounds frame (Subset.rfl : orderedImage center ⊆ _) hp hq)
  have route := route_le_chord hp hq
  have total : 7 * routeLength p q < Real.pi / acceleration dim := by
    calc
      7 * routeLength p q ≤ 7 * (Real.pi / 2 * ‖source p - source q‖) := by linarith only [route]
      _ < 7 * (Real.pi / 2 * (2 / (7 * acceleration dim))) := by gcongr
      _ = _ := by field_simp
  have numeric : Real.pi / acceleration dim + 2/49 ≤ 2 * (2 / acceleration dim) := by
    dsimp [acceleration]; split <;> linarith only [Real.pi_lt_d2]
  linarith

theorem rectangle_path (frame : BaseFrame dim center base normal) {p q : ℝ × ℝ} (hp : p ∈ domain) (hq : q ∈ domain)
    (box : ∀ x ∈ uIcc p.1 q.1, ∀ z ∈ uIcc p.2 q.2, ‖(physicalFrame center x z).1 - position center p‖ < 2 / acceleration dim) :
    WithinBall (orderedImage center) (position center p) (position center q) (2 / acceleration dim) := by
  obtain ⟨points, _, ps, _, realizes⟩ := PhysicalBaseMeridianRestriction.section_extension frame
  have eqn {site : ℝ × ℝ} (hm : site ∈ domain) : points site = position center site := congrArg Prod.fst (realizes site hm)
  let segment (t : unitInterval) := (AffineMap.lineMap p.1 q.1 (t.val : ℝ), AffineMap.lineMap p.2 q.2 (t.val : ℝ))
  have coord (t : unitInterval) : segment t ∈ uIcc p.1 q.1 ×ˢ uIcc p.2 q.2 :=
    ⟨(convex_uIcc _ _).lineMap_mem left_mem_uIcc right_mem_uIcc t.property,
     (convex_uIcc _ _).lineMap_mem left_mem_uIcc right_mem_uIcc t.property⟩
  have inside (t : unitInterval) : segment t ∈ domain :=
    ⟨uIcc_subset_Icc hp.1 hq.1 (coord t).1, uIcc_subset_Icc hp.2 hq.2 (coord t).2⟩
  have cont : Continuous segment := by dsimp [segment, AffineMap.lineMap_apply_module']; fun_prop
  let path : Path (position center p) (position center q) := ⟨⟨points ∘ segment,ps.continuous.comp cont⟩,
    by simpa [segment] using eqn hp, by simpa [segment] using eqn hq⟩
  refine ⟨path, fun t => ?_⟩
  change points (segment t) ∈ orderedImage center ∧ dist _ (points (segment t)) ≤ _
  rw [eqn (inside t),dist_comm,dist_eq_norm]
  exact ⟨⟨segment t,inside t,rfl⟩, (box _ (coord t).1 _ (coord t).2).le⟩

end Cartan.PhysicalOrderedConnectingPaths
