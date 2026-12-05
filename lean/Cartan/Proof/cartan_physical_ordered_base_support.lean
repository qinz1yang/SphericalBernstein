import Cartan.Spec.cartan_physical_ordered_base_support
import Cartan.Lib.PhysicalOrderedProjectionBounds
import Cartan.Lib.PhysicalOrderedConnectingPaths

noncomputable section

open Set Metric
open scoped Topology InnerProductSpace unitInterval

namespace Cartan.Proof

open PhysicalTubeTransfer PhysicalOrderedPairReduction PhysicalSectionDistanceSupport PhysicalBaseIntrinsicTravel
  PhysicalOrderedProjectionBounds PhysicalOrderedConnectingPaths PhysicalOrderedLocalChord LocalProjectionContinuation

private theorem support_along_path {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {base : Parametrization dim} {normal : AmbientField dim} (bounds : baseBounds dim center)
    (frame : BaseFrame dim center base normal) {width : ℝ} (hw : 0 < width) (localChord : ChordWidth dim center width)
    {p q : ℝ × ℝ} (hp : p ∈ positiveDomain) (pathSmall : WithinBall (orderedImage center)
      (position center p) (position center q) (2 / acceleration dim)) : Supports center p.1 p.2 q.1 q.2 := by
  obtain ⟨path,onPath⟩ := pathSmall
  let P := position center p
  let Q := position center q
  let N := unitAt center p
  let D := Q-P
  have growth := projection_growth bounds frame hw localChord
  have contains : orderedImage center ⊆ chamberCenters := by
    rintro _ ⟨site,hm,rfl⟩; exact physical_base_section_order dim center bounds site hm
  have rp := one_div_pos.mpr (acceleration_pos dim)
  have lim := (units frame (positive_subset hp)).2.1
  have minDist (sign : ℝ) (hs : sign = 1 ∨ sign = -1) :
      dist P (P + (sign / 48) • N) ≤ dist Q (P + (sign / 48) • N) := by
    let target := P + (sign / 48) • N
    have hsabs : |sign| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have order : target ∈ chamberCenters := offset_ordered bounds frame hp hs
    have startDist : dist P target = 1/48 := by
      change dist P (P + _) = _
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, hsabs, show ‖N‖ = 1 from lim]
      norm_num
    have startNear : dist P target ≤ 1 / acceleration dim := by rw [startDist]; dsimp [acceleration]; split <;> norm_num
    have foot : IsLocalMinOn (square target) (orderedImage center) P := offset_local_min frame hw localChord (positive_subset hp) hsabs
    by_contra! closer
    have endNear : dist Q target ≤ 1 / acceleration dim := closer.le.trans startNear
    have boundPath (t : unitInterval) : dist (path 0) (path t) ≤ 2 * (1 / acceleration dim) := by
      rw [path.source]; exact ((onPath t).2).trans_eq (by ring)
    have unique := ball_component_minimum growth rp contains convex_centers path.continuous (fun t => (onPath t).1)
      0 1 boundPath order (path.source.symm ▸ startNear) (path.target.symm ▸ endNear) (path.source.symm ▸ foot)
    rw [path.source, path.target] at unique
    exact closer.not_ge unique
  have side (sign : ℝ) (hs : sign = 1 ∨ sign = -1) : 2 * (sign * ⟪N,D⟫_ℝ) ≤ 48 * ‖D‖^2 := by
    let target := P + (sign/48) • N
    have low : 0 ≤ square target Q - square target P := sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (minDist sign hs))
    rw [square_difference, show target-P = (sign/48) • N from add_sub_cancel_left .., real_inner_smul_left] at low
    change 0 ≤ ‖D‖^2 - 2 * (sign/48 * ⟪N,D⟫_ℝ) at low
    linarith
  intro nonzero
  change D ≠ 0 at nonzero
  change 2 * |⟪N,D⟫_ℝ| < 49 * ‖D‖ ^ 2
  have strict := sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  rcases le_total 0 ⟪N,D⟫_ℝ with pos | neg
  · rw [abs_of_nonneg pos]; linarith only [side 1 (.inl rfl),strict]
  · rw [abs_of_nonpos neg]; linarith only [side (-1) (.inr rfl),strict]

theorem cartan_physical_ordered_base_support : Cartan.Spec.cartan_physical_ordered_base_support := by
  intro dim center base normal allowed bounds check frame
  have pos : 0 < dim := by rcases allowed with rfl | rfl <;> decide
  letI : NeZero dim := ⟨pos.ne'⟩
  obtain ⟨width,hw,localChord⟩ := signed_chords bounds frame
  apply ordered_of_near check
  intro beta hb label hl beta' hb' label' hl' pairCheck
  let p := (beta,label)
  let q := (beta',label')
  have hp : p ∈ positiveDomain := ⟨hb,hl⟩
  have hq : q ∈ domain := ⟨hb',hl'⟩
  by_cases close : dist (position center p) (position center q) ≤ 2/49
  · apply support_along_path bounds frame hw localChord hp (q := q)
    rcases pairCheck with short | box
    · exact source_path bounds frame (positive_subset hp) hq close short
    · exact rectangle_path frame (positive_subset hp) hq box
  · let D := position center q - position center p
    have large : 2 / 49 < ‖D‖ := by simpa only [D, ← dist_eq_norm, dist_comm (position center q)] using lt_of_not_ge close
    have h := (abs_real_inner_le_norm (unitAt center p) D).trans (mul_le_mul_of_nonneg_right
      (normal_norm_le_one center beta label) (norm_nonneg D))
    intro _
    change 2 * |⟪unitAt center p,D⟫_ℝ| < 49 * ‖D‖^2
    nlinarith only [h, mul_pos (show 0 < 49 * ‖D‖-2 by linarith) (show 0 < ‖D‖ by linarith)]

end Cartan.Proof
