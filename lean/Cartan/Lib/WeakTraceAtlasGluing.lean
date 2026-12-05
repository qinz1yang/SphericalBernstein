import Cartan.Proof.schauder_atlas_second_jet_extension
import Cartan.Lib.SchauderShortGraphPatchGeometry

noncomputable section

open Set
open scoped Topology BigOperators

namespace Cartan.WeakTraceAtlasGluing

open PhysicalSchauderAtlas EllipticRegularity

theorem extend_compatible_values {dim amb : ℕ} {carrier : Set (Vec amb)} (atlas : Atlas dim amb carrier)
    (value : Fin atlas.count → Vec dim → ℝ)
    (regular : ∀ index, ∃ bound, HolderJetBound (ball dim (3 / 2)) 2 (1 / 8) bound (value index))
    (agree : ∀ left right site other, site ∈ ball dim 1 → other ∈ ball dim 1 →
      (atlas.patch left).chart site = (atlas.patch right).chart other → value right other = value left site) :
    ∃ (field : Vec amb → ℝ) (bound : ℝ), HolderJetBound univ 2 (1 / 8) bound field ∧
      ∀ index, EqOn (field ∘ (atlas.patch index).chart) (value index) (ball dim 1) := by
  classical
  let height (point : Vec amb) := ∑ index, (atlas.patch index).cutoff point *
    value index ((atlas.patch index).project (point - (atlas.patch index).origin))
  have inCarrier (index) {site : Vec dim} (hs : site ∈ ball dim 1) : (atlas.patch index).chart site ∈ carrier :=
    SchauderShortGraphPatchGeometry.chart_mem _ (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) hs)
  have represents (index) : EqOn (height ∘ (atlas.patch index).chart) (value index) (ball dim 1) := by
    intro site hs
    let point := (atlas.patch index).chart site
    change height point = value index site
    calc
      height point = ∑ other, (atlas.patch other).cutoff point * value index site := by
        apply Finset.sum_congr rfl
        intro other _
        by_cases zero : (atlas.patch other).cutoff point = 0
        · rw [zero, zero_mul, zero_mul]
        · have supported := subset_tsupport (atlas.patch other).cutoff zero
          rw [agree index other site _ hs ((atlas.patch other).cutoffInside point supported)
            ((atlas.patch other).recovers point (inCarrier index hs) supported).symm]
      _ = value index site := by rw [← Finset.sum_mul, atlas.partition point (inCarrier index hs), one_mul]
  choose caps control using regular
  let total := ∑ index, |caps index|
  have nonneg : 0 ≤ total := Finset.sum_nonneg fun index _ => abs_nonneg _
  have leTotal (index) : caps index ≤ total := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun other => |caps other|) (fun _ _ => abs_nonneg _) (Finset.mem_univ index))
  obtain ⟨bound, _, extension⟩ := Proof.schauder_atlas_second_jet_extension dim amb carrier atlas (1 / 8) total
    (by norm_num) (by norm_num) nonneg
  have inside : ball dim 1 ⊆ ball dim (3 / 2) := Metric.ball_subset_ball (by norm_num)
  have localJets (index) : HolderJetBound (ball dim 1) 2 (1 / 8) total (height ∘ (atlas.patch index).chart) := by
    have equalJet (degree : ℕ) {site : Vec dim} (hs : site ∈ ball dim 1) :
        iteratedFDeriv ℝ degree (height ∘ (atlas.patch index).chart) site = iteratedFDeriv ℝ degree (value index) site :=
      (((represents index).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hs)).iteratedFDeriv ℝ degree).eq_of_nhds
    constructor
    · exact ((control index).regular.mono inside).congr fun site hs => represents index hs
    · intro degree hd site hs
      rw [equalJet degree hs]
      exact ((control index).bounded degree hd site (inside hs)).trans (leTotal index)
    · intro site hs other ho
      rw [equalJet 2 hs, equalJet 2 ho]
      exact ((control index).holder site (inside hs) other (inside ho)).trans
        (mul_le_mul_of_nonneg_right (leTotal index) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨onCarrier, jets⟩ := extension height localJets
  exact ⟨atlas.extend height, bound, jets, fun index site hs =>
    (onCarrier (inCarrier index hs)).trans (represents index hs)⟩

end Cartan.WeakTraceAtlasGluing
