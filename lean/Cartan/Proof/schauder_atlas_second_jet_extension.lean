import Cartan.Spec.schauder_atlas_second_jet_extension
import Cartan.Lib.SchauderAffineJetBounds
import Cartan.Lib.SchauderCutoffProduct
import Cartan.Lib.SchauderJetConvexBounds

noncomputable section

open Cartan.PhysicalSchauderAtlas Cartan.EllipticRegularity Set
open scoped BigOperators

namespace Cartan.Proof

private theorem localized_patch_bound {dim amb : ℕ} {carrier : Set (Vec amb)}
    (patch : Patch dim amb carrier) {beta bound : ℝ} (betaPos : 0 < beta)
    (betaLe : beta ≤ 1) (boundNonneg : 0 ≤ bound) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ value : Vec dim → ℝ, HolderJetBound (ball dim 1) 2 beta bound value →
      HolderJetBound univ 2 beta cap
        (fun point => patch.cutoff point * value (patch.project (point - patch.origin))) := by
  obtain ⟨weightCap, weightNonneg, weightJets⟩ := SchauderJetConvexBounds.compact_cutoff_jets
    patch.cutoff patch.cutoffRegular patch.cutoffCompact betaPos.le betaLe
  obtain ⟨chartCap, chartNonneg, chartJets⟩ := SchauderAffineJetBounds.affine_jets patch.project patch.origin
    (domain := ball dim 1) Metric.isOpen_ball betaPos.le (show 0 ≤ 2 * bound by positivity)
  refine ⟨8 * weightCap * chartCap, by positivity, fun value jet => ?_⟩
  have pulled := chartJets value (fun index indexLe => SchauderJetConvexBounds.all_orders_holder
    Metric.isOpen_ball (convex_ball _ _) betaPos.le betaLe boundNonneg jet indexLe)
  exact SchauderCutoffProduct.cutoff_product_bound
    (Metric.isOpen_ball.preimage (patch.project.continuous.comp (continuous_id.sub continuous_const)))
    patch.cutoffInside weightNonneg chartNonneg weightJets pulled

theorem schauder_atlas_second_jet_extension : Cartan.Spec.schauder_atlas_second_jet_extension := by
  classical
  intro dim amb carrier atlas beta bound betaPos betaLe boundNonneg
  choose caps capsNonneg estimates using fun index =>
    localized_patch_bound (atlas.patch index) betaPos betaLe boundNonneg
  refine ⟨∑ index, caps index, Finset.sum_nonneg (fun index _ => capsNonneg index), ?_⟩
  intro height localJets
  constructor
  · intro point member
    calc
      atlas.extend height point = ∑ index, (atlas.patch index).cutoff point * height point := by
        unfold Atlas.extend
        apply Finset.sum_congr rfl
        intro index _
        by_cases used : (atlas.patch index).cutoff point = 0
        · simp [used]
        · exact congrArg (fun recovered => (atlas.patch index).cutoff point * height recovered)
            ((atlas.patch index).recovers point member (subset_closure used))
      _ = height point := by rw [← Finset.sum_mul, atlas.partition point member, one_mul]
  · exact SchauderCutoffProduct.finite_sum_bound (fun index =>
      estimates index (height ∘ (atlas.patch index).chart) (localJets index))

end Cartan.Proof
