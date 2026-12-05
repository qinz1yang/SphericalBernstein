import Cartan.Spec.tube_gram_flux_compact_ellipticity
import Cartan.Lib.PhysicalSlopeRayDensity
import Cartan.Lib.CompactSlopeJetBounds

noncomputable section

open Set Metric

namespace Cartan.Proof

open PhysicalSlopeCharts DivergenceJets

theorem tube_gram_flux_compact_ellipticity : Cartan.Spec.tube_gram_flux_compact_ellipticity := by
  classical
  intro dim amb count params fields hparam hray heightBound slopeBound _ hheight _
  have oneChart (index : Fin count) : ∃ lower cap : ℝ, 0 < lower ∧ 0 ≤ cap ∧
      ∀ time : Icc (0 : ℝ) 1, BoundsOnBox heightBound slopeBound lower cap
        (flux (params index) (fields index) time) (source (params index) (fields index) time) := by
    have inside (site : ℝ × Jet dim) (hs : site ∈ CompactSlopeJetBounds.box dim heightBound slopeBound) :
        site.2.1 ∈ ball (0 : Vec dim) 4 ∧ |site.2.2.1| < 1 / 1024 :=
      ⟨closedBall_subset_ball (by norm_num : (3 : ℝ) < 4) hs.2.1, (abs_le.mpr hs.2.2.1).trans_lt hheight⟩
    apply CompactSlopeJetBounds.bounds
    · intro site hs
      obtain ⟨hb, ht⟩ := inside site hs
      have hd := PhysicalSlopeRayDensity.density_regular (hparam index) (hray index) (jet := site.2) hb ht
      have hz := PhysicalSlopeRayDensity.density_regular (hparam index) (hray index)
        (jet := (site.2.1, 0, 0)) hb (by norm_num)
      exact SlopeJetPartialRegularity.coefficients_regular site.1 hd hz
    · intro site hs direction hn
      obtain ⟨hb, ht⟩ := inside site hs
      exact PhysicalSlopeRayDensity.slope_positive (hparam index) (hray index) hb ht site.1 direction hn
  choose lower cap hl hc hbounds using oneChart
  let indices : Finset (Fin count) := Finset.univ
  by_cases hasChart : indices.Nonempty
  · refine ⟨indices.inf' hasChart lower, ∑ idx, cap idx, (Finset.lt_inf'_iff hasChart).mpr (fun idx _ => hl idx),
      Finset.sum_nonneg (fun idx _ => hc idx), ?_⟩
    intro idx time base hb value hv slope hs
    obtain ⟨hflux, hsource, hderiv, hsize, hpos⟩ := hbounds idx time base hb value hv slope hs
    have hle : cap idx ≤ ∑ other, cap other := Finset.single_le_sum (fun other _ => hc other) (Finset.mem_univ idx)
    refine ⟨hflux, hsource, hderiv.trans hle, hsize.trans hle, fun vec => ?_⟩
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le lower (show idx ∈ indices from Finset.mem_univ idx))
      (sq_nonneg ‖vec‖)).trans (hpos vec)
  · exact ⟨1, 0, zero_lt_one, le_rfl, fun idx => (hasChart ⟨idx, Finset.mem_univ idx⟩).elim⟩

end Cartan.Proof
