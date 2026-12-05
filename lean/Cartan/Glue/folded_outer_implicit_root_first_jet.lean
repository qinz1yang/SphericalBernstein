import Cartan.Spec.folded_outer_implicit_root_first_jet
import Cartan.Spec.folded_outer_signed_meridian_chart
import Cartan.Spec.folded_outer_compact_transverse_trace
import Cartan.Spec.folded_outer_tube_equation_pullback
import Cartan.Spec.folded_outer_uniform_root_slopes
import Cartan.Spec.folded_outer_readout_local_regularity
import Cartan.Spec.folded_outer_root_coordinate_rates

namespace Cartan.Glue

open FoldedOuterRootCalculus FoldedOuterMeridian SharpContinuation Set

theorem folded_outer_implicit_root_first_jet :
    Cartan.Spec.folded_outer_signed_meridian_chart →
    Cartan.Spec.folded_outer_compact_transverse_trace →
    Cartan.Spec.folded_outer_tube_equation_pullback →
    Cartan.Spec.folded_outer_uniform_root_slopes →
    Cartan.Spec.folded_outer_readout_local_regularity →
    Cartan.Spec.folded_outer_root_coordinate_rates →
    Cartan.Spec.folded_outer_implicit_root_first_jet := by
  intro chart compactTrace tubeEquation uniform regular rates moving dim large param buffered rows cap
    sectionMap buffer base height normal present signed cut cutPos transverse tolerance tolerancePos
  let zone := logZone dim cut
  let trace := rootTrace zone height
  obtain ⟨axis, ray, source, coords⟩ := chart moving dim large buffered rows cap buffer
  obtain ⟨compact, inside, along⟩ := compactTrace moving dim large buffered rows cap buffer
    base height normal present signed cut cutPos transverse axis ray source coords
  obtain ⟨width, widthPos, domain, distance, foot, pull⟩ := tubeEquation dim base normal
    signed.closed signed.unit ray trace source coords.openSource inside coords.smooth coords.unitRay along
  obtain ⟨radius, radiusPos, stable⟩ := uniform dim base trace domain distance foot compact
    pull.openDomain pull.covers pull.smoothDistance pull.smoothFoot pull.footMem
    (fun point member => (pull.oldRoot point member).2) tolerance tolerancePos
  refine ⟨min radius width, lt_min radiusPos widthPos, ?_⟩
  intro offset offsetSmooth small image symmetry angle reads close
  let equation := residual distance foot offset
  have equationSmooth : ContDiffOn ℝ Round.smoothOrder equation domain :=
    pull.smoothDistance.sub (offsetSmooth.comp_contDiffOn pull.smoothFoot)
  have near (logq : ℝ) (hq : logq ∈ zone) (label : ℝ) (hl : label ∈ labels) :=
    stable offset offsetSmooth (small.mono le_rfl (min_le_left ..))
      (site logq label (height logq label)) (mem_rootTrace height hq hl)
      (site logq label (angle logq label))
      (by rw [dist_site]; exact (close logq hq label hl).trans (min_le_left ..))
  have rootTest (logq : ℝ) (hq : logq ∈ zone) (label : ℝ) (hl : label ∈ labels)
      (amount : ℝ) (member : site logq label amount ∈ domain) :
      equation (site logq label amount) = 0 ↔ amount = angle logq label := by
    have bound := (coords.buffered _ (pull.withinSource member)).le
    exact ((pull.graph offset (small.mono le_rfl (min_le_right ..)) _ member).symm.trans
      (coords.orbit image symmetry logq label hl amount).symm).trans
      ((reads logq hq label hl).2 amount bound)
  have roots : SimpleRootOn zone labels angle domain equation := by
    intro logq hq label hl
    obtain ⟨member, simple, _⟩ := near logq hq label hl
    exact ⟨member, (rootTest logq hq label hl _ member).2 rfl, simple⟩
  have zoneOpen : IsOpen zone := open_logZone large cut
  obtain ⟨continuous, smooth⟩ := regular zone domain equation angle zoneOpen pull.openDomain
    equationSmooth roots (fun logq hq label hl amount member => (rootTest logq hq label hl amount member).1)
  refine ⟨continuous, smooth, ?_⟩
  have oldSmooth : ContDiffOn ℝ Round.smoothOrder (Function.uncurry height)
      (zone ×ˢ Ioo (0 : ℝ) (Real.pi / 6)) :=
    present.smoothHeight.mono (prod_mono (subset_univ _) Subset.rfl)
  have oldRoots : SimpleRootOn zone (Ioo (0 : ℝ) (Real.pi / 6)) height domain distance := by
    intro logq hq label hl
    have member := mem_rootTrace height hq (positive_mem_labels hl)
    exact ⟨pull.covers member, pull.oldRoot _ member⟩
  have newRates := rates zone domain equation angle zoneOpen pull.openDomain equationSmooth smooth
    (fun logq hq label hl => roots logq hq label (positive_mem_labels hl))
  have oldRates := rates zone domain distance height zoneOpen pull.openDomain pull.smoothDistance oldSmooth oldRoots
  intro logq hq label hl
  obtain ⟨newTime, newLabel⟩ := newRates logq hq label hl
  obtain ⟨oldTime, oldLabel⟩ := oldRates logq hq label hl
  have error := (near logq hq label (positive_mem_labels hl)).2.2
  rw [newTime, oldTime, newLabel, oldLabel, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos logq)]
  exact ⟨mul_le_mul_of_nonneg_left (error 0) (Real.exp_pos logq).le, error 1⟩

end Cartan.Glue
