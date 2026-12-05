import Cartan.Lib.SignedFocalAreaRadial
import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FoldedBindingMeridianGram
import Cartan.Lib.FoldedSlopeGramConvex

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.SignedFocalAreaModel

open AxialFocalWeightedEuler Folded FoldedCenterPreparation FoldedSignedParallelCoordinates
open FoldedClosedAngularGaps FoldedSignedAxialSlice SignedFocalAreaRadial

def input (point : Plane) (height : ℝ) : Parameter :=
  (compactRadius point.1, wall - point.2, height)

def gapProduct (data : MovingData) (rows : BandRows) (pos : Parameter) :=
  ∏ index : Fin 3, dividedGap data rows index pos

def multiplier (data : MovingData) (rows : BandRows) (param : ℝ) (order : ℕ) (point : Plane) (height : ℝ) :=
  radialMass param order point.1 * gapProduct data rows (input point height)

def axisTangent (points : Field (Vec 3)) (pos : Parameter) :=
  deriv (fun axis => parallelSlice points axis pos.2.1 pos.2.2) pos.1

def labelTangent (points : Field (Vec 3)) (pos : Parameter) :=
  deriv (fun label => parallelSlice points pos.1 label pos.2.2) pos.2.1

def heightTangent (points : Field (Vec 3)) (pos : Parameter) :=
  deriv (parallelSlice points pos.1 pos.2.1) pos.2.2

def gram (points : Field (Vec 3)) (param : ℝ) (point : Plane) (height : ℝ) :=
  let pos := input point height
  FoldedSlopeGramConvex.slopeArea (deriv compactRadius point.1 • axisTangent points pos)
    (-(labelTangent points pos)) (heightTangent points pos) (speed param point.1)

def density (data : MovingData) (rows : BandRows) (param : ℝ) (order : ℕ) : Density := fun jet =>
  multiplier data rows param order jet.1 jet.2.1 * gram (signedAngular data rows) param jet.1 jet.2.1 jet.2.2

def mass (data : MovingData) (rows : BandRows) (param : ℝ) (order : ℕ) (point : Plane) :=
  multiplier data rows param order point 0 * ‖labelTangent (signedAngular data rows) (input point 0)‖

structure Good (data : MovingData) (rows : BandRows) (pos : Parameter) : Prop where
  smooth : ContDiffAt ℝ ∞ (chart (signedAngular data rows)) pos
  rank : Injective (fderiv ℝ (chart (signedAngular data rows)) pos)
  gaps : ContDiffAt ℝ 2 (gapProduct data rows) pos
  positive : 0 < gapProduct data rows pos

theorem input_smooth : ContDiff ℝ ∞ (uncurry input) :=
  (compactRadius_smooth.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((contDiff_const.sub (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)

theorem good_near {data : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube data param)
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {pos : Parameter} (axis : pos.1 ^ 2 < 1) (label : pos.2.1 ∈ Icc (0 : ℝ) wall) (height : |pos.2.2| ≤ width) :
    ∀ᶠ nearby in 𝓝 pos, Good data rows nearby := by
  have fullLabel : pos.2.1 ∈ FoldedSquareTube.labels := ⟨le_trans (by linarith [Real.pi_pos]) label.1, label.2⟩
  obtain ⟨smooth, rank⟩ := FoldedCompactChartRecovery.signed_chart_regular tube rows caps buffer pos axis fullLabel height
  have derivative : ContinuousAt (fderiv ℝ (chart (signedAngular data rows))) pos :=
    (smooth.self_of_nhds.fderiv_right (m := 1) (by simp)).continuousAt
  have ranks : ∀ᶠ nearby in 𝓝 pos, Injective (fderiv ℝ (chart (signedAngular data rows)) nearby) :=
    derivative.tendsto (ContinuousLinearMap.isOpen_injective.mem_nhds rank)
  have gaps : ContDiffAt ℝ 2 (gapProduct data rows) pos := by
    apply contDiffAt_prod
    intro index _
    exact (gap_smooth tube rows caps buffer axis fullLabel height index).of_le (by decide)
  have positive : 0 < gapProduct data rows pos :=
    Finset.prod_pos fun index _ => dividedGap_positive tube rows caps buffer axis label height index
  have positives : ∀ᶠ nearby in 𝓝 pos, 0 < gapProduct data rows nearby :=
    gaps.continuousAt.tendsto (Ioi_mem_nhds positive)
  filter_upwards [smooth, ranks, gaps.eventually (by decide), positives]
    with nearby chartSmooth chartRank gapSmooth gapPositive
  exact ⟨chartSmooth, chartRank, gapSmooth, gapPositive⟩

theorem good_domain {data : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube data param)
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (member : site ∈ sites) :
    ∃ domain : Set Plane, IsOpen domain ∧ AxialFocalWeightedEuler.coordinates site ∈ domain ∧
      ∀ point ∈ domain, point.2 < wall ∧ ∀ height : ℝ, |height| ≤ width → Good data rows (input point height) := by
  let base := AxialFocalWeightedEuler.coordinates site
  have nearSite : ∀ᶠ point in 𝓝 base, ∀ height ∈ Icc (-width) width, Good data rows (input point height) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro height bound
    have hlabel : wall - base.2 = site.2 := by simp [base, AxialFocalWeightedEuler.coordinates]
    have good := good_near tube caps buffer (pos := input base height) (compactRadius_bound _)
      (show wall - base.2 ∈ Icc (0 : ℝ) wall by rw [hlabel]; exact ⟨member.2.1.le, member.2.2⟩)
      (abs_le.mpr bound)
    exact input_smooth.continuous.continuousAt.tendsto good
  have bound : base.2 < wall := sub_lt_self _ member.2.1
  have nearBound : ∀ᶠ point : Plane in 𝓝 base, point.2 < wall :=
    continuous_snd.continuousAt.tendsto (Iio_mem_nhds bound)
  obtain ⟨domain, sub, op, mem⟩ := mem_nhds_iff.mp (nearBound.and nearSite)
  exact ⟨domain, op, mem, fun point hp => ⟨(sub hp).1, fun height hh => (sub hp).2 height (abs_le.mp hh)⟩⟩

end Cartan.SignedFocalAreaModel
