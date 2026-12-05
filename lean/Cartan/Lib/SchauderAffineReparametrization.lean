import Cartan.Lib.SchauderAffineChartData
import Cartan.Lib.BoundarylessFullRankImmersion

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace Cartan.SchauderAffineReparametrization

open SchauderAffineChartData

theorem centeredGraph_of_parametrization {dim amb : ℕ} {carrier : Set (Vec amb)}
    {param : Vec dim → Vec amb} {domain : Set (Vec dim)} {base : Vec dim}
    (openDomain : IsOpen domain) (inside : base ∈ domain) (smooth : ContDiffOn ℝ 4 param domain)
    (rank : Function.Injective (fderiv ℝ param base))
    (openImage : ∀ piece ⊆ domain, IsOpen piece → ∃ region, IsOpen region ∧
      param '' piece = carrier ∩ region) : Nonempty (CenteredGraph dim amb carrier (param base)) := by
  let differential := fderiv ℝ param base
  obtain ⟨left, leftEq⟩ := differential.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr rank)
  let proj := left.toContinuousLinearMap
  have compEq : proj.comp differential = ContinuousLinearMap.id ℝ (Vec dim) := by
    ext1 vec
    exact DFunLike.congr_fun leftEq vec
  let coords := fun site => proj (param site - param base)
  have smoothCoords : ContDiffOn ℝ 4 coords domain :=
    proj.contDiff.comp_contDiffOn (smooth.sub contDiffOn_const)
  have deriv : HasFDerivAt coords (ContinuousLinearEquiv.refl ℝ (Vec dim) : Vec dim →L[ℝ] Vec dim) base := by
    have derivParam := (smooth.contDiffAt (openDomain.mem_nhds inside)).differentiableAt (by norm_num)
    exact (proj.hasFDerivAt.comp base (derivParam.hasFDerivAt.sub_const (param base))).congr_fderiv compEq
  obtain ⟨inverseChart, memSource, sourceSub, _, smoothInverse, chartEq⟩ :=
    BoundarylessFullRankImmersion.exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero
      (by norm_num : (4 : ℕ∞ω) ≠ 0) smoothCoords openDomain inside deriv
  have atBase : inverseChart base = 0 := by simp [chartEq, coords]
  have memTarget : (0 : Vec dim) ∈ inverseChart.target := atBase ▸ inverseChart.map_source memSource
  obtain ⟨radius, radiusPos, ballSub⟩ := Metric.mem_nhds_iff.mp (inverseChart.open_target.mem_nhds memTarget)
  let scale := radius / 3
  have scalePos : 0 < scale := by dsimp [scale]; positivity
  let dilate := fun coord : Vec dim => scale • coord
  have dilateMaps : MapsTo dilate (ball 0 3) inverseChart.target := by
    intro coord member
    apply ballSub
    rw [mem_ball_zero_iff] at member ⊢
    calc
      ‖dilate coord‖ = scale * ‖coord‖ := by simp [dilate, norm_smul, abs_of_pos scalePos]
      _ < scale * 3 := mul_lt_mul_of_pos_left member scalePos
      _ = radius := by dsimp [scale]; ring
  let chart := fun coord => param (inverseChart.symm (dilate coord))
  have imageOpen := isOpenMap_smul₀ (α := Vec dim) scalePos.ne' (ball 0 3) isOpen_ball
  have imageSub : dilate '' ball 0 3 ⊆ inverseChart.target := by
    rintro _ ⟨coord, hc, rfl⟩
    exact dilateMaps hc
  let piece := inverseChart.symm '' (dilate '' ball 0 3)
  have openPiece : IsOpen piece := inverseChart.isOpen_image_symm_of_subset_target imageOpen imageSub
  have pieceSub : piece ⊆ domain := by
    rintro _ ⟨site, hs, rfl⟩
    exact sourceSub (inverseChart.map_target (imageSub hs))
  obtain ⟨region, openRegion, imageEq⟩ := openImage piece pieceSub openPiece
  refine ⟨⟨chart, scale⁻¹ • proj, region, openRegion, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [chart, piece, image_image] using imageEq
  · have smoothDilate : ContDiff ℝ 4 dilate := by
      dsimp only [dilate]
      fun_prop
    exact smooth.comp (smoothInverse.comp smoothDilate.contDiffOn dilateMaps)
      (fun coord hc => sourceSub (inverseChart.map_target (dilateMaps hc)))
  · have hz : inverseChart.symm 0 = base := atBase ▸ inverseChart.left_inv memSource
    simp [chart, dilate, hz]
  · intro coord hc
    have right := inverseChart.right_inv (dilateMaps hc)
    rw [chartEq] at right
    change scale⁻¹ • coords (inverseChart.symm (dilate coord)) = coord
    rw [right]
    exact inv_smul_smul₀ scalePos.ne' coord

end Cartan.SchauderAffineReparametrization
