import Cartan.Lib.SphereBoxFluxCoordinates
import Cartan.Lib.SphereBoxSheetGeometry

noncomputable section

open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.SphereBoxAreaJets

open OffBindingGraphBoxes DivergenceJets

variable {dim : ℕ} {box : SphereBox dim} {surface : FoldedGateImages.Surface dim}
  {height : Base dim → ℝ} {slopeBound : ℝ} {normal : Ambient dim → Ambient dim}
  {force : Ambient dim → ℝ} {time : unitInterval}

private theorem sheet_mean (graph : box.GraphOn surface height slopeBound)
    (unit : Round.UnitNormal (dim + 4) (Round.inSpace (surface : Set _)) normal)
    (prescribed : FoldedGateNormalChart.SignedEquation dim (surface : Set _) normal force time 0)
    {base : Base dim} (mem : base ∈ ball 0 3) :
    Round.mean (box.sheet height) base (normal (box.sheet height base)) = (1 - (time : ℝ)) * force (box.sheet height base) := by
  let patch : Round.Patch _ _ := ⟨box.sheet height, base⟩
  have atPatch := sheet_patch graph mem
  have raw := prescribed.2 _ patch atPatch
  have trace := RoundPrescribedPatchTrace.graphTrace_zero (patch := patch) (normal := normal ∘ patch.chart)
    (unit.2 _ patch atPatch)
  change Round.graphTrace patch.chart (normal ∘ patch.chart) 0 base = _ at raw
  apply trace.symm.trans
  simpa only [Pi.zero_apply, Round.normalPoint, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using raw

theorem prescribed_divergence (graph : box.GraphOn surface height slopeBound)
    (unit : Round.UnitNormal (dim + 4) (Round.inSpace (surface : Set _)) normal)
    (prescribed : FoldedGateNormalChart.SignedEquation dim (surface : Set _) normal force time 0) :
    ∃ scale : ℝ, |scale| ≤ 1 ∧ ∀ base ∈ ball 0 3, divergence (flux box) height base =
      (drift box + scale • load box force) (firstJet height base) := by
  obtain ⟨sign, absSign, signedSpeed⟩ := speed_orientation graph unit
  refine ⟨sign * (1 - (time : ℝ)), ?_, ?_⟩
  · rw [abs_mul, absSign, one_mul, abs_of_nonneg (sub_nonneg.mpr time.2.2)]
    linarith [time.2.1]
  intro base mem
  let chart := box.sheet height
  let velocity := vertical box ∘ foot height
  let jet := firstJet height base
  let weight := Real.exp (-(1 : ℝ) ^ 2 / 2)
  have atJet : inside (site jet) := foot_inside graph mem
  have atSite := foot_inside graph mem
  have valid (point : Base dim) (insideBall : point ∈ ball 0 3) :
      GaussianSection.gaussDensity chart point = weight * density box (firstJet height point) := by
    have normOne : ‖chart point‖ = 1 := box.unit _ (foot_inside graph insideBall)
    simp only [GaussianSection.gaussDensity, normOne, Axial.areaElement, chart, sheet_metric graph insideBall, weight, density]
  have detPos : ∀ᶠ point in 𝓝 base, 0 < (Round.metric chart point).det := by
    filter_upwards [isOpen_ball.mem_nhds mem] with point insideBall
    exact Angular.metric_det_pos (graph.patch.2.2.1 _ insideBall)
  have chartSmooth := graph.patch.2.1.contDiffAt (isOpen_ball.mem_nhds mem)
  have velReg : ContDiffAt ℝ ∞ velocity base :=
    (vertical_smooth box atSite).comp base (foot_smooth graph mem)
  have identity := GaussianSection.divergence_identity (chart := chart) (velocity := velocity)
    (chartSmooth.of_le (by simp)) detPos (velReg.of_le (by simp))
  have fluxDiv : (∑ index, Round.first (fun pos => GaussianSection.gaussDensity chart pos *
      Round.tangentCoeffs chart pos (velocity pos) index) base index) = weight * divergence (flux box) height base := by
    rw [divergence, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    let read (point : Base dim) := flux box (firstJet height point) index
    have equality : (fun pos => GaussianSection.gaussDensity chart pos * Round.tangentCoeffs chart pos (velocity pos) index)
        =ᶠ[𝓝 base] fun pos => weight * read pos := by
      filter_upwards [isOpen_ball.mem_nhds mem] with point insideBall
      change GaussianSection.gaussDensity chart point * Round.tangentCoeffs (box.sheet height) point (vertical box (foot height point)) index =
        weight * flux box (firstJet height point) index
      rw [valid point insideBall, sheet_along graph insideBall,
        flux_coordinate box (jet := firstJet height point) (foot_inside graph insideBall) index, mul_assoc]
    have graphReg : ContDiffAt ℝ 2 height base := (graph.smooth.contDiffAt (isOpen_ball.mem_nhds mem)).of_le (by simp)
    have jetReg := (contDiffAt_firstJet (order := 1) graphReg).differentiableAt one_ne_zero
    have fluxDiff := ((flux_smooth box (jet := jet) atJet).differentiableAt (by simp)).comp
      (f := firstJet height) base jetReg
    have diff : DifferentiableAt ℝ read base := (EuclideanSpace.proj index : Base dim →L[ℝ] ℝ).differentiableAt.comp
      (f := flux box ∘ firstJet height) base fluxDiff
    rw [Round.first, equality.fderiv_eq, (diff.hasFDerivAt.const_mul weight).fderiv]
    rfl
  have vr : ⟪chart base, velocity base⟫_ℝ = 0 := (real_inner_comm ..).trans (place_perp atSite (0, 1))
  have normalEq : GaussianSection.normalPart chart base (velocity base) = normalSpeed box height normal base • normal (chart base) :=
    (sheet_residual graph mem).trans (residual_normal graph unit mem)
  have perp : ⟪chart base, normal (chart base)⟫_ℝ = 0 := (unit.2 _ _ (sheet_patch graph mem)).2.1
  let traceTerm := ∑ row, ∑ col, (Round.metric chart base)⁻¹ row col *
    ⟪Round.first chart base row, Round.first velocity base col⟫_ℝ
  have driftEq : density box jet * traceTerm = drift box jet := by
    have derivEq (col : Fin (dim + 4)) : Round.first velocity base col =
        fderiv ℝ (vertical box) (site jet) (lift jet col) :=
      first_pullback ((vertical_smooth box atSite).differentiableAt (by simp))
        ((graph.smooth.contDiffAt (isOpen_ball.mem_nhds mem)).differentiableAt (by simp)) col
    simp only [traceTerm, chart, sheet_metric graph mem, first_sheet graph mem, derivEq, drift, jet]
  change GaussianSection.gaussDensity chart base * (traceTerm - _) = _ at identity
  rw [valid base mem, vr, sub_zero, fluxDiv, normalEq, Round.mean_smul_normal, real_inner_smul_right,
    perp, mul_zero, add_zero, sheet_mean graph unit prescribed mem, signedSpeed base mem] at identity
  change divergence (flux box) height base = drift box jet + (sign * (1 - (time : ℝ))) * load box force jet
  rw [← driftEq, load]
  rw [show box.place (site jet) = box.sheet height base from rfl]
  apply mul_left_cancel₀ (Real.exp_ne_zero (-(1 : ℝ)^2 / 2))
  change weight * divergence (flux box) height base = weight * (density box jet * traceTerm + _)
  linear_combination -identity

end Cartan.SphereBoxAreaJets
