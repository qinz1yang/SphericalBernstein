import Cartan.Lib.SchauderAtlasIntrinsicGeometry
import Cartan.Lib.SchauderAffineReparametrization
import Cartan.Lib.SchauderGraphFiniteCover
import Cartan.Lib.EmbeddedPatchGerms

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.RoundRegularSchauderAtlas

variable {dim amb : ℕ} {carrier : Set (Vec amb)}

theorem exists_atlas (compact : IsCompact carrier) (regular : Round.Regular dim carrier) :
    Nonempty (PhysicalSchauderAtlas.Atlas dim amb carrier) := by
  apply SchauderGraphFiniteCover.atlas_of_centeredGraphs compact
  intro point member
  obtain ⟨chart, rfl, domain, inside, opened, smooth, rank, embedding, region, openRegion, image⟩ :=
    regular point member
  apply SchauderAffineReparametrization.centeredGraph_of_parametrization opened inside
    (smooth.of_le (by simp)) (rank _ inside)
  intro piece sub isOpenPiece
  obtain ⟨window, isOpenWindow, eqn⟩ := embedding.isInducing.isOpen_iff.mp (isOpenPiece.preimage
    (continuous_subtype_val (p := (· ∈ domain))))
  refine ⟨region ∩ window, openRegion.inter isOpenWindow, ?_⟩
  ext target
  constructor
  · rintro ⟨coord, hc, rfl⟩
    have inWindow : (⟨coord, sub hc⟩ : domain) ∈ (fun loc : domain => chart.chart loc) ⁻¹' window := eqn.symm ▸ hc
    have onChart := image ▸ mem_image_of_mem chart.chart (sub hc)
    exact ⟨onChart.1, onChart.2, inWindow⟩
  · rintro ⟨member, inRegion, inWindow⟩
    obtain ⟨coord, inDomain, rfl⟩ := image.symm ▸ (show target ∈ carrier ∩ region from ⟨member, inRegion⟩)
    exact ⟨coord, show (⟨coord, inDomain⟩ : domain) ∈ Subtype.val ⁻¹' piece from eqn ▸ inWindow, rfl⟩

theorem parametrizes (regular : Round.Regular dim carrier) (patch : PhysicalSchauderAtlas.Patch dim amb carrier) :
    Round.ParametrizesOn carrier patch.chart (ball 0 3) := by
  let reader := fun point : Vec amb => patch.project (point - patch.origin)
  have readerCont : Continuous reader := patch.project.continuous.comp (continuous_id.sub continuous_const)
  have embedding : Topology.IsEmbedding (fun pos : ball (0 : Vec dim) 3 => patch.chart pos) := by
    apply Topology.IsEmbedding.of_comp patch.regular.continuousOn.domRestrict readerCont
    have equal : reader ∘ (fun pos : ball (0 : Vec dim) 3 => patch.chart pos) = Subtype.val :=
      funext fun pos => patch.leftInverse _ pos.property
    exact equal ▸ Topology.IsEmbedding.subtypeVal
  refine ⟨isOpen_ball, ?_, fun _ mem => (SchauderAtlasIntrinsicGeometry.chart_left_differential patch mem).injective,
    embedding, patch.image⟩
  intro site inside
  have hit := SchauderShortGraphPatchGeometry.chart_mem patch inside
  obtain ⟨sample, center, domain, baseMem, param⟩ := regular (patch.chart site) hit
  let coords := reader ∘ sample.chart
  have atSite : coords sample.base = site := (congrArg reader center).trans (patch.leftInverse site inside)
  have sampleReg := param.2.1.contDiffAt (param.1.mem_nhds baseMem)
  have coordReg : ContDiffAt ℝ ∞ coords sample.base :=
    patch.project.contDiff.contDiffAt.comp _ (sampleReg.sub contDiffAt_const)
  obtain ⟨region, openRegion, image⟩ := patch.image
  have inRegion : sample.chart sample.base ∈ region := center ▸ (image ▸ mem_image_of_mem patch.chart inside).2
  have recover : patch.chart ∘ coords =ᶠ[𝓝 sample.base] sample.chart := by
    filter_upwards [sampleReg.continuousAt (openRegion.mem_nhds inRegion), param.1.mem_nhds baseMem]
      with coord inWindow inDomain
    obtain ⟨pos, hp, he⟩ := image.symm ▸ (show sample.chart coord ∈ carrier ∩ region from
      ⟨EmbeddedPatchGerms.chart_mapsTo param inDomain, inWindow⟩)
    change patch.chart (patch.project (sample.chart coord - patch.origin)) = sample.chart coord
    rw [← he, patch.leftInverse pos hp]
  have same := recover.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (atSite.symm ▸ (patch.regular.contDiffAt (isOpen_ball.mem_nhds inside)).differentiableAt
    (by decide)) (coordReg.differentiableAt (by simp))] at same
  let linear := fderiv ℝ coords sample.base
  have inj : Function.Injective linear := by
    intro left right equal
    apply param.2.2.1 sample.base baseMem
    rw [← same]
    exact congrArg (fderiv ℝ patch.chart (coords sample.base)) equal
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := linear.toLinearMap)).mp inj
  let equiv := (LinearEquiv.ofBijective linear.toLinearMap ⟨inj, onto⟩).toContinuousLinearEquiv
  have deriv : HasFDerivAt coords (equiv : Vec dim →L[ℝ] Vec dim) sample.base :=
    (coordReg.differentiableAt (by simp)).hasFDerivAt
  let inv := coordReg.localInverse deriv (by simp)
  have invSite : inv site = sample.base := atSite ▸ coordReg.localInverse_apply_image deriv (by simp)
  have invReg : ContDiffAt ℝ ∞ inv site := atSite ▸ coordReg.to_localInverse deriv (by simp)
  have right : ∀ᶠ pos in 𝓝 site, coords (inv pos) = pos :=
    atSite ▸ (coordReg.hasStrictFDerivAt' deriv (by simp)).eventually_right_inverse
  have tend : Tendsto inv (𝓝 site) (𝓝 sample.base) := invSite ▸ invReg.continuousAt
  apply ContDiffAt.contDiffWithinAt
  apply ((invSite.symm ▸ sampleReg).comp site invReg).congr_of_eventuallyEq
  filter_upwards [tend recover, right] with pos recovers cancels
  exact (congrArg patch.chart cancels.symm).trans recovers

end Cartan.RoundRegularSchauderAtlas
