import Cartan.Lib.RoundSignedJacobiWeakAction
import Cartan.Lib.PhysicalCenterLiftedLoad
import Cartan.Lib.SignedOrbitHolderAverage

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.RoundSignedJacobiProjectedTest

open FoldedGateNormalChart SignedNormalHolderChart PhysicalPolarTestAverage
open PhysicalHessianEnergyCore PhysicalSchauderVariation
open PhysicalSchauderAtlas (ball Atlas)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}

def surfaceIntegral (surface : Set (Sphere (dim + 5))) (field : Vec (dim + 6) → ℝ) : ℝ :=
  ∫ point in Round.inSpace surface, field point ∂μH[((dim + 4 : ℕ) : ℝ)]

theorem integral_invariant {move : Vec (dim + 6) → Vec (dim + 6)} (iso : Isometry move)
    (image : move '' Round.inSpace surface = Round.inSpace surface) (closed : IsClosed (Round.inSpace surface))
    (field : Vec (dim + 6) → ℝ) : surfaceIntegral surface (field ∘ move) = surfaceIntegral surface field := by
  let carrier := Round.inSpace surface
  let haus := (μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim + 6)))
  have pre : move ⁻¹' carrier = carrier := (congrArg (preimage move) image.symm).trans (preimage_image_eq _ iso.injective)
  have within : carrier ⊆ range move := image.symm.subset.trans (image_subset_range move carrier)
  have preserves : MeasurePreserving move (haus.restrict carrier) (haus.restrict carrier) := by
    refine ⟨iso.continuous.measurable, ?_⟩
    calc
      _ = (haus.map move).restrict carrier := by rw [Measure.restrict_map iso.continuous.measurable closed.measurableSet, pre]
      _ = _ := by rw [show haus.map move = haus.restrict (range move) from iso.map_hausdorffMeasure (Or.inl (by positivity)),
                         Measure.restrict_restrict closed.measurableSet, inter_eq_left.mpr within]
  exact preserves.integral_comp iso.isClosedEmbedding.measurableEmbedding field

theorem integral_projected (signed : SignedHypersurface dim surface normal) (atlas : Atlas (dim + 4) (dim + 6) (Round.inSpace surface))
    {field test : Vec (dim + 6) → ℝ} (regular : ContinuousOn field (Round.inSpace surface))
    (law : SignedOn dim surface field) (smooth : ContDiff ℝ 2 test) :
    surfaceIntegral surface (fun point => field point * projected test point) =
      surfaceIntegral surface (fun point => field point * test point) := by
  let carrier := Round.inSpace surface
  have compact : IsCompact carrier := signed.closed.2.1.image continuous_subtype_val
  let : CompactSpace carrier := isCompact_iff_compactSpace.mp compact
  let haus := (μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim + 6)))
  let measure := haus.comap (Subtype.val : carrier → Vec (dim + 6))
  let : IsFiniteMeasure measure := by
    constructor
    change haus.comap _ univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe compact.measurableSet).comap_apply, image_univ, Subtype.range_coe]
    exact SchauderAtlasIntrinsicGeometry.hausdorff_finite_carrier atlas
  have fieldCont : Continuous (fun point : carrier => field point.val) := continuousOn_iff_continuous_domRestrict.mp regular
  have transfer (func : Vec (dim + 6) → ℝ) : (∫ point : carrier, func point.val ∂measure) = surfaceIntegral surface func :=
    integral_subtype_comap compact.measurableSet func
  let odd := oddPart test
  have oddCont : Continuous odd := (oddPart_regular smooth).continuous
  have rot (element : Group dim) :
      (∫ point : carrier, field point.val * odd (operator element point.val) ∂measure) =
        ∫ point : carrier, field point.val * odd point.val ∂measure := by
    calc
      _ = ∫ point : carrier, field (operator element point.val) * odd (operator element point.val) ∂measure :=
        integral_congr_ae (Eventually.of_forall fun point => congrArg (· * odd (operator element point.val))
          (law.1 element.1 element.2 point.val point.property).symm)
      _ = _ := (transfer ((fun point => field point * odd point) ∘ operator element)).trans
        ((integral_invariant (Polar.actLinearIsometry element.1 element.2).isometry (signed.invariantImage ..) compact.isClosed _).trans (transfer _).symm)
  have reflected : reflection dim '' carrier = carrier := by
    calc
      _ = Subtype.val '' (sigma '' surface) := by simp only [carrier, Round.inSpace, image_image]; rfl
      _ = carrier := by rw [signed.reflectedImage]; rfl
  let reflectedTest := fun point => -test (reflection dim point)
  have reflectCont : Continuous reflectedTest := (smooth.continuous.comp (reflection dim).continuous).neg
  have reflEq : (∫ point : carrier, field point.val * reflectedTest point.val ∂measure) =
      ∫ point : carrier, field point.val * test point.val ∂measure := by
    calc
      _ = ∫ point : carrier, field (reflection dim point.val) * test (reflection dim point.val) ∂measure := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by simp [reflectedTest, law.2 _ point.property]
      _ = _ := (transfer ((fun point => field point * test point) ∘ reflection dim)).trans
        ((integral_invariant (reflection dim).isometry reflected compact.isClosed _).trans (transfer _).symm)
  let family := fun pair : carrier × Group dim => field pair.1.val * odd (operator pair.2 pair.1.val)
  have continuousFamily : Continuous family := (fieldCont.comp continuous_fst).mul (oddCont.comp
    (((continuous_operator dim).comp continuous_snd).clm_apply (continuous_subtype_val.comp continuous_fst)))
  have integrable : Integrable family (measure.prod (mass dim)) := continuousFamily.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← transfer, ← transfer]
  calc
    _ = ∫ point : carrier, ∫ element, family (point, element) ∂mass dim ∂measure :=
      integral_congr_ae (Eventually.of_forall fun _ => (integral_const_mul ..).symm)
    _ = ∫ element, ∫ point : carrier, family (point, element) ∂measure ∂mass dim := integral_integral_swap integrable
    _ = ∫ point : carrier, field point.val * odd point.val ∂measure := by
      simp_rw [show ∀ element, (∫ point : carrier, family (point, element) ∂measure) = _ from rot]
      simp
    _ = _ := by
      have bound {func : Vec (dim + 6) → ℝ} (hc : Continuous func) : Integrable (fun point : carrier => field point.val * func point.val) measure :=
        (fieldCont.mul (hc.comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        _ = ∫ point : carrier, (1 / 2 : ℝ) * (field point.val * test point.val + field point.val * reflectedTest point.val) ∂measure :=
          integral_congr_ae (Eventually.of_forall fun _ => by dsimp [odd, oddPart, reflectedTest]; ring)
        _ = _ := by rw [integral_const_mul, integral_add (bound smooth.continuous) (bound reflectCont), reflEq]; ring

theorem lift_smooth_probe {size ambient : ℕ} {carrier : Set (Vec ambient)}
    (patch : PhysicalSchauderAtlas.Patch size ambient carrier) {probe : Vec size → ℝ} (test : BallProbe probe) :
    ∃ extension, ContDiff ℝ ∞ extension ∧ LiftsTest carrier patch.chart (ball size 2) probe extension := by
  obtain ⟨region, regionOpen, chartImage⟩ := patch.image
  have balls : ball size 2 ⊆ ball size 3 := Metric.ball_subset_ball (by norm_num)
  have supportInChart := test.2.2.trans balls
  have compactImage : IsCompact (patch.chart '' tsupport probe) := test.2.1.image_of_continuousOn (patch.regular.continuousOn.mono supportInChart)
  have imageIn : patch.chart '' tsupport probe ⊆ region := (image_mono supportInChart).trans (chartImage ▸ inter_subset_right)
  obtain ⟨weight, weightRegular, _, weightSupport, weightOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) regionOpen compactImage.isClosed imageIn
  refine ⟨fun point => weight point * probe (patch.project (point - patch.origin)),
    weightRegular.mul (test.1.comp (patch.project.contDiff.comp (contDiff_id.sub contDiff_const))), ?_, ?_⟩
  · intro site hs
    change weight _ * probe _ = _
    rw [patch.leftInverse site (balls hs)]
    by_cases zero : probe site = 0
    · rw [zero, mul_zero]
    · rw [(weightOne _).mp ⟨site, subset_tsupport probe zero, rfl⟩, one_mul]
  · intro point member outside
    change weight point * probe _ = 0
    by_cases inRegion : point ∈ region
    · obtain ⟨site, hs, rfl⟩ : point ∈ patch.chart '' ball size 3 := chartImage ▸ ⟨member, inRegion⟩
      rw [patch.leftInverse site hs]
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hp => outside ⟨site, test.2.2 hp, rfl⟩))
    · rw [notMem_support.mp (show point ∉ support weight from weightSupport ▸ inRegion), zero_mul]

theorem section_of_smooth_trace (signed : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    (test : Vec (dim + 6) → ℝ) (smooth : ContDiff ℝ ∞ test) (law : SignedOn dim surface test) :
    ∃ height : collar.sections 2, EqOn (collar.rep height) test (Round.inSpace surface) := by
  let extension := fun point => collar.cutoff point * test (collar.foot point)
  have smoothExt : ContDiff ℝ ∞ extension := collar.cutoffSmooth.mul (smooth.comp collar.footSmooth)
  have compact : HasCompactSupport extension := collar.compactCutoff.mul_right
  obtain ⟨cap, bound⟩ := PhysicalHolderLocalization.compact_local_jetBound (order := 2)
    (DivergenceJets.localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) (smoothExt.of_le (by simp)).contDiffOn) compact
  have agrees : EqOn extension test (Round.inSpace surface) := fun point member => by
    change collar.cutoff point * test (collar.foot point) = test point
    rw [(collar.fixes _ member).1, (collar.fixes _ member).2, one_mul]
  obtain ⟨height, rep⟩ := RoundSignedJacobiWeakSections.section_of_trace signed collar le_rfl
    (SignedGraphResidualReadout.signedOn_congr signed agrees law) bound
  exact ⟨height, rep.trans agrees⟩

def scale (dim : ℕ) := -(PatchHausdorffArea.normalization (dim + 4) : ℝ) / Real.exp (-1 / 2)

theorem scale_ne (dim : ℕ) : scale dim ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (NNReal.coe_pos.mpr (PatchHausdorffArea.normalization_pos _)).ne') (Real.exp_ne_zero _)

theorem probe_section (signed : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    (atlas : Atlas (dim + 4) (dim + 6) (Round.inSpace surface)) (index : Fin atlas.count)
    {probe : Vec (dim + 4) → ℝ} (test : BallProbe probe) :
    ∃ height : collar.sections 2, ∀ load : collar.sections 0,
      surfaceIntegral surface (fun point => collar.rep load point * collar.rep height point) =
        scale dim * ballLoad (RoundSignedJacobiBallData.rhs (atlas.patch index).chart (collar.rep load)) probe := by
  let patch := atlas.patch index
  let piece := ball (dim + 4) 2
  have sub : piece ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have inside : patch.chart '' piece ⊆ Round.inSpace surface := image_subset_iff.mpr fun _ hs => SchauderShortGraphPatchGeometry.chart_mem patch (sub hs)
  obtain ⟨extension, smooth, lifts⟩ := lift_smooth_probe patch test
  obtain ⟨height, rep⟩ := section_of_smooth_trace signed collar (projected extension) (SignedOrbitHolderAverage.smooth smooth)
    (SignedOrbitHolderAverage.signed surface extension)
  refine ⟨height, fun load => ?_⟩
  let field := collar.rep load
  have regular : Continuous field := (contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm load.val).regular).continuous
  have projectedEq : surfaceIntegral surface (fun point => field point * collar.rep height point) =
      surfaceIntegral surface (fun point => field point * projected extension point) :=
    setIntegral_congr_fun (signed.closed.2.1.image continuous_subtype_val).measurableSet fun point member => congrArg (field point * ·) (rep member)
  rw [show surfaceIntegral surface (fun point => collar.rep load point * collar.rep height point) = _ from projectedEq,
    integral_projected signed atlas regular.continuousOn load.property.1 (smooth.of_le (by simp))]
  unfold surfaceIntegral
  have carrierMeas : MeasurableSet (Round.inSpace surface) := (signed.closed.2.1.image continuous_subtype_val).measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun point => field point * extension point) carrierMeas inside
    (fun point member => by rw [lifts.2 point member.1 member.2, mul_zero]),
    PhysicalCenterLiftedLoad.chart_integral (field := fun point => field point * extension point) (piece := piece) Metric.isOpen_ball.measurableSet
      (fun site hs => (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (sub hs))).of_le (by decide))
      (fun _ hs => PhysicalCenterLiftedLoad.patch_rank patch (sub hs)) ((SchauderShortGraphPatchGeometry.chart_inj patch).mono sub)
      (regular.mul smooth.continuous).continuousOn, ← integral_const_mul, ballLoad, ← integral_const_mul]
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro site hs
  have sphere := NormalTube.sphere_of_mem (inside ⟨site, hs, rfl⟩)
  dsimp only [RoundSignedJacobiBallData.rhs, GaussianSection.gaussDensity, scale]
  rw [show extension (patch.chart site) = _ from lifts.1 hs, sphere, one_pow]
  field_simp
  ring

end Cartan.RoundSignedJacobiProjectedTest
