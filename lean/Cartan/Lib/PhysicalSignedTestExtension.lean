import Cartan.Lib.PhysicalGraphHeight
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.PhysicalFaceCoordinates
import Cartan.Lib.PhysicalSignedMassPairing
import Cartan.Lib.BoundarylessFullRankImmersion

noncomputable section

open Set Real Filter Function Manifold Topology
open scoped ContDiff Manifold Topology

namespace Cartan.PhysicalSignedTestExtension

open PhysicalChamberForms PhysicalSignedTube PhysicalDistanceMassForms PhysicalDistanceHomotopy
open PhysicalSignedMassPairing PhysicalSectionRealization PhysicalTrialQuadrature FoldedGraphPresentation

def encode (point : ℝ × ℝ) : ℝ × ℝ := (sin point.1 ^ 2, sin point.1 ^ 3 * sin (3 * point.2))

def decode (site : ℝ × ℝ) : ℝ × ℝ := (arcsin (√site.1), arcsin (site.2 / (√site.1)^3) / 3)

abbrev signedBox := Icc (0 : ℝ) radialEnd ×ˢ Icc (-angleEnd) angleEnd

theorem decode_sample {point : ℝ × ℝ} (hp : point ∈ signedBox) (positive : 0 < point.1) :
    decode (encode point) = point := by
  change point ∈ Icc (0 : ℝ) (π/2) ×ˢ Icc (-(π/6)) (π/6) at hp
  have sine := sin_pos_of_pos_of_lt_pi positive (by linarith [hp.1.2, pi_pos] : point.1 < π)
  simp only [decode, encode, sqrt_sq sine.le, mul_div_cancel_left₀ _ (pow_ne_zero 3 sine.ne'),
    arcsin_sin (by linarith [pi_pos] : -(π/2) ≤ point.1) hp.1.2,
    arcsin_sin (by linarith [hp.2.1] : -(π/2) ≤ 3*point.2) (by linarith [hp.2.2] : 3*point.2 ≤ π/2)]
  ext <;> dsimp <;> ring

theorem decode_regular {point : ℝ × ℝ} (hp : point ∈ chamber) : ContDiffAt ℝ 2 decode (encode point) := by
  have hsin : 0 < sin point.1 := sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2, pi_pos])
  have top {x : ℝ} (hx : 0 < x) (hx' : x < π/2) : sin x < 1 := by
    simpa only [sin_pi_div_two] using sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hx'
  have rs : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => √p.1) (encode point) :=
    contDiffAt_fst.sqrt (by change sin point.1 ^ 2 ≠ 0; positivity)
  have rr : √(encode point).1 = sin point.1 := sqrt_sq hsin.le
  have read : (encode point).2 / (√(encode point).1)^3 = sin (3*point.2) := by
    rw [rr]; exact mul_div_cancel_left₀ _ (pow_ne_zero 3 hsin.ne')
  have ht : 0 < 3*point.2 := by linarith [hp.2.1]
  have ht' : 3*point.2 < π/2 := by linarith [hp.2.2]
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  apply ContDiffAt.prodMk
  · exact (contDiffAt_arcsin (by rw [rr]; linarith) (by rw [rr]; exact (top hp.1.1 hp.1.2).ne)).comp _ rs
  · apply ContDiffAt.div_const
    exact (contDiffAt_arcsin (by rw [read]; linarith) (by rw [read]; exact (top ht ht').ne)).comp _
      (contDiffAt_snd.div (rs.pow 3) (by rw [rr]; positivity))

theorem invariant_test (test : tests) : ∃ field : ℝ × ℝ → ℝ, ContDiff ℝ 2 field ∧
    ∀ point ∈ signedBox, field (encode point) = test.val point := by
  obtain ⟨smooth, support⟩ := PhysicalFaceCoordinates.test_regular test
  have compact : IsCompact (tsupport test.val) := (isCompact_Icc.prod isCompact_Icc : IsCompact closedChamber).of_isClosed_subset
    (isClosed_tsupport _) (support.trans chamber_subset_closed)
  let good := {site | ContDiffAt ℝ 2 decode site}
  have goodOpen : IsOpen good := isOpen_iff_mem_nhds.mpr fun p (h : ContDiffAt ℝ 2 decode p) => h.eventually (by norm_num)
  let carrier := encode '' tsupport test.val
  have contained : carrier ⊆ good := fun _ ⟨_, hp, equal⟩ => equal ▸ decode_regular (support hp)
  have continuousEncode : Continuous encode := by unfold encode; fun_prop
  have closed : IsClosed carrier := (compact.image continuousEncode).isClosed
  obtain ⟨bump, zeroNear, oneNear, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℝ)
    goodOpen.isClosed_compl closed (disjoint_left.mpr (fun _ bad member => bad (contained member))) (n := 2)
  refine ⟨fun p => bump p * test.val (decode p), contDiff_iff_contDiffAt.mpr (fun p => ?_), fun p hp => ?_⟩
  · by_cases member : p ∈ good
    · exact (contMDiff_iff_contDiff.mp bump.contMDiff).contDiffAt.mul ((smooth.of_le (by norm_num)).contDiffAt.comp p member)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [zeroNear.filter_mono (nhds_le_nhdsSet (show p ∈ goodᶜ from member))] with q hq
      simp [hq]
  · by_cases positive : 0 < p.1
    · change bump (encode p) * test.val (decode (encode p)) = test.val p
      rw [decode_sample hp positive]
      by_cases hzero : test.val p = 0
      · simp [hzero]
      · rw [oneNear.self_of_nhdsSet _ (mem_image_of_mem encode (subset_tsupport _ hzero)), one_mul]
    · have hx := le_antisymm (le_of_not_gt positive) hp.1.1
      have zeroAt (z : ℝ) : test.val (0,z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        lt_irrefl 0 (support h).1.1
      rcases p with ⟨x,z⟩
      dsimp at hx; subst x
      simp [encode, decode, zeroAt]

theorem ambient_extension {dim : ℕ} {base : Sphere (dim+4) → Sphere (dim+5)}
    (embedding : IsSmoothEmbedding (𝓡 (dim+4)) (𝓡 (dim+5)) 4 base) {field : Sphere (dim+4) → ℝ}
    (smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 2 field) :
    ∃ height : Vec (dim+6) → ℝ, ContDiff ℝ 2 height ∧ ∀ foot, height (base foot).val = field foot := by
  classical
  let raw := Subtype.val ∘ base
  have emb : Topology.IsEmbedding raw := IsEmbedding.subtypeVal.comp embedding.isEmbedding
  have regular : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 raw :=
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp embedding.contMDiff
  have imm : IsImmersion (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 raw := by
    apply BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by decide) regular
    intro point
    rw [show raw = Subtype.val ∘ base from rfl, mfderiv_comp _
      ((contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := 1)).mdifferentiableAt (by decide))
      (embedding.contMDiff.mdifferentiableAt (by decide))]
    exact (mfderiv_coe_sphere_injective _).comp (embedding.isImmersion.mfderiv_injective (by decide) point)
  let targets := fun y : Vec (dim+6) => {v : ℝ | ∀ foot, raw foot = y → v = field foot}
  have convex (y) : Convex ℝ (targets y) := by
    intro a ha b hb s t _ _ sum foot hfoot
    simp [ha foot hfoot, hb foot hfoot, ← add_mul, sum]
  obtain ⟨extended, agrees⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Vec (dim+6)) convex (n := 2) (by
    intro y
    by_cases mem : y ∈ range raw
    · obtain ⟨foot, rfl⟩ := mem
      let charts := imm.isImmersionAt foot
      have coords (q) (hq : q ∈ charts.domChart.source) : charts.codChart (raw q) = charts.equiv (charts.domChart q, 0) := by
        have hq' : q ∈ (charts.domChart.extend (𝓡 (dim+4))).source := by rwa [OpenPartialHomeomorph.extend_source]
        have hw := charts.writtenInCharts ((charts.domChart.extend _).map_source hq')
        simp only [Function.comp_apply, PartialEquiv.left_inv _ hq'] at hw
        simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
          modelWithCornersSelf_coe, id_eq] using hw
      let recover := fun y => charts.domChart.symm (charts.equiv.symm (charts.codChart y)).1
      let localField := field ∘ recover
      have read (q) (hq : q ∈ charts.domChart.source) : recover (raw q) = q := by
        dsimp only [recover]; rw [coords q hq, ContinuousLinearEquiv.symm_apply_apply, charts.domChart.left_inv hq]
      have baseCoord : (charts.equiv.symm (charts.codChart (raw foot))).1 = charts.domChart foot := by
        rw [coords foot charts.mem_domChart_source, ContinuousLinearEquiv.symm_apply_apply]
      have cod := contMDiffAt_of_mem_maximalAtlas charts.codChart_mem_maximalAtlas charts.mem_codChart_source
      have dom := contMDiffAt_symm_of_mem_maximalAtlas charts.domChart_mem_maximalAtlas
        (baseCoord ▸ charts.domChart.map_source charts.mem_domChart_source :
          (charts.equiv.symm (charts.codChart (raw foot))).1 ∈ charts.domChart.target)
      have coordsSmooth : ContDiffAt ℝ 4 (fun y => (charts.equiv.symm (charts.codChart y)).1) (raw foot) :=
        (charts.equiv.symm.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.mp cod)).fst
      have hs : ContMDiffAt 𝓘(ℝ, Vec (dim+6)) 𝓘(ℝ, ℝ) 2 localField (raw foot) :=
        smooth.contMDiffAt.comp _ ((dom.comp (f := fun y => (charts.equiv.symm (charts.codChart y)).1)
          (raw foot) coordsSmooth.contMDiffAt).of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
      let outside := raw '' charts.domChart.sourceᶜ
      have closed : IsClosed outside := (charts.domChart.open_source.isClosed_compl.isCompact.image emb.continuous).isClosed
      have avoid : raw foot ∈ outsideᶜ := fun ⟨q, bad, equal⟩ => bad (emb.injective equal ▸ charts.mem_domChart_source)
      refine ⟨{z | ContDiffAt ℝ 2 localField z} ∩ outsideᶜ,
        inter_mem ((contMDiffAt_iff_contDiffAt.mp hs).eventually (by norm_num)) (closed.isOpen_compl.mem_nhds avoid), localField,
        fun z h => (show ContDiffAt ℝ 2 localField z from h.1).contMDiffAt.contMDiffWithinAt, ?_⟩
      rintro _ hz q rfl
      exact congrArg field (read q (by by_contra bad; exact hz.2 ⟨q, bad, rfl⟩))
    · exact ⟨(range raw)ᶜ, (isCompact_range emb.continuous).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0, contMDiffOn_const, fun _ outside foot equal => (outside ⟨foot, equal⟩).elim⟩)
  exact ⟨extended, contMDiff_iff_contDiff.mp extended.contMDiff, fun foot => agrees (raw foot) foot rfl⟩

theorem lift_test {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : SignedTube dim center normal) (test : tests) : ∃ height : SignedHeight dim center,
    EqOn (restrictHeight dim center height) test.val chamber := by
  obtain ⟨base, embedded, _, samples, _⟩ := tube.parametrization
  obtain ⟨field, regular, reads⟩ := invariant_test test
  let flip := fun p : ℝ × ℝ => (p.1, -p.2)
  let source := fun p : Vec (dim+5) => field (PhysicalGraphHeight.site p) - field (flip (PhysicalGraphHeight.site p))
  have smoothSite := (PhysicalGraphHeight.site_smooth dim).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have smoothFlip : ContDiff ℝ 2 flip := contDiff_fst.prodMk contDiff_snd.neg
  have smooth : ContDiff ℝ 2 source := (regular.comp smoothSite).sub (regular.comp (smoothFlip.comp smoothSite))
  obtain ⟨ambient, hreg, hsource⟩ := ambient_extension embedded (field := fun foot => source foot.val)
    (smooth.contMDiff.comp (contMDiff_coe_sphere (n := dim+4) (E := Vec (dim+5))))
  let value := fun beta label : ℝ => test.val (beta,label) - test.val (beta,-label)
  have evalSample (beta : ℝ) (hb : beta ∈ Icc 0 radialEnd) (label : ℝ) (hl : label ∈ Icc (-angleEnd) angleEnd)
      (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (axis : Vec dim) (hu : ‖axis‖ = 1) :
      ambient (act rotation 1 (Folded.meridianPoint axis (physicalPoint center beta label))) = value beta label := by
    let rep : Presentation dim := ⟨beta, hb, label, hl, axis, hu, rotation⟩
    obtain ⟨foot, presented⟩ := exists_source rep
    have sample := (PhysicalGraphSampling.presents_iff_sample rep foot).mp presented
    have image := samples beta hb label hl rotation axis hu foot sample
    rw [← image, hsource]
    change field (PhysicalGraphHeight.site foot.val) - field (flip (PhysicalGraphHeight.site foot.val)) = _
    rw [sample, PhysicalGraphHeight.site_sample]
    have opposite : flip (encode (beta,label)) = encode (beta,-label) := by simp [flip, encode]
    change field (encode (beta,label)) - field (flip (encode (beta,label))) = _
    rw [opposite, reads _ ⟨hb, hl⟩, reads _ ⟨hb, by constructor <;> linarith [hl.1, hl.2]⟩]
  have signed : SignedC2 dim center ambient := by
    refine ⟨hreg, ?_, ?_⟩
    · rintro rot orth _ ⟨point, ⟨beta, hb, label, hl, axis, hu, rotation, equal⟩, rfl⟩
      rw [equal, Polar.act_act, mul_one, FoldedOrbitSymmetries.act_meridian, evalSample beta hb label hl _ _
        ((Polar.norm_axial_orthogonal orth axis).trans hu), evalSample beta hb label hl rotation axis hu]
    · rintro _ ⟨point, ⟨beta, hb, label, hl, axis, hu, rotation, equal⟩, rfl⟩
      obtain ⟨turn, mirror⟩ := FoldedReflectionBinding.reflected_meridian axis (physicalPoint center beta label)
      rw [equal, Polar.reflection_act, mirror, Polar.act_act, one_mul, ← PhysicalGraphSampling.point_neg,
        evalSample beta hb (-label) ⟨neg_le_neg hl.2, neg_le.mp hl.1⟩ _ _ hu, evalSample beta hb label hl rotation axis hu]
      simp [value]
  refine ⟨⟨ambient, signed⟩, ?_⟩
  intro p hp
  have hb := chamber_subset_closed hp
  have h := evalSample p.1 hb.1 p.2 ⟨by dsimp [angleEnd]; linarith [hp.2.1, pi_pos], hb.2.2⟩
    1 (sectionAxis dim) (sectionAxis_unit dim)
  rw [action_identity, meridian_eq_section] at h
  have hz : test.val (p.1,-p.2) = 0 := image_eq_zero_of_notMem_tsupport fun supp => by
    have hneg := ((PhysicalFaceCoordinates.test_regular test).2 supp).2.1
    linarith [hp.2.1]
  exact h.trans (by simp [value, hz])

end Cartan.PhysicalSignedTestExtension
