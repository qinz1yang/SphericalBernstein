import Cartan.Lib.PhysicalMeridianRayData
import Cartan.Lib.PhysicalChamberAreaBlade
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalMeridianRayRank

open PhysicalMeridianRayData PhysicalChamberForms PhysicalSignedTube PhysicalSectionRealization PhysicalChamberJets

private theorem section_normalPoint (dim : ℕ) (point normal : Vec 4) (offset : ℝ) :
    Polar.sectionPoint dim (Round.normalPoint point normal offset) =
      Round.normalPoint (Polar.sectionPoint dim point) (Polar.sectionPoint dim normal) offset := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun index => ?_) (fun index => ?_) index
  · by_cases zero : index.val = 0 <;> simp [Polar.sectionPoint, Round.normalPoint, Round.join, zero]
  · fin_cases index <;> simp [Polar.sectionPoint, Round.normalPoint, Round.join]

private theorem base_rank {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber) :
    Function.Injective (fderiv ℝ (Function.uncurry (physicalPoint center)) site) := by
  obtain ⟨lower, upper, lo, _, compare⟩ := bounds.comparison
  have positiveCos : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2]⟩
  have sourcePos : 0 < sourceDensity dim site.1 site.2 := by
    unfold sourceDensity
    have := PhysicalChamberOrbitSigns.sin_beta_pos member.1
    have := PhysicalChamberOrbitSigns.cos_beta_pos member.1
    positivity
  have positive := lt_of_lt_of_le (mul_pos lo sourcePos) (compare site.1 site.2 member).1
  have rank : (Matrix.gram ℝ (fun index => derivAxis index (physicalPoint center) site.1 site.2)).det ≠ 0 := by
    intro zero
    change 0 < √(Matrix.gram ℝ _).det * _ * _ at positive
    rw [zero, Real.sqrt_zero, zero_mul, zero_mul] at positive
    exact positive.false
  apply (PhysicalChamberAreaBlade.det_ne_zero_iff _).mp
  simpa only [axis_eq_fderiv ((section_contDiffAt tube member).differentiableAt (by decide))] using rank

private theorem self_rank_iff {front back : Type*} [NormedAddCommGroup front] [NormedSpace ℝ front]
    [NormedAddCommGroup back] [NormedSpace ℝ back] (field : front → back) (point : front) :
    Function.Injective (mfderiv 𝓘(ℝ, front) 𝓘(ℝ, back) field point) ↔ Function.Injective (fderiv ℝ field point) := by
  rw [mfderiv_eq_fderiv]
  rfl

theorem exists_chamberRay {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) : Nonempty (ChamberRay dim center) := by
  obtain ⟨parametrize, embedding, covers, realizes, normalSmooth, _, fullRank⟩ := tube.parametrization
  let base := fun foot : Sphere (dim + 4) => (parametrize foot).val
  let sample := base ∘ sourceFoot dim
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let lift := Prod.map (sourceFoot dim) (id : ℝ → ℝ)
  let ambient := rayMap parametrize normal ∘ lift
  let ray := readSection dim ∘ ambient
  have footSmooth := (sourceFoot_smooth dim).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)
  have baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 base :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp (embedding.contMDiff.of_le (by norm_num))
  have rawSmooth : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 (rayMap parametrize normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (baseSmooth.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalSmooth.comp contMDiff_fst))
  have firstSmooth : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) 3 Prod.fst := contDiff_fst.contMDiff
  have lastSmooth : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) 3 Prod.snd := contDiff_snd.contMDiff
  have liftSmooth : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) model 3 lift := (footSmooth.comp firstSmooth).prodMk lastSmooth
  have ambientSmooth : ContDiff ℝ 3 ambient := contMDiff_iff_contDiff.mp (rawSmooth.comp liftSmooth)
  have raySmooth : ContDiff ℝ 2 ray := (readSection_smooth dim).of_le (by norm_num) |>.comp (ambientSmooth.of_le (by norm_num))
  have sampleEq (site : ℝ × ℝ) (member : site ∈ chamber) :
      sample site = Polar.sectionPoint dim (physicalPoint center site.1 site.2) := by
    have foot := realizes site.1 (PhysicalChamberOrbitSigns.mem_box member).1 site.2
      (PhysicalChamberOrbitSigns.mem_box member).2 1 (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim site) rfl
    simpa only [sample, base, Function.comp_apply, action_identity, meridian_eq_section] using foot
  have normalEq (site : ℝ × ℝ) (member : site ∈ chamber) :
      normal (sample site) = Polar.sectionPoint dim (compactNormal (physicalPoint center) site.1 site.2) := by
    rw [sampleEq site member, ← meridian_eq_section, tube.sectionNormal _ _ member _ (sectionAxis_unit dim), meridian_eq_section]
  have ambientEq (site : ℝ × ℝ) (member : site ∈ chamber) (offset : ℝ) : ambient (site, offset) =
      Polar.sectionPoint dim (Round.normalPoint (physicalPoint center site.1 site.2)
        (compactNormal (physicalPoint center) site.1 site.2) offset) := by
    change Round.normalPoint (sample site) (normal (sample site)) offset = _
    rw [normalEq site member, sampleEq site member, section_normalPoint]
  refine ⟨⟨sample, ray, (contMDiff_iff_contDiff.mp (baseSmooth.comp footSmooth)).of_le (by norm_num), raySmooth,
    fun site => ⟨parametrize (sourceFoot dim site), covers ▸ mem_range_self _, rfl⟩, sampleEq,
    fun site member offset => (congrArg (readSection dim) (ambientEq site member offset)).trans (read_sectionPoint ..), ?_⟩⟩
  intro site member offset inside
  have footRank : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim + 4)) (sourceFoot dim) site) := by
    let readBase := readSection dim ∘ base
    have agrees : readBase ∘ sourceFoot dim =ᶠ[𝓝 site] Function.uncurry (physicalPoint center) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
      exact (congrArg (readSection dim) (sampleEq arg harg)).trans (read_sectionPoint ..)
    have rank := base_rank tube bounds member
    rw [← agrees.fderiv_eq, ← self_rank_iff, mfderiv_comp site
      (((readSection_smooth dim).contMDiff.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).comp baseSmooth |>.mdifferentiableAt (by decide))
      (footSmooth.mdifferentiableAt (by decide))] at rank
    exact fun _ _ equal => rank (by simp only [ContinuousLinearMap.comp_apply, equal])
  have liftRank : Function.Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) model lift (site, offset)) := by
    change Function.Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ))
      (fun arg => ((sourceFoot dim ∘ Prod.fst) arg, arg.2)) (site, offset))
    rw [mfderiv_prodMk ((footSmooth.comp firstSmooth).mdifferentiableAt (by decide)) (lastSmooth.mdifferentiableAt (by decide)),
      mfderiv_comp _ (footSmooth.mdifferentiableAt (by decide)) (firstSmooth.mdifferentiableAt (by decide)),
      mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
    intro first second he
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim + 4)) (sourceFoot dim) site first.1, first.2) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim + 4)) (sourceFoot dim) site second.1, second.2) at he
    exact Prod.ext (footRank (Prod.mk.inj he).1) (Prod.mk.inj he).2
  have ambientRank : Function.Injective (fderiv ℝ ambient (site, offset)) := by
    rw [← self_rank_iff]
    dsimp only [ambient]
    rw [mfderiv_comp _ (rawSmooth.mdifferentiableAt (by decide)) (liftSmooth.mdifferentiableAt (by decide))]
    exact (fullRank _ ⟨mem_univ _, abs_le.mp inside⟩).comp liftRank
  have agrees : (Polar.sectionPoint dim ∘ ray) =ᶠ[𝓝 (site, offset)] ambient := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds member)] with arg harg
    change Polar.sectionPoint dim (readSection dim (ambient (arg.1, arg.2))) = ambient (arg.1, arg.2)
    rw [ambientEq arg.1 harg arg.2, read_sectionPoint]
  rw [← agrees.fderiv_eq, fderiv_comp _ ((Polar.contDiff_sectionPoint dim).differentiable (by decide)).differentiableAt
    ((raySmooth.differentiable (by decide)).differentiableAt)] at ambientRank
  exact fun _ _ equal => ambientRank (by simp only [ContinuousLinearMap.comp_apply, equal])

end Cartan.PhysicalMeridianRayRank
