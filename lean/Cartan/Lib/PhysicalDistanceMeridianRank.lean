import Cartan.Lib.PhysicalDistanceVariationExtension
import Cartan.Lib.PhysicalVariationMeridian
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace Cartan.PhysicalDistanceMeridianRank

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalChamberJets PhysicalSectionRealization PhysicalSignedTube

theorem center_density_pos {dim : ℕ} {center : PhysicalCenter} (bounds : ChamberBounds dim center)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) : 0 < (geometry dim center pair.1 pair.2).density := by
  obtain ⟨lower, _, lowerPos, _, comparison⟩ := bounds.comparison
  have sine := PhysicalChamberOrbitSigns.sin_beta_pos member.1
  have cosine := PhysicalChamberOrbitSigns.cos_beta_pos member.1
  have cosThree : 0 < Real.cos (3 * pair.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2]⟩
  have positive : 0 < lower * sourceDensity dim pair.1 pair.2 := by unfold sourceDensity; positivity
  exact positive.trans_le (comparison pair.1 pair.2 member).1

private theorem center_rank {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    Function.Injective (fderiv ℝ (Function.uncurry (physicalPoint center)) pair) := by
  let tangent := fun index => derivAxis index (physicalPoint center) pair.1 pair.2
  have det : (Matrix.gram ℝ tangent).det ≠ 0 := by
    intro zeroEq
    have positive := center_density_pos bounds member
    change 0 < √(Matrix.gram ℝ tangent).det * _ * _ at positive
    simp [zeroEq] at positive
  have lin := (linearIndependent_iff_injective_fintypeLinearCombination.mp
    (Matrix.linearIndependent_of_det_gram_ne_zero det))
  have diff := (section_contDiffAt tube member).differentiableAt (by norm_num)
  have coeff (vector : ℝ × ℝ) : Fintype.linearCombination ℝ tangent ![vector.1, vector.2] =
      fderiv ℝ (Function.uncurry (physicalPoint center)) pair vector := by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      tangent, axis_eq_fderiv diff, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [axis]
  intro left right equal
  have same := lin ((coeff left).trans (equal.trans (coeff right).symm))
  exact Prod.ext (congrFun same 0) (congrFun same 1)

private theorem section_normalPoint (dim : ℕ) (pos nor : Vec 4) (angle : ℝ) :
    Polar.sectionPoint dim (Round.normalPoint pos nor angle) =
      Round.normalPoint (Polar.sectionPoint dim pos) (Polar.sectionPoint dim nor) angle := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun slot => ?_) (fun slot => ?_) index
  · by_cases same : slot.val = 0 <;> simp [Polar.sectionPoint, Round.join, Round.normalPoint, same]
  · fin_cases slot <;> simp [Polar.sectionPoint, Round.join, Round.normalPoint]

theorem displaced_metric_posDef {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {height : Height dim} (regular : ContDiff ℝ 2 height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber)
    (short : |sectionHeight dim center height pair.1 pair.2| ≤ 1 / 1024) :
    (physicalGeometry dim (displacedSection dim center height) pair.1 pair.2).metric.PosDef := by
  obtain ⟨parametrize, embedding, _, realizes, normalReg, _, fullRank⟩ := tube.parametrization
  let model := 𝓘(ℝ, ℝ × ℝ)
  let tubeModel := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let ambient := fun foot : Sphere (dim + 4) => (parametrize foot).val
  have ambientReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 ambient :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp (embedding.contMDiff.of_le (by norm_num))
  have footEq (pos : ℝ × ℝ) (inside : pos ∈ chamber) : ambient (sourceFoot dim pos) =
      Polar.sectionPoint dim (physicalPoint center pos.1 pos.2) := by
    have box := PhysicalChamberOrbitSigns.mem_box inside
    exact (realizes pos.1 box.1 pos.2 box.2 1 (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim pos) rfl).trans
      ((action_identity _).trans (meridian_eq_section ..))
  let readBase := readSection dim ∘ ambient
  have baseEq : readBase ∘ sourceFoot dim =ᶠ[𝓝 pair] Function.uncurry (physicalPoint center) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pos inside
    simp [readBase, footEq pos inside, read_sectionPoint, Function.uncurry]
  have injectBase : Function.Injective (fderiv ℝ (readBase ∘ sourceFoot dim) pair) := by
    rw [baseEq.fderiv_eq]
    exact center_rank tube bounds member
  have injectComp : Function.Injective (mfderiv model 𝓘(ℝ, Vec 4) (readBase ∘ sourceFoot dim) pair) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace _).symm.injective.comp (injectBase.comp (NormedSpace.fromTangentSpace _).injective)
  have footDiff := (sourceFoot_smooth dim).mdifferentiableAt (x := pair) (by decide)
  have baseDiff : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec 4) readBase (sourceFoot dim pair) :=
    ((readSection_smooth dim).contMDiff.mdifferentiableAt (by decide)).comp _ (ambientReg.mdifferentiableAt (by decide))
  rw [mfderiv_comp pair baseDiff footDiff] at injectComp
  have footInj : Function.Injective (mfderiv model (𝓡 (dim + 4)) (sourceFoot dim) pair) := by
    intro left right eqv
    apply injectComp
    exact congrArg (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec 4) readBase (sourceFoot dim pair)) eqv
  let angle := fun pos => height (ambient (sourceFoot dim pos))
  let lift := fun pos => (sourceFoot dim pos, angle pos)
  have angleDiff : MDifferentiableAt model 𝓘(ℝ, ℝ) angle pair := (regular.contMDiff.mdifferentiableAt (by decide)).comp _
    ((ambientReg.mdifferentiableAt (by decide)).comp _ footDiff)
  have liftDiff : MDifferentiableAt model tubeModel lift pair := footDiff.prodMk angleDiff
  have liftInj : Function.Injective (mfderiv model tubeModel lift pair) := by
    rw [show mfderiv model tubeModel lift pair = _ from mfderiv_prodMk footDiff angleDiff]
    intro left right eqv
    exact footInj (congrArg Prod.fst eqv)
  have rayReg : ContMDiff tubeModel 𝓘(ℝ, Vec (dim + 6)) 3 (rayMap parametrize normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (ambientReg.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalReg.comp contMDiff_fst))
  have slab : angle pair ∈ Icc (-(1 / 1024 : ℝ)) (1 / 1024) := by
    simpa [angle, footEq pair member, sectionHeight] using abs_le.mp short
  have inj : Function.Injective (fderiv ℝ (rayMap parametrize normal ∘ lift) pair) := by
    apply RoundVar.injective_of_mfderiv_eq
    rw [mfderiv_comp pair (rayReg.mdifferentiableAt (by decide)) liftDiff]
    exact (fullRank (lift pair) ⟨mem_univ _, slab⟩).comp liftInj
  let graph := Function.uncurry (displacedSection dim center height)
  have eqGraph : rayMap parametrize normal ∘ lift =ᶠ[𝓝 pair] Polar.sectionPoint dim ∘ graph := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pos inside
    have nor := tube.sectionNormal _ _ inside _ (sectionAxis_unit dim)
    rw [meridian_eq_section, meridian_eq_section] at nor
    change Round.normalPoint (ambient (sourceFoot dim pos)) (normal (ambient (sourceFoot dim pos)))
      (height (ambient (sourceFoot dim pos))) = Polar.sectionPoint dim (displacedSection dim center height pos.1 pos.2)
    rw [footEq pos inside, nor, displacedSection, section_normalPoint]
    rfl
  obtain ⟨plot, plotReg, heq⟩ := PhysicalDistanceVariationExtension.displaced_extension (height := height) (test := 0)
    tube regular (contDiff_const : ContDiff ℝ 2 (0 : Height dim))
  have graphDiff : DifferentiableAt ℝ graph pair := by
    apply (((plotReg.differentiable (by decide) (0, pair)).comp pair (hasFDerivAt_prodMk_right 0 pair).differentiableAt)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pos inside
    simpa [graph, Function.uncurry] using (heq 0 pos inside).symm
  rw [eqGraph.fderiv_eq, fderiv_comp pair ((Polar.contDiff_sectionPoint dim).differentiable (by decide) _) graphDiff] at inj
  have injGraph : Function.Injective (fderiv ℝ graph pair) := by
    intro left right eqv
    apply inj
    simp only [ContinuousLinearMap.comp_apply, eqv]
  have independent : LinearIndependent ℝ axis := by
    rw [linearIndependent_fin2]
    refine ⟨by simp [axis], fun coeff eqv => ?_⟩
    simpa [axis] using congrArg Prod.fst eqv
  apply Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) (v := fun index => derivAxis index _ pair.1 pair.2)
  simp only [axis_eq_fderiv graphDiff]
  change LinearIndependent ℝ ((fderiv ℝ graph pair).toLinearMap ∘ axis)
  exact independent.map'
    (fderiv ℝ graph pair).toLinearMap (LinearMap.ker_eq_bot_of_injective injGraph)

end Cartan.PhysicalDistanceMeridianRank
