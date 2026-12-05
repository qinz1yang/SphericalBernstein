import Cartan.Lib.InteriorHolderJetCompactness
import Cartan.Lib.SignedNormalHolderChart

noncomputable section

open Set Filter Topology

namespace Cartan.SignedCollarJetSubsequence

open InteriorHolderJetCompactness SignedNormalHolderChart PhysicalHolderJetBounds

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} (collar : Collar dim surface)

private theorem jet_zero_off_support (height : collar.sections 2) {point : Vec (dim + 6)}
    (outside : point ∉ tsupport collar.cutoff) : secondJet (collar.rep height) point = 0 := by
  have fixed : collar.rep height = collar.cutoff * (collar.rep height ∘ collar.foot) :=
    funext height.property.2
  have supported : tsupport (collar.rep height) ⊆ tsupport collar.cutoff := calc
    _ = tsupport (collar.cutoff * (collar.rep height ∘ collar.foot)) := congrArg tsupport fixed
    _ ⊆ _ := tsupport_mul_subset_left
  have off : point ∉ tsupport (collar.rep height) := fun here => outside (supported here)
  have offSlope : point ∉ tsupport (fderiv ℝ (collar.rep height)) :=
    fun here => off (tsupport_fderiv_subset ℝ here)
  simp only [secondJet, image_eq_zero_of_notMem_tsupport off, fderiv_of_notMem_tsupport ℝ off,
    fderiv_of_notMem_tsupport ℝ offSlope]
  rfl

theorem uniform_section_two_jets (heights : ℕ → collar.sections 2) {bound : ℝ}
    (bounded : ∀ index, ‖heights index‖ ≤ bound) :
    ∃ (subseq : ℕ → ℕ) (height : collar.sections 2), StrictMono subseq ∧
      TendstoUniformlyOn (fun index => secondJet (collar.rep (heights (subseq index))))
        (secondJet (collar.rep height)) atTop univ := by
  classical
  let fields := fun index => collar.rep (heights index)
  have control (index : ℕ) : PhysicalDistanceSchauder.jetBound dim 2 bound (fields index) := by
    have estimate := jetBound_norm (heights index).val
    refine ⟨estimate.regular, fun degree allowed point member =>
      (estimate.bounded degree allowed point member).trans (bounded index), ?_⟩
    intro left leftIn right rightIn
    exact (estimate.holder left leftIn right rightIn).trans
      (mul_le_mul_of_nonneg_right (bounded index) (Real.rpow_nonneg (norm_nonneg _) _))
  have regular (index : ℕ) : ContDiff ℝ 2 (fields index) := contDiffOn_univ.mp (control index).regular
  obtain ⟨subseq, localLimit, strict, _, onSupport⟩ := exists_uniform_jet_subsequence
    (by norm_num : (0 : ℝ) < 1 / 8) ((norm_nonneg _).trans (bounded 0))
    isOpen_univ (convex_univ : Convex ℝ (univ : Set (Vec (dim + 6))))
    collar.compactCutoff (subset_univ _) control
  let limit (point : Vec (dim + 6)) := if point ∈ tsupport collar.cutoff then localLimit point else 0
  have uniformAll : TendstoUniformlyOn (fun index => secondJet (fields (subseq index))) limit atTop univ := by
    intro entourage memberEntourage
    filter_upwards [onSupport entourage memberEntourage] with index near
    intro point _
    by_cases member : point ∈ tsupport collar.cutoff
    · simpa only [limit, if_pos member] using near point member
    · simpa only [limit, if_neg member, fields, jet_zero_off_support collar _ member] using
        (refl_mem_uniformity (x := (0 : SecondJet (dim + 6))) memberEntourage)
  have limitContinuous : ContinuousOn limit univ := by
    apply uniformAll.continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro index
    have smooth := regular (subseq index)
    have firstSmooth := smooth.fderiv_right (m := 1) (by decide)
    exact ((smooth.continuous.prodMk firstSmooth.continuous).prodMk
      (firstSmooth.fderiv_right (m := 0) (by decide)).continuous).continuousOn
  obtain ⟨estimate, slope⟩ := holder_bound_of_uniform_jets isOpen_univ
    (fun index => control (subseq index)) limitContinuous uniformAll
  let field := fun point => (limit point).1.1
  have valueConv (point : Vec (dim + 6)) : Tendsto (fun index => fields (subseq index) point)
      atTop (𝓝 (field point)) := (uniformAll.tendsto_at (mem_univ point)).fst_nhds.fst_nhds
  have firstPair := uniformContinuous_fst.comp_tendstoUniformlyOn uniformAll
  have slopeConv := uniformContinuous_snd.comp_tendstoUniformlyOn firstPair
  have hessConv := uniformContinuous_snd.comp_tendstoUniformlyOn uniformAll
  have slopeEq : fderiv ℝ field = fun point => (limit point).1.2 :=
    funext fun point => slope (mem_univ point)
  have hessEq (point : Vec (dim + 6)) : fderiv ℝ (fderiv ℝ field) point = (limit point).2 := by
    rw [slopeEq]
    exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hessConv (fun index place _ =>
      (((regular (subseq index)).fderiv_right (m := 1) (by decide)).differentiable (by decide) place).hasFDerivAt)
      (fun place _ => slopeConv.tendsto_at (mem_univ place)) (mem_univ point)).fderiv
  have jetEq : secondJet field = limit := funext fun point =>
    Prod.ext (Prod.ext rfl (congrFun slopeEq point)) (hessEq point)
  obtain ⟨ambient, repEq, _⟩ := ambient_of_jetBound (dim := dim) estimate
  have represents : valueMap ambient = field := repEq
  have member : ambient ∈ collar.sections 2 := by
    change FoldedGateNormalChart.SignedOn dim surface (valueMap ambient) ∧
      ∀ point, valueMap ambient point = collar.cutoff point * valueMap ambient (collar.foot point)
    rw [represents]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro rotation orthogonal point here
      exact tendsto_nhds_unique (valueConv _) ((valueConv point).congr fun index =>
        ((heights (subseq index)).property.1.1 rotation orthogonal point here).symm)
    · intro point here
      exact tendsto_nhds_unique (valueConv _) ((valueConv point).neg.congr fun index =>
        ((heights (subseq index)).property.1.2 point here).symm)
    · intro point
      exact tendsto_nhds_unique (valueConv point)
        (((valueConv (collar.foot point)).const_mul (collar.cutoff point)).congr fun index =>
          ((heights (subseq index)).property.2 point).symm)
  refine ⟨subseq, ⟨ambient, member⟩, strict, ?_⟩
  change TendstoUniformlyOn _ (secondJet (valueMap ambient)) atTop univ
  rwa [represents, jetEq]

end Cartan.SignedCollarJetSubsequence
