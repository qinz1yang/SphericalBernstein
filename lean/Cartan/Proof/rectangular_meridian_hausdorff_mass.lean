import Cartan.Spec.rectangular_meridian_hausdorff_mass
import Cartan.Lib.MeridianAngularMass

noncomputable section

open Set Function MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Cartan.Proof

open PhysicalChamberForms FoldedEndpointOrbits MeridianProfileLocalization

private def affineSite (scale offset : ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (fun value => scale.1 * value + offset.1) (fun value => scale.2 * value + offset.2)

private def affineLinear (scale : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (scale.1 • ContinuousLinearMap.id ℝ ℝ).prodMap (scale.2 • ContinuousLinearMap.id ℝ ℝ)

private theorem affineLinear_det (scale : ℝ × ℝ) : (affineLinear scale).det = scale.1 * scale.2 := by
  change LinearMap.det ((scale.1 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap
    (scale.2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = _
  simp [LinearMap.det_prodMap]

private theorem affineSite_injective {scale offset : ℝ × ℝ} (betaPos : 0 < scale.1)
    (labelPos : 0 < scale.2) : Injective (affineSite scale offset) := by
  intro first second equal
  exact Prod.ext (mul_left_cancel₀ betaPos.ne' (add_right_cancel (congrArg Prod.fst equal)))
    (mul_left_cancel₀ labelPos.ne' (add_right_cancel (congrArg Prod.snd equal)))

private def pullField (field : Field (Vec 4)) (scale offset : ℝ × ℝ) : Field (Vec 4) :=
  fun beta label => uncurry field (affineSite scale offset (beta, label))

private def axisScale (scale : ℝ × ℝ) (index : Fin 2) : ℝ :=
  if index = 0 then scale.1 else scale.2

private theorem deriv_affine (field : ℝ → Vec 4) (scale offset value : ℝ) :
    deriv (fun input => field (scale * input + offset)) value =
      scale • deriv field (scale * value + offset) := by
  exact (deriv_comp_mul_left scale (fun input => field (input + offset)) value).trans
    (congrArg (scale • ·) (deriv_comp_add_const field offset (scale * value)))

private theorem pull_axis (field : Field (Vec 4)) (scale offset site : ℝ × ℝ) (index : Fin 2) :
    derivAxis index (pullField field scale offset) site.1 site.2 = axisScale scale index •
      derivAxis index field (affineSite scale offset site).1 (affineSite scale offset site).2 := by
  by_cases first : index = 0
  · simp only [derivAxis, axisScale, first, ↓reduceIte]
    exact deriv_affine (fun beta => field beta (affineSite scale offset site).2) _ _ _
  · simp only [derivAxis, axisScale, first, ↓reduceIte]
    exact deriv_affine (field (affineSite scale offset site).1) _ _ _

private theorem pull_regular {field : Field (Vec 4)} (regular : RegularMeridian field)
    {scale offset : ℝ × ℝ} (betaPos : 0 < scale.1) (labelPos : 0 < scale.2)
    (inside : MapsTo (affineSite scale offset) chamber chamber) :
    RegularMeridian (pullField field scale offset) := by
  intro beta label valid
  let site := (beta, label)
  obtain ⟨smooth, unit, indep, axial, gaps⟩ := regular _ _ (inside (x := site) valid)
  have affineSmooth : ContDiff ℝ 2 (affineSite scale offset) :=
    (affineLinear scale).contDiff.add contDiff_const
  refine ⟨smooth.comp site affineSmooth.contDiffAt, unit, ?_, axial, gaps⟩
  change LinearIndependent ℝ (fun index => derivAxis index (pullField field scale offset) site.1 site.2)
  simp_rw [pull_axis field scale offset site]
  have nonzero (index : Fin 2) : axisScale scale index ≠ 0 := by
    unfold axisScale
    split <;> first | exact betaPos.ne' | exact labelPos.ne'
  exact indep.units_smul (fun index => Units.mk0 (axisScale scale index) (nonzero index))

private def siteDensity (dim : ℕ) (field : Field (Vec 4)) (site : ℝ × ℝ) : ℝ :=
  (physicalGeometry dim field site.1 site.2).density

private theorem pull_density (dim : ℕ) (field : Field (Vec 4)) (scale offset site : ℝ × ℝ)
    (betaPos : 0 < scale.1) (labelPos : 0 < scale.2) :
    siteDensity dim (pullField field scale offset) site =
      scale.1 * scale.2 * siteDensity dim field (affineSite scale offset site) := by
  let image := affineSite scale offset site
  let velocity := fun index => derivAxis index field image.1 image.2
  let gram := Matrix.of fun first second : Fin 2 => ⟪velocity first, velocity second⟫_ℝ
  let pullVel := fun index => derivAxis index (pullField field scale offset) site.1 site.2
  let pullGram := Matrix.of fun first second : Fin 2 => ⟪pullVel first, pullVel second⟫_ℝ
  have determinant : pullGram.det = (scale.1 * scale.2) ^ 2 * gram.det := by
    simp [pullGram, gram, pullVel, velocity, image, Matrix.det_fin_two, pull_axis, axisScale,
      real_inner_smul_left, real_inner_smul_right, norm_smul, abs_of_pos betaPos,
      abs_of_pos labelPos]
    ring
  let gaps := ∏ index : Fin 3, gap (field image.1 image.2).ofLp index
  let axial := (field image.1 image.2 2) ^ (dim - 1)
  change √pullGram.det * gaps * axial = scale.1 * scale.2 * (√gram.det * gaps * axial)
  rw [determinant, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos betaPos labelPos).le]
  ring

theorem rectangular_meridian_hausdorff_mass : Cartan.Spec.rectangular_meridian_hausdorff_mass := by
  intro dim factor factorPos areaLaw field regular distinct integrable
  intro betaLo betaHi labelLo labelHi betaLt labelLt
  let rect := Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi
  change rect ⊆ chamber → _
  intro subset
  let scale : ℝ × ℝ := ((betaHi - betaLo) / (Real.pi / 2), (labelHi - labelLo) / (Real.pi / 6))
  let offset := (betaLo, labelLo)
  let pulled := pullField field scale offset
  have betaPos : 0 < scale.1 := div_pos (sub_pos.mpr betaLt) (by positivity)
  have labelPos : 0 < scale.2 := div_pos (sub_pos.mpr labelLt) (by positivity)
  have betaEnd : scale.1 * (Real.pi / 2) + offset.1 = betaHi := by
    dsimp [scale, offset]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  have labelEnd : scale.2 * (Real.pi / 6) + offset.2 = labelHi := by
    dsimp [scale, offset]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  have image : affineSite scale offset '' chamber = rect := by
    rw [affineSite, chamber, prodMap_image_prod, image_affine_Ioo betaPos, image_affine_Ioo labelPos]
    simp only [mul_zero, zero_add, betaEnd, labelEnd]
    rfl
  have into : MapsTo (affineSite scale offset) chamber rect := fun _ valid =>
    image ▸ mem_image_of_mem _ valid
  have inside : MapsTo (affineSite scale offset) chamber chamber := fun _ valid => subset (into valid)
  have injective := affineSite_injective (offset := offset) betaPos labelPos
  have pullDistinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (pulled site.1 site.2)) := by
    intro first hf second hs different
    exact distinct (inside hf) (inside hs) (fun equal => different (injective equal))
  have differential (site : ℝ × ℝ) (_ : site ∈ chamber) :
      HasFDerivWithinAt (affineSite scale offset) (affineLinear scale) chamber site :=
    ((affineLinear scale).hasFDerivAt.add_const offset).hasFDerivWithinAt
  have jacobian (site : ℝ × ℝ) : |(affineLinear scale).det| • siteDensity dim field (affineSite scale offset site) =
      siteDensity dim pulled site := by
    rw [affineLinear_det, abs_of_pos (mul_pos betaPos labelPos), smul_eq_mul]
    exact (pull_density dim field scale offset site betaPos labelPos).symm
  have rectInt : IntegrableOn (siteDensity dim field) rect := integrable.mono_set subset
  have chamberMeas := PhysicalAreaChamberMeasure.chamber_measurable
  have pullInt : IntegrableOn (siteDensity dim pulled) chamber := by
    have equiv := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume chamberMeas
      differential injective.injOn (siteDensity dim field)
    simpa only [jacobian] using equiv.mp (image.symm ▸ rectInt)
  have integralEq : (∫ site in rect, siteDensity dim field site) = ∫ site in chamber, siteDensity dim pulled site := by
    simpa only [image, jacobian] using integral_image_eq_integral_abs_det_fderiv_smul volume
      chamberMeas differential injective.injOn (siteDensity dim field)
  have chamberEq : chamberIntegral (fun beta label => (physicalGeometry dim pulled beta label).density) =
      ∫ site in chamber, siteDensity dim pulled site :=
    (PhysicalAreaChamberMeasure.chamberIntegral_eq (fun beta label => (physicalGeometry dim pulled beta label).density)
      ((integrableOn_iff_comap_subtypeVal chamberMeas).mp pullInt)).trans
      (integral_subtype_comap chamberMeas (siteDensity dim pulled))
  have patchEq : positiveSamples dim pulled = orbitPatch dim field rect := by
    ext point
    constructor
    · rintro ⟨beta, label, valid, member⟩
      exact ⟨affineSite scale offset (beta, label), into (x := (beta, label)) valid, member⟩
    · rintro ⟨site, valid, member⟩
      rw [← image] at valid
      obtain ⟨source, hs, rfl⟩ := valid
      exact ⟨source.1, source.2, hs, member⟩
  have realMass := areaLaw pulled (pull_regular regular betaPos labelPos inside) pullDistinct pullInt
  rw [patchEq, chamberEq, ← integralEq] at realMass
  have positive (site : ℝ × ℝ) (hs : site ∈ rect) : 0 < siteDensity dim field site :=
    MeridianAngularMass.density_positive regular (subset hs)
  have rectMeas : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo
  have nonneg : 0 ≤ᵐ[volume.restrict rect] siteDensity dim field :=
    (ae_restrict_iff' rectMeas).2 (ae_of_all _ fun site hs => (positive site hs).le)
  have support : rect ⊆ Function.support (siteDensity dim field) := fun site hs => (positive site hs).ne'
  have integralPos : 0 < ∫ site in rect, siteDensity dim field site := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae nonneg rectInt).2
    rw [inter_eq_right.mpr support]
    exact (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ((nonempty_Ioo.mpr betaLt).prod (nonempty_Ioo.mpr labelLt))
  have massPos : 0 < (area (orbitPatch dim field rect)).toReal := realMass.symm ▸ mul_pos factorPos integralPos
  exact (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp massPos).2.ne).symm.trans (congrArg ENNReal.ofReal realMass)

end Cartan.Proof
