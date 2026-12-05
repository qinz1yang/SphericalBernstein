import Cartan.Lib.SignedTraceTangentIsometry
import Cartan.Lib.EquatorMeridianStabilizer
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RegularChamberSectionGradient

open PhysicalSectionRealization EquatorMeridianStabilizer SignedTraceTangentIsometry
open PhysicalChamberForms PhysicalSignedTube PhysicalDistanceSchauder PhysicalHessianEnergyCore
open EuclidVar.Analysis.GeometricMeasure.Submanifold

abbrev inclusion (dim : ℕ) [NeZero dim] : Vec 4 →ₗᵢ[ℝ] Vec (dim + 6) :=
  PhysicalGraphPlacement.meridian (sectionAxis dim) (sectionAxis_unit dim)

theorem inclusion_apply (dim : ℕ) [NeZero dim] (sample : Vec 4) : inclusion dim sample = Polar.sectionPoint dim sample :=
  meridian_eq_section dim sample

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem fixed_vector {vec : Vec (dim + 6)} (fixed : ∀ pole, masked pole vec = vec) :
    inclusion dim (readSection dim vec) = vec := by
  have vanish (pole : Fin 3) (index : Fin (dim + 6)) (flip : multiplier dim pole index = -1) : vec index = 0 := by
    have eqn := congrArg (fun value : Vec (dim + 6) => value index) (fixed pole)
    change multiplier dim pole index * vec index = vec index at eqn
    rw [flip, neg_one_mul] at eqn
    linarith
  have two := vanish 0 (Fin.natAdd dim 2) (by norm_num [multiplier, blockSigns, turnSign])
  have three := vanish 0 (Fin.natAdd dim 3) (by norm_num [multiplier, blockSigns, turnSign])
  have four := vanish 1 (Fin.natAdd dim 4) (by norm_num [multiplier, blockSigns, turnSign])
  rw [inclusion_apply]
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun idx => ?_) (fun idx => ?_) index
  · by_cases he : idx = 0
    · subst idx
      simp [Polar.sectionPoint, Round.join, readSection]
    · have hv : idx.val ≠ 0 := fun eqn => he (Fin.ext (eqn.trans (Fin.val_zero _).symm))
      have zero := vanish 0 (Fin.castAdd 6 idx) (by simp [multiplier, axialSign, hv])
      simp [Polar.sectionPoint, Round.join, he, zero]
  · fin_cases idx <;> simp [Polar.sectionPoint, Round.join, readSection, two, three, four]

theorem gradient_in_section (tube : SignedTube dim center normal) (test : Test dim center) (sample : Vec 4) :
    ∃ vec, inclusion dim vec = tangentialGradient (centerSet dim center) test.val (inclusion dim sample) := by
  rw [inclusion_apply]
  refine ⟨_, fixed_vector fun pole => ?_⟩
  have hfix := (motion_eq_masked pole (Polar.sectionPoint dim sample)).trans (masked_section pole sample)
  rw [← motion_eq_masked, ← rotated_gradient tube, hfix]

abbrev velocity (center : PhysicalCenter) (site : ℝ × ℝ) (idx : Fin 2) :=
  derivAxis idx (physicalPoint center) site.1 site.2

theorem section_member (tube : SignedTube dim center normal) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    inclusion dim (physicalPoint center site.1 site.2) ∈ centerSet dim center := by
  rw [inclusion_apply]
  exact PhysicalHeightSection.section_mem tube ⟨inside.1.1.le, inside.1.2.le⟩
    ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩

theorem velocity_tangent (tube : SignedTube dim center normal) {site : ℝ × ℝ} (inside : site ∈ chamber) (idx : Fin 2) :
    inclusion dim (velocity center site idx) ∈ tangentSpaceT (centerSet dim center)
      (inclusion dim (physicalPoint center site.1 site.2)) := by
  let chart := inclusion dim ∘ Function.uncurry (physicalPoint center)
  have reg : ContDiffOn ℝ 1 chart chamber := fun pos hp =>
    (((inclusion dim).contDiff.contDiffAt.comp pos (section_contDiffAt tube hp)).of_le (by decide)).contDiffWithinAt
  have includes : MapsTo chart chamber (centerSet dim center) := fun _ hp => section_member tube hp
  let line := fun time : ℝ => site + time • PhysicalChamberJets.axis idx
  have lineReg : ContDiff ℝ 1 line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have atZero : line 0 = site := by simp [line]
  have domain : IsOpen (line ⁻¹' chamber) := (isOpen_Ioo.prod isOpen_Ioo).preimage lineReg.continuous
  have start : (0 : ℝ) ∈ line ⁻¹' chamber := by
    change line 0 ∈ chamber
    rwa [atZero]
  have tangent := range_fderiv_le_tangentSpace domain (reg.comp lineReg.contDiffOn (mapsTo_preimage ..))
    (includes.comp (mapsTo_preimage ..)) start
  change LinearMap.range (fderiv ℝ (chart ∘ line) 0).toLinearMap ≤ tangentSpaceT _ (chart (line 0)) at tangent
  rw [atZero] at tangent
  apply tangent
  refine ⟨1, ?_⟩
  have rate : HasDerivAt line (PhysicalChamberJets.axis idx) 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const (PhysicalChamberJets.axis idx)).const_add site)
  have derivative := (inclusion dim).toContinuousLinearMap.hasFDerivAt.comp site
    ((section_contDiffAt tube inside).differentiableAt (by decide)).hasFDerivAt
  have lineDerivative := derivative.comp_hasDerivAt_of_eq 0 rate atZero.symm
  change deriv (chart ∘ line) 0 = _
  exact lineDerivative.deriv.trans (congrArg (inclusion dim) (PhysicalChamberJets.axis_eq_fderiv
    ((section_contDiffAt tube inside).differentiableAt (by decide)) idx).symm)

theorem gradient_velocity (tube : SignedTube dim center normal) (test : Test dim center)
    {site : ℝ × ℝ} (inside : site ∈ chamber) (idx : Fin 2) :
    ⟪tangentialGradient (centerSet dim center) test.val (inclusion dim (physicalPoint center site.1 site.2)),
      inclusion dim (velocity center site idx)⟫_ℝ = PhysicalDistanceMassForms.sectionJet dim center test.val site.1 site.2 idx := by
  have reg : PhysicalDistanceHomotopy.SignedC2 dim center test.val := test.property
  have base := (section_contDiffAt tube inside).differentiableAt (by decide)
  have sample := (inclusion dim).toContinuousLinearMap.hasFDerivAt.comp site base.hasFDerivAt
  have field := (reg.regular.differentiable (by decide) (inclusion dim (physicalPoint center site.1 site.2))).hasFDerivAt.comp site sample
  have eqn : Function.uncurry (PhysicalDistanceHomotopy.sectionHeight dim center test.val) =
      test.val ∘ (inclusion dim).toContinuousLinearMap ∘ Function.uncurry (physicalPoint center) := by
    funext pair
    exact congrArg test.val (inclusion_apply dim _).symm
  rw [tangentialGradient_pair test.val (velocity_tangent tube inside idx)]
  change _ = derivAxis idx _ _ _
  rw [PhysicalChamberJets.axis_eq_fderiv (eqn.symm ▸ field.differentiableAt) idx, eqn, field.fderiv]
  exact congrArg (fun vel => fderiv ℝ test.val _ (inclusion dim vel)) (PhysicalChamberJets.axis_eq_fderiv base idx)

end Cartan.RegularChamberSectionGradient
