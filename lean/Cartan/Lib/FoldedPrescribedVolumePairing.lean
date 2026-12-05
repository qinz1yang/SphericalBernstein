import Cartan.Lib.FoldedBufferedEnergyMass
import Cartan.Lib.FoldedEnergyTesting

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedPrescribedVolumePairing

open Folded FoldedCenterPreparation SharpContinuation FoldedEnergyTesting FoldedBufferedEnergyMass

def stripMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) (Real.pi / 6)))

def sliceMass (param : ℝ) (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) : ℝ :=
  timeWeight param site.1 / timeRate param site.1 * (3 * Real.cos (3 * site.2)) *
    (measureSlice (sectionSlice sectionMap) param site.1 site.2).jac

def mass (param : ℝ) (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) : ℝ :=
  sliceMass param sectionMap site * √(1 + (measureSlice (sectionSlice sectionMap) param site.1 site.2).speed ^ 2)

def energyDensity (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  mass param sectionMap site * (height site.1 site.2 ^ 2 + slopeSq param sectionMap height site.1 site.2)

theorem ae_interior : ∀ᵐ site ∂stripMeasure, site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)).2
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo

theorem energySq_eq_integral {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    (finite : Integrable (energyDensity param sectionMap height) stripMeasure) :
    energySq param sectionMap height = ∫ site, energyDensity param sectionMap height site ∂stripMeasure := by
  rw [stripMeasure, integral_prod _ finite]
  apply integral_congr_ae
  filter_upwards with time
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  rfl

theorem sliceMass_nonneg {param : ℝ} (paramNonneg : 0 ≤ param) {sectionMap : Field (Vec 4)}
    (buffer : SectionBuffer sectionMap) {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    0 ≤ sliceMass param sectionMap site := by
  have cosine := Real.cos_pos_of_mem_Ioo (x := 3 * site.2)
    ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  exact mul_nonneg (mul_nonneg (div_nonneg (CylinderTailWeight.weight_pos paramNonneg _).le
    (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) cosine.le)) (jac_positive buffer _ _ inside).le

private theorem mass_height_le_sqrt {param : ℝ} {sectionMap : Field (Vec 4)} {site : ℝ × ℝ}
    (positive : 0 ≤ mass param sectionMap site) (height : Field ℝ) :
    √(mass param sectionMap site) * |height site.1 site.2| ≤ √(energyDensity param sectionMap height site) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul positive]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (slopeSq_nonneg ..)) positive)

private theorem sqrt_memLp {Base : Type*} [MeasurableSpace Base] {measure : Measure Base} {density : Base → ℝ}
    (finite : Integrable density measure) (positive : ∀ᵐ site ∂measure, 0 ≤ density site) :
    MemLp (fun site => √(density site)) 2 measure := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable finite.1)).2
  exact finite.congr (positive.mono fun site member => (Real.sq_sqrt member).symm)

theorem integral_le_energy_product {Base : Type*} [MeasurableSpace Base] {measure : Measure Base}
    {left right pairing : Base → ℝ} {loss : ℝ} (lossNonneg : 0 ≤ loss)
    (leftFinite : Integrable left measure) (rightFinite : Integrable right measure)
    (leftNonneg : ∀ᵐ site ∂measure, 0 ≤ left site) (rightNonneg : ∀ᵐ site ∂measure, 0 ≤ right site)
    (bound : ∀ᵐ site ∂measure, |pairing site| ≤ loss * (√(left site) * √(right site))) :
    |∫ site, pairing site ∂measure| ≤ loss * (√(∫ site, left site ∂measure) * √(∫ site, right site ∂measure)) := by
  have leftLp := sqrt_memLp leftFinite leftNonneg
  have rightLp := sqrt_memLp rightFinite rightNonneg
  have finite : Integrable (fun site => √(left site) * √(right site)) measure := leftLp.integrable_mul rightLp
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    (Filter.Eventually.of_forall fun site => Real.sqrt_nonneg (left site))
    (Filter.Eventually.of_forall fun site => Real.sqrt_nonneg (right site))
    (by simpa using leftLp) (by simpa using rightLp)
  have leftEq : (fun site => √(left site) ^ (2 : ℝ)) =ᵐ[measure] left :=
    leftNonneg.mono fun site member => by simpa using Real.sq_sqrt member
  have rightEq : (fun site => √(right site) ^ (2 : ℝ)) =ᵐ[measure] right :=
    rightNonneg.mono fun site member => by simpa using Real.sq_sqrt member
  rw [integral_congr_ae leftEq, integral_congr_ae rightEq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at holder
  calc
    _ ≤ ∫ site, |pairing site| ∂measure := abs_integral_le_integral_abs
    _ ≤ ∫ site, loss * (√(left site) * √(right site)) ∂measure :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (finite.const_mul loss) bound
    _ = _ := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left holder lossNonneg

def prescribedPairing {dim : ℕ} (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (axis : Vec dim) (height direction : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  sliceMass (parameter dim) sectionMap site * volumeError (parameter dim) sectionMap force axis
    (BindingCayleyColumns.center site.1 site.2 (height site.1 site.2)) * direction site.1 site.2

theorem dominated_volumePairing_bound {moving : MovingData} {dim : ℕ} {rows : BandRows} {tolerance : ℝ}
    {force : Vec (dim + 6) → ℝ} (ready : preparedCenter moving dim tolerance rows force)
    (buffer : SectionBuffer (roundSection moving rows)) (paramNonneg : 0 ≤ parameter dim)
    (small : SmallVolumeDerivative dim (roundSection moving rows) force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {height : Field ℝ} (gate : ClosedJet (parameter dim) (roundSection moving rows) height) (direction : Field ℝ)
    (heightFinite : Integrable (energyDensity (parameter dim) (roundSection moving rows) height) stripMeasure)
    (directionFinite : Integrable (energyDensity (parameter dim) (roundSection moving rows) direction) stripMeasure)
    {pairing : ℝ × ℝ → ℝ} (dominated : ∀ᵐ site ∂stripMeasure,
      |pairing site| ≤ |prescribedPairing (roundSection moving rows) force axis height direction site|) :
    |∫ site, pairing site ∂stripMeasure| ≤
      (1 / 65536) * (energyNorm (parameter dim) (roundSection moving rows) height *
        energyNorm (parameter dim) (roundSection moving rows) direction) := by
  let param := parameter dim
  let sectionMap := roundSection moving rows
  have positive {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6)) :=
    mul_nonneg (sliceMass_nonneg paramNonneg buffer inside)
      (Real.sqrt_nonneg (1 + (measureSlice (sectionSlice sectionMap) param site.1 site.2).speed ^ 2))
  have energyNonneg (field : Field ℝ) : ∀ᵐ site ∂stripMeasure, 0 ≤ energyDensity param sectionMap field site :=
    ae_interior.mono fun site inside => mul_nonneg (positive inside) (add_nonneg (sq_nonneg _) (slopeSq_nonneg ..))
  simp only [energyNorm, energySq_eq_integral heightFinite, energySq_eq_integral directionFinite]
  apply integral_le_energy_product (by norm_num) heightFinite directionFinite (energyNonneg height) (energyNonneg direction)
  filter_upwards [ae_interior,dominated] with site inside domination
  apply domination.trans
  have inLabels : site.2 ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have error := volumeError_le_height ready small axis unit site.1 inside (gate.1 site.1 site.2 inLabels)
  let slice := sliceMass param sectionMap site
  let ratio := √(1 + (measureSlice (sectionSlice sectionMap) param site.1 site.2).speed ^ 2)
  have sliceNonneg : 0 ≤ slice := sliceMass_nonneg paramNonneg buffer inside
  have massNonneg : 0 ≤ mass param sectionMap site := positive inside
  have size := mul_le_mul (mass_height_le_sqrt massNonneg height) (mass_height_le_sqrt massNonneg direction)
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
  have massSquare := Real.sq_sqrt massNonneg
  calc
    |prescribedPairing sectionMap force axis height direction site| = slice * |volumeError param sectionMap force axis
        (BindingCayleyColumns.center site.1 site.2 (height site.1 site.2))| * |direction site.1 site.2| := by
          unfold prescribedPairing
          rw [abs_mul, abs_mul, abs_of_nonneg sliceNonneg]
    _ ≤ slice * (ratio / 65536 * |height site.1 site.2|) * |direction site.1 site.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left error sliceNonneg) (abs_nonneg _)
    _ = (1 / 65536) * ((√(mass param sectionMap site) * |height site.1 site.2|) *
        (√(mass param sectionMap site) * |direction site.1 site.2|)) := by
          calc
            _ = (1 / 65536) * ((mass param sectionMap site) * |height site.1 site.2| * |direction site.1 site.2|) := by
              dsimp only [mass, slice, ratio]; ring
            _ = _ := by nth_rw 1 [← massSquare]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left size (by norm_num)

theorem volumePairing_bound {moving : MovingData} {dim : ℕ} {rows : BandRows} {tolerance : ℝ}
    {force : Vec (dim + 6) → ℝ} (ready : preparedCenter moving dim tolerance rows force)
    (buffer : SectionBuffer (roundSection moving rows)) (paramNonneg : 0 ≤ parameter dim)
    (small : SmallVolumeDerivative dim (roundSection moving rows) force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {height : Field ℝ} (gate : ClosedJet (parameter dim) (roundSection moving rows) height) (direction : Field ℝ)
    (heightFinite : Integrable (energyDensity (parameter dim) (roundSection moving rows) height) stripMeasure)
    (directionFinite : Integrable (energyDensity (parameter dim) (roundSection moving rows) direction) stripMeasure) :
    |∫ site, prescribedPairing (roundSection moving rows) force axis height direction site ∂stripMeasure| ≤
      (1 / 65536) * (energyNorm (parameter dim) (roundSection moving rows) height *
        energyNorm (parameter dim) (roundSection moving rows) direction) :=
  dominated_volumePairing_bound ready buffer paramNonneg small unit gate direction heightFinite directionFinite
    (Filter.Eventually.of_forall fun _ => le_rfl)

end Cartan.FoldedPrescribedVolumePairing
