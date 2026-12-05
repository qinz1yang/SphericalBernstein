import Cartan.Lib.QuarterLobattoTransfer

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace Cartan.QuarterEnergyWeights

open QuarterLobattoTransfer

def quarterParam (point : ℂ) : ℂ := (1 - point) / 8

theorem quarterParam_ellipse {root : ℂ} (radius : ‖root‖ = 8) :
    quarterParam (AxialSampling.joukowski root) ∈ Cartan.ellipse (1/4) 8 := by
  refine ⟨-root, by simpa using radius, ?_⟩
  simp [quarterParam, AxialSampling.joukowski]
  ring

def node (index : Fin 129) : ℝ := (1 - Real.cos (angle 128 index)) / 8

theorem node_mem (index : Fin 129) : node index ∈ Icc (0 : ℝ) (1/4) := by
  unfold node
  constructor <;> linarith [Real.cos_le_one (angle 128 index), Real.neg_one_le_cos (angle 128 index)]

theorem eta_nonneg {radial angular : ℝ} (square : unitSquare radial angular) :
    0 ≤ etaDensity radial angular := by
  have := square.1.1
  have := sub_nonneg.mpr square.1.2.le
  unfold etaDensity
  positivity

theorem positiveIntegral_mono {field other : Field ℝ}
    (bound : ∀ radial angular, unitSquare radial angular → field radial angular ≤ other radial angular) :
    positiveIntegral 1 1 field ≤ positiveIntegral 1 1 other := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with radial hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with angular ha
  exact ENNReal.ofReal_le_ofReal (bound _ _ ⟨hr, ha⟩)

theorem positiveIntegral_const_mul (field : Field ℝ) {scalar : ℝ} (nonneg : 0 ≤ scalar) :
    positiveIntegral 1 1 (fun radial angular => scalar * field radial angular) =
      ENNReal.ofReal scalar * positiveIntegral 1 1 field := by
  simp only [positiveIntegral, ENNReal.ofReal_mul nonneg,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

def frozenRealEnergy (data : MovingData) (target sample : ℝ) : ℝ≥0∞ :=
  positiveIntegral 1 1 fun radial angular => etaDensity radial angular *
    ((cofactorFields data target radial angular).multiplier *
      (cofactorFields data sample radial angular).numerator.re) ^ 2

theorem freeze_sample (data : MovingData) (envelope : integralEnvelope data)
    {target sample : ℝ} (ht : target ∈ Icc (0 : ℝ) (1/4)) (hs : sample ∈ Icc (0 : ℝ) (1/4)) :
    frozenRealEnergy data target sample ≤ ENNReal.ofReal (12 ^ 2) * forcingEnergy data sample := by
  unfold frozenRealEnergy forcingEnergy
  rw [← positiveIntegral_const_mul _ (by norm_num : (0 : ℝ) ≤ 12 ^ 2)]
  apply positiveIntegral_mono
  intro radial angular square
  have ratio := (envelope target ht).1 sample hs radial angular square
  dsimp only at ratio ⊢
  have sq := pow_le_pow_left₀ ratio.2.1.le ratio.2.2 2
  rw [mul_pow] at sq
  calc
    _ = etaDensity radial angular * ((cofactorFields data target radial angular).multiplier ^ 2 *
      (cofactorFields data sample radial angular).numerator.re ^ 2) := by ring
    _ ≤ etaDensity radial angular * ((12 ^ 2 * (cofactorFields data sample radial angular).multiplier ^ 2) *
      (cofactorFields data sample radial angular).numerator.re ^ 2) := by gcongr; exact eta_nonneg square
    _ = _ := by ring

theorem freeze_node (data : MovingData) (envelope : integralEnvelope data) (nodes : quarterNodes data)
    {target : ℝ} (ht : target ∈ Icc (0 : ℝ) (1/4)) (index : Fin 129) :
    frozenRealEnergy data target (node index) ≤ ENNReal.ofReal ((12 * energyRoot) ^ 2) := by
  have bound : forcingEnergy data (node index) ≤ ENNReal.ofReal (energyRoot ^ 2) := (nodes index).1
  calc
    _ ≤ _ := freeze_sample data envelope ht (node_mem index)
    _ ≤ ENNReal.ofReal (12 ^ 2) * ENNReal.ofReal (energyRoot ^ 2) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12 ^ 2), mul_pow]

end Cartan.QuarterEnergyWeights
