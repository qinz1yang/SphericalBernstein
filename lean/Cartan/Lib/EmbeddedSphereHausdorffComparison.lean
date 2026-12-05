import Cartan.Lib.CompactSphereChordComparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section

open Set MeasureTheory Manifold
open scoped ENNReal NNReal Manifold

namespace Cartan.EmbeddedSphereHausdorffComparison

theorem integral_comparison {dim ambient : ℕ} {parametrize : Sphere dim → Sphere ambient}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 ambient) 4 parametrize)
    {exponent : ℝ} (dimension : 0 ≤ exponent)
    (finite : (μH[exponent] : Measure (Sphere dim)) univ < ⊤) :
    ∃ forward backward : ℝ, 0 < forward ∧ 0 < backward ∧ ∀ field : Vec (ambient + 1) → ℝ,
      let position := fun foot => (parametrize foot).val
      ContinuousOn field (range position) → (∀ foot, 0 ≤ field (position foot)) →
      (∫ point in range position, field point ∂μH[exponent]) ≤
        forward * (∫ foot, field (position foot) ∂μH[exponent]) ∧
      (∫ foot, field (position foot) ∂μH[exponent]) ≤
        backward * (∫ point in range position, field point ∂μH[exponent]) := by
  let position := fun foot => (parametrize foot).val
  obtain ⟨lower, upper, lowerPos, upperPos, chords⟩ := CompactSphereChordComparison.embedding_chords embedding
  let lip : ℝ≥0 := ⟨upper, upperPos.le⟩
  let invLip : ℝ≥0 := ⟨lower⁻¹, (inv_pos.mpr lowerPos).le⟩
  have forward : LipschitzWith lip position := LipschitzWith.of_dist_le_mul fun first second => (chords first second).2
  have backward : AntilipschitzWith invLip position := AntilipschitzWith.of_le_mul_dist fun first second => by
    apply (le_inv_mul_iff₀ lowerPos).mpr
    exact (chords first second).1
  have measurable : MeasurableEmbedding position :=
    (forward.continuous.isClosedEmbedding (Subtype.val_injective.comp embedding.isEmbedding.injective)).measurableEmbedding
  let source : Measure (Sphere dim) := μH[exponent]
  let pulled := Measure.comap position (μH[exponent] : Measure (Vec (ambient + 1)))
  let scale := lip ^ exponent
  let invScale := invLip ^ exponent
  have upperMeasure : pulled ≤ scale • source := by
    apply Measure.le_iff.mpr
    intro region _
    simpa only [pulled, measurable.comap_apply, Measure.smul_apply, scale, source,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ dimension] using
      forward.hausdorffMeasure_image_le dimension region
  have lowerMeasure : source ≤ invScale • pulled := by
    apply Measure.le_iff.mpr
    intro region _
    simpa only [pulled, measurable.comap_apply, Measure.smul_apply, invScale, source,
      NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ dimension] using
      backward.le_hausdorffMeasure_image dimension region
  let : IsFiniteMeasure source := ⟨finite⟩
  let : IsFiniteMeasure pulled := isFiniteMeasure_of_le _ upperMeasure
  have scalePos : 0 < scale := NNReal.rpow_pos (show 0 < lip from upperPos)
  have invScalePos : 0 < invScale := NNReal.rpow_pos (show 0 < invLip from inv_pos.mpr lowerPos)
  refine ⟨scale, invScale, scalePos, invScalePos, ?_⟩
  intro field
  dsimp only
  intro regular nonneg
  have cont : Continuous (field ∘ position) := continuousOn_univ.mp
    (regular.comp forward.continuous.continuousOn (fun point _ => mem_range_self point))
  have integrable (measure : Measure (Sphere dim)) [IsFiniteMeasure measure] : Integrable (field ∘ position) measure :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eqn : (∫ point in range position, field point ∂μH[exponent]) = ∫ foot, field (position foot) ∂pulled := by
    rw [← measurable.map_comap, measurable.integral_map]
  change _ ≤ (scale : ℝ) * _ ∧ _ ≤ (invScale : ℝ) * _
  rw [eqn]
  constructor
  · simpa only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Function.comp_apply] using
      integral_mono_measure upperMeasure (ae_of_all _ nonneg) (integrable (scale • source))
  · simpa only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Function.comp_apply] using
      integral_mono_measure lowerMeasure (ae_of_all _ nonneg) (integrable (invScale • pulled))

end Cartan.EmbeddedSphereHausdorffComparison
