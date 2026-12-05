import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.WeakTraceBallApproximation
import Cartan.Lib.InteriorSobolev.Elliptic.Euclidean.WeakFormulation

noncomputable section

open Set Metric MeasureTheory Filter InnerProductSpace
open scoped ContDiff ENNReal

namespace Cartan.WeakTraceInteriorVariational

open DivergenceJets WeakTraceBallApproximation DeGiorgi

variable {dim : ℕ} [NeZero dim] {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
  {center : Vec dim} {radius : ℝ} {data : SmoothData dim}

def witness {domain : Set (Vec dim)} (weak : WeakSolutionOn domain data value derivative) :
    MemW1pWitness 2 value domain where
  memLp := weak.valueMemLp
  weakGrad := derivative
  weakGrad_component_memLp := fun index => (EuclideanSpace.proj (𝕜 := ℝ) index).comp_memLp' weak.derivativeMemLp
  isWeakGrad := weak.weakGradient

private theorem memLp_on_ball {target : Type*} [NormedAddCommGroup target] {field : Vec dim → target}
    (continuousField : Continuous field) (exponent : ℝ≥0∞) :
    MemLp field exponent (volume.restrict (ball center radius)) := by
  haveI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume)⟩
  obtain ⟨bound, estimate⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn continuousField.continuousOn
  apply MemLp.of_bound continuousField.aestronglyMeasurable bound
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := center) (ε := radius))] with point member
  exact estimate point (ball_subset_closedBall member)

theorem scaled_tests (weak : WeakSolutionOn (ball center radius) data value derivative)
    (scale : ℝ) (coeff : EllipticCoeff dim (ball center radius))
    (action : ∀ point ∈ ball center radius, ∀ vector,
      matMulE (coeff.a point) vector = scale • data.principal point vector) :
    ∀ test, MemH01 test (ball center radius) → ∀ testWitness : MemW1pWitness 2 test (ball center radius),
      bilinFormOfCoeff coeff (witness weak) testWitness = ∫ point in ball center radius,
        (scale * data.load point - (scale * data.potential point) * value point) * test point := by
  let region := ball center radius
  let measure := volume.restrict region
  let potValue := fun point => data.potential point * value point
  have potMem : MemLp potValue 2 measure :=
    (memLp_on_ball (center := center) (radius := radius) data.potentialSmooth.continuous ⊤).fun_mul weak.valueMemLp
  have loadMem : MemLp data.load 2 measure := memLp_on_ball data.loadSmooth.continuous _
  have sourceMem : MemLp (fun point => scale * data.load point - (scale * data.potential point) * value point) 2 measure := by
    have mem := (loadMem.const_mul scale).sub (potMem.const_mul scale)
    change MemLp (fun point => scale * data.load point - scale * (data.potential point * value point)) 2 measure at mem
    simpa only [mul_assoc] using mem
  apply (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv isOpen_ball (witness weak) sourceMem).mpr
  intro test smooth compact inside
  let raw := fun point => inner ℝ (data.principal point (derivative point)) (gradient test point)
  have fluxMem : MemLp (fun point => data.principal point (derivative point)) 2 measure :=
    (ContinuousLinearMap.id ℝ (Vec dim →L[ℝ] Vec dim)).memLp_of_bilin 2
      (memLp_on_ball (center := center) (radius := radius) data.principalSmooth.continuous ⊤) weak.derivativeMemLp
  have gradMem : MemLp (gradient test) 2 measure := memLp_on_ball
    ((toDual ℝ (Vec dim)).symm.continuous.comp (smooth.continuous_fderiv (by simp))) _
  have rawInt : Integrable raw measure := memLp_one_iff_integrable.mp
    ((innerSL ℝ (E := Vec dim)).memLp_of_bilin 1 fluxMem gradMem)
  have testMem : MemLp test 2 measure := memLp_on_ball smooth.continuous _
  have potInt : Integrable (fun point => potValue point * test point) measure := potMem.integrable_mul testMem
  have loadInt : Integrable (fun point => data.load point * test point) measure := loadMem.integrable_mul testMem
  have input := weak.equation test smooth compact inside
  change (∫ point, raw point + potValue point * test point ∂measure) = ∫ point, data.load point * test point ∂measure at input
  rw [integral_add rawInt potInt] at input
  calc
    _ = ∫ point, scale * raw point ∂measure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := center) (ε := radius))] with point member
      change (∑ index, matMulE (coeff.a point) (derivative point) index * fderiv ℝ test point (axis index)) = _
      rw [← eval_eq_sum_axis, action point member, map_smul]
      simp [raw, inner_gradient_right]
    _ = scale * (∫ point, data.load point * test point ∂measure) -
        scale * (∫ point, potValue point * test point ∂measure) := by
      rw [integral_const_mul, ← input]
      ring
    _ = ∫ point, scale * (data.load point * test point) - scale * (potValue point * test point) ∂measure := by
      rw [integral_sub (loadInt.const_mul scale) (potInt.const_mul scale), integral_const_mul, integral_const_mul]
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by dsimp [potValue]; ring

end Cartan.WeakTraceInteriorVariational
