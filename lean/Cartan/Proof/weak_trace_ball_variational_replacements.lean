import Cartan.Spec.weak_trace_ball_variational_replacements
import Cartan.Lib.BallVariationalForms
import Cartan.Lib.BallVariationalLpLimits

noncomputable section

open MeasureTheory Filter Set DeGiorgi
open scoped ContDiff Topology

namespace Cartan.Proof

open BallDirichletTestEnergy BallWeakPairTests BallVariationalForms BallVariationalLpLimits
open WeakTraceBallApproximation VariationalReplacementStability

theorem weak_trace_ball_variational_replacements : Cartan.Spec.weak_trace_ball_variational_replacements := by
  intro dim dimension coeff load value derivative center radius lower bound data radiusPos lowerPos inside small approx weak equation
  let : NeZero dim := ⟨by omega⟩
  let domain := Metric.ball center radius
  let μ := volume.restrict domain
  have opened : IsOpen domain := Metric.isOpen_ball
  have included : domain ⊆ PhysicalSchauderAtlas.ball dim 2 := Metric.ball_subset_closedBall.trans inside
  let : IsFiniteMeasure (volume.restrict domain) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have matBound (index point) (member : point ∈ domain) : ‖(data index).principal point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero] using (approx.control index).principal.bounded 0 (by decide) point member
  have potBound (index point) (member : point ∈ domain) : ‖(data index).potential point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero] using (approx.control index).potential.bounded 0 (by decide) point member
  have loadBound (index point) (member : point ∈ domain) : ‖(data index).load point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero] using (approx.control index).load.bounded 0 (by decide) point member
  have boundNonneg := (norm_nonneg _).trans (potBound 0 center (Metric.mem_ball_self radiusPos))
  obtain ⟨mats, mat, matsEq, matEq, matsLimit⟩ := classes_of_uniform (power := ⊤) opened.measurableSet
    (fun index => (data index).principalSmooth.continuous.continuousOn) matBound approx.principalLimit
  obtain ⟨pots, pot, potsEq, potEq, potsLimit⟩ := classes_of_uniform (power := ⊤) opened.measurableSet
    (fun index => (data index).potentialSmooth.continuous.continuousOn) potBound approx.potentialLimit
  obtain ⟨sources, source, sourcesEq, sourceEq, sourcesLimit⟩ := classes_of_uniform (power := 2) opened.measurableSet
    (fun index => (data index).loadSmooth.continuous.continuousOn) loadBound approx.loadLimit
  have measurableSub := Measure.restrict_mono_set volume included
  have valueMem := weak.valueMemLp.mono_measure measurableSub
  have derivMem := weak.derivativeMemLp.mono_measure measurableSub
  let base : EnergyPair domain := WithLp.toLp 2 (valueMem.toLp value, derivMem.toLp derivative)
  have baseValue : base.fst =ᵐ[μ] value := valueMem.coeFn_toLp
  have baseGrad : base.snd =ᵐ[μ] derivative := derivMem.coeFn_toLp
  have baseWeak := (weakGrad_iff_tests opened baseValue baseGrad).mp
    (restrict_gradient Metric.isOpen_ball.measurableSet included weak.weakGradient)
  let space := energySpace opened
  let inclusion := space.subtypeL
  let forms := fun index => (form (mats index) (pots index)).bilinearComp inclusion inclusion
  let residual := fun index => (forcing (sources index) - form (mats index) (pots index) base).comp inclusion
  let atLimit := forcing source - form mat pot base
  have vanishes : space ≤ atLimit.ker := by
    apply Submodule.topologicalClosure_minimal _ _ atLimit.isClosed_ker
    rintro _ ⟨probe, good, rfl⟩
    change forcing source (testPair opened good) - form mat pot base (testPair opened good) = 0
    rw [forcing_integral sourceEq (testPair_value opened good),
      form_integral matEq potEq baseValue baseGrad (testPair_value opened good) (testPair_gradient opened good),
      restrict_equation included equation good, sub_self]
  have zeroResidual : atLimit.comp inclusion = 0 := ContinuousLinearMap.ext fun point => vanishes point.property
  have residualLimit : Tendsto residual atTop (𝓝 0) := by
    have convergence := (forcing_tendsto sourcesLimit).sub (form_tendsto matsLimit potsLimit base)
    have cont : Continuous (fun functional : EnergyPair domain →L[ℝ] ℝ => functional.comp inclusion) := by fun_prop
    rw [← zeroResidual]
    exact (cont.tendsto atLimit).comp convergence
  have coercive (index : ℕ) (point : space) : lower / (2 * (1 + (2 * radius) ^ 2)) * ‖point‖ ^ 2 ≤
      forms index point point := by
    apply form_coercive_on_ball radiusPos lowerPos boundNonneg small _ _ point
    · filter_upwards [ae_restrict_mem opened.measurableSet, matsEq index] with pos member matAt
      rw [matAt]
      exact (approx.control index).elliptic pos member
    · filter_upwards [ae_restrict_mem opened.measurableSet, potsEq index] with pos member potAt
      rw [potAt]
      exact potBound index pos member
  obtain ⟨correction, solves, correctionLimit⟩ := uniformly_coercive_corrections forms residual
    (by positivity : 0 < lower / (2 * (1 + (2 * radius) ^ 2))) coercive residualLimit
  let pairs : ℕ → EnergyPair domain := fun index => base + inclusion (correction index)
  have pairLimit : Tendsto pairs atTop (𝓝 base) := by
    have vanishing := (inclusion.continuous.tendsto 0).comp correctionLimit
    simpa only [pairs, Function.comp_apply, map_zero, add_zero] using (tendsto_const_nhds (x := base)).add vanishing
  obtain ⟨mass, massBound, limits⟩ := representatives_limit baseValue baseGrad pairLimit
  refine ⟨fun index => (pairs index).fst, fun index => (pairs index).snd, mass, ?_, massBound, limits⟩
  intro index
  refine ⟨Lp.memLp _, Lp.memLp _, ?_, ?_⟩
  · apply (weakGrad_iff_tests opened (pair := pairs index) EventuallyEq.rfl EventuallyEq.rfl).mpr
    intro probe good axis
    change weakGradientTest opened good axis (base + (correction index).val) = 0
    rw [map_add, baseWeak probe good axis, energySpace_test_vanish opened good axis (correction index), add_zero]
  · intro probe smooth compact supported
    let good : IsSmoothTestOn domain probe := ⟨smooth, compact, supported⟩
    let test := testPair opened good
    have corrected := solves index (⟨test, testPair_mem opened good⟩ : space)
    change form (mats index) (pots index) (inclusion (correction index)) test =
      forcing (sources index) test - form (mats index) (pots index) base test at corrected
    calc
      _ = form (mats index) (pots index) (pairs index) test :=
        (form_integral (matsEq index) (potsEq index) (first := pairs index) EventuallyEq.rfl EventuallyEq.rfl
          (testPair_value opened good) (testPair_gradient opened good)).symm
      _ = forcing (sources index) test := by
        simp only [pairs, map_add, add_apply, corrected]
        ring
      _ = _ := forcing_integral (sourcesEq index) (testPair_value opened good)

end Cartan.Proof
