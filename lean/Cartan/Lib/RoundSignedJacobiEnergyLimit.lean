import Cartan.Lib.RoundSignedJacobiWeakAction
import Cartan.Lib.ChartSquaredLpCompletion
import Cartan.Lib.PhysicalTraceGradientClosure
import Cartan.Proof.physical_weak_trace_ball_pairing_limit

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.RoundSignedJacobiEnergyLimit

open PhysicalHessianEnergyCore PhysicalWeakTraceLimit RoundSignedJacobiWeakAction RoundSignedJacobiBallData
open PhysicalSchauderAtlas (ball Atlas)
open FoldedGateNormalChart SignedNormalHolderChart

theorem chart_completion {size : ℕ} [NeZero size] (sequence : ℕ → Vec size → ℝ)
    (regular : ∀ step, ContDiffOn ℝ 1 (sequence step) (ball size 3))
    (cauchy : EnergyCauchy (ballEnergy 2) sequence) :
    ∃ value derivative, WeakPair 2 value derivative ∧
      ∀ radius ≤ 2, ConvergesOnBall radius sequence value derivative := by
  let measure := volume.restrict (ball size 2)
  have onDisk (step) (site) (member : site ∈ Metric.closedBall (0 : Vec size) 2) : ContDiffAt ℝ 1 (sequence step) site :=
    (regular step).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) member))
  let witness := fun step => DivergenceJets.classicalBallWitness (onDisk step)
  have scal (step) : MemLp (sequence step) 2 measure := (witness step).memLp
  have vec (step) : MemLp (gradient (sequence step)) 2 measure := (witness step).weakGrad_memLp
  have split (first second) :
      (∫ pos, ‖sequence first pos - sequence second pos‖ ^ 2 ∂measure) +
      (∫ pos, ‖gradient (sequence first) pos - gradient (sequence second) pos‖ ^ 2 ∂measure) =
      ballEnergy 2 (sequence first - sequence second) := by
    have scalInt : Integrable (fun pos => ‖sequence first pos - sequence second pos‖ ^ 2) measure :=
      ((scal first).sub (scal second)).integrable_norm_pow (p := 2) (by decide)
    have vecInt : Integrable (fun pos => ‖gradient (sequence first) pos - gradient (sequence second) pos‖ ^ 2) measure :=
      ((vec first).sub (vec second)).integrable_norm_pow (p := 2) (by decide)
    rw [← integral_add scalInt vecInt]
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro site member
    have diff step := (onDisk step site (Metric.ball_subset_closedBall member)).differentiableAt one_ne_zero
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, gradient, fderiv_sub (diff first) (diff second), map_sub]
  obtain ⟨value, valueMem, valueTend, valueSquares⟩ := ChartSquaredLpCompletion.exists_limit_of_sq_cauchy scal (by
    intro tolerance positive
    obtain ⟨start, small⟩ := cauchy tolerance positive
    refine ⟨start, fun first hf second hs => ?_⟩
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_lt
      ((split first second).trans_lt (small first hf second hs)))
  obtain ⟨derivative, derivMem, derivTend, derivSquares⟩ := ChartSquaredLpCompletion.exists_limit_of_sq_cauchy vec (by
    intro tolerance positive
    obtain ⟨start, small⟩ := cauchy tolerance positive
    refine ⟨start, fun first hf second hs => ?_⟩
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans_lt
      ((split first second).trans_lt (small first hf second hs)))
  exact ⟨value, derivative, ⟨valueMem, derivMem, PhysicalTraceGradientClosure.weakGrad_of_strong_limit Metric.isOpen_ball
    valueMem derivMem scal vec (fun step => (witness step).isWeakGrad) valueTend derivTend⟩,
    PhysicalTraceGradientClosure.convergesOnBall_of_sq_limits valueMem derivMem scal vec valueSquares derivSquares⟩

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {collar : Collar dim surface} {time : unitInterval}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

theorem solve_of_tested_sequence (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) (atlas : Atlas (dim + 4) (dim + 6) (Round.inSpace surface))
    (mass : ℝ) (load : collar.sections 0) (sequence : ℕ → collar.sections 2)
    (cauchy : ∀ index, EnergyCauchy (ballEnergy 2) (fun step => collar.rep (sequence step) ∘ (atlas.patch index).chart))
    (tests : ∀ index probe, BallProbe probe → Tendsto (fun step => ballLoad
      (rhs (atlas.patch index).chart (collar.rep (shifted operator mass (sequence step)))) probe) atTop
      (𝓝 (ballLoad (rhs (atlas.patch index).chart (collar.rep load)) probe))) :
    ∃ height, shifted operator mass height = load := by
  let fields := fun index step => collar.rep (sequence step) ∘ (atlas.patch index).chart
  have regular index step : ContDiffOn ℝ 1 (fields index step) (ball (dim + 4) 3) :=
    ((contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm (sequence step).val).regular).of_le (by decide)).comp_contDiffOn
      ((atlas.patch index).regular.of_le (by decide))
  choose value derivative pair converges using fun index => chart_completion (fields index) (regular index) (cauchy index)
  apply shifted_solution_of_limits signed forceSmooth action atlas mass load (fun step => collar.rep (sequence step))
    (fun step => (sequence step).property.1) value derivative _ (fun index => converges index 1 (by norm_num))
  intro index
  refine ⟨pair index, Proof.physical_weak_trace_ball_pairing_limit _ _ _ _ _ (fields index) (regular index)
    (pair index) (converges index 2 le_rfl) ?_⟩
  intro probe probeData
  exact (tests index probe probeData).congr fun step =>
    (tested_action signed forceSmooth action (atlas.patch index) mass (sequence step) probeData).symm

end Cartan.RoundSignedJacobiEnergyLimit
