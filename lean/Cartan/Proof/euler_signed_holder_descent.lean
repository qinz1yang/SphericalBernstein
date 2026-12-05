import Cartan.Spec.euler_signed_holder_descent
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section

namespace Cartan.Proof

open Filter Set Asymptotics PhysicalDistanceSchauder PhysicalDistanceHomotopy
open scoped Topology

private theorem signedDescent_quadratic {Input Output : Type*}
    [NormedAddCommGroup Input] [NormedSpace ℝ Input]
    [NormedAddCommGroup Output] [NormedSpace ℝ Output]
    {field : Input → Output} {param : Input} {derivative : Input →L[ℝ] Output}
    {constant : ℝ}
    (estimate : ∀ᶠ next in 𝓝 param,
      ‖field next - field param - derivative (next - param)‖ ≤ constant * ‖next - param‖ ^ 2) :
    HasFDerivAt field derivative param := by
  apply HasFDerivAt.of_isLittleO
  have big : (fun next => field next - field param - derivative (next - param))
      =O[𝓝 param] (fun next => ‖next - param‖ ^ 2) := by
    apply IsBigO.of_bound constant
    filter_upwards [estimate] with next hnext
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖next - param‖)] using hnext
  exact big.trans_isLittleO (isLittleO_pow_sub_sub param (by decide : 1 < 2))

private theorem signedDescent_evalBound {dim : ℕ} {field : Height dim} {constant : ℝ}
    (bound : jetBound dim 0 constant field) (point : Vec (dim + 6)) :
    ‖field point‖ ≤ constant := by
  simpa only [norm_iteratedFDeriv_zero] using bound.bounded 0 le_rfl point (mem_univ _)

private theorem signedDescent_repUnique {dim : ℕ} {center : PhysicalCenter}
    (target : TraceSpace dim center 0) {left right : target.Carrier}
    (agree : EqOn (target.rep left) (target.rep right) (centerSet dim center)) : left = right := by
  apply sub_eq_zero.mp
  apply target.faithful
  intro point hpoint
  simp [map_sub, sub_eq_zero.mpr (agree hpoint)]

private theorem signedDescent_repBound {dim : ℕ} {center : PhysicalCenter}
    (target : TraceSpace dim center 0) {constant bound : ℝ}
    (lift : ∀ field amount, SignedTrace dim center field → jetBound dim 0 amount field →
      ∃ value : target.Carrier,
        EqOn (target.rep value) field (centerSet dim center) ∧ ‖value‖ ≤ constant * amount)
    {field : Height dim} {value : target.Carrier}
    (agree : EqOn (target.rep value) field (centerSet dim center))
    (signed : SignedTrace dim center field) (control : jetBound dim 0 bound field) :
    ‖value‖ ≤ constant * bound := by
  obtain ⟨other, hother, hnorm⟩ := lift field bound signed control
  rwa [signedDescent_repUnique target (agree.trans hother.symm)]

private theorem signedDescent_sub {dim : ℕ} {center : PhysicalCenter} {left right : Height dim}
    (hleft : SignedTrace dim center left) (hright : SignedTrace dim center right) :
    SignedTrace dim center (left - right) := by
  constructor
  · intro rotation orthogonal point member
    simp only [Pi.sub_apply, hleft.1 rotation orthogonal point member,
      hright.1 rotation orthogonal point member]
  · intro point member
    simp only [Pi.sub_apply, hleft.2 point member, hright.2 point member]
    ring

set_option maxHeartbeats 1000000 in
theorem euler_signed_holder_descent : Cartan.Spec.euler_signed_holder_descent := by
  classical
  intro Input _ _ dim center target field base taylor eventual
  obtain ⟨radius, constant, radius_pos, constant_pos, derivative,
    field_control, derivative_control, remainder_control, change_control⟩ := taylor
  let domain : Set Input := Metric.ball base radius ∩ {param | SignedTrace dim center (field param)}
  have domain_nhds : domain ∈ 𝓝 base :=
    inter_mem (Metric.ball_mem_nhds _ radius_pos) eventual
  obtain ⟨small, small_pos, small_sub⟩ := Metric.mem_nhds_iff.mp domain_nhds
  let region := Metric.ball base small
  have region_open : IsOpen region := Metric.isOpen_ball
  have inside {param : Input} (member : param ∈ region) : param ∈ Metric.ball base radius :=
    (small_sub member).1
  have signedAt {param : Input} (member : param ∈ region) : SignedTrace dim center (field param) :=
    (small_sub member).2
  have evalDeriv (param : Input) (member : param ∈ region) (point : Vec (dim + 6)) :
      ∃ eval : Input →L[ℝ] ℝ, (∀ direction, eval direction = derivative param direction point) ∧
        HasFDerivAt (fun next => field next point) eval param := by
    let linear : Input →ₗ[ℝ] ℝ :=
      { toFun := fun direction => derivative param direction point
        map_add' := fun left right => by rw [map_add]; rfl
        map_smul' := fun scalar direction => by rw [map_smul]; rfl }
    let eval := linear.mkContinuous constant fun direction =>
      signedDescent_evalBound (derivative_control param (inside member) direction) point
    refine ⟨eval, fun _ => rfl, signedDescent_quadratic (constant := constant) ?_⟩
    filter_upwards [region_open.mem_nhds member] with next hnext
    exact signedDescent_evalBound (remainder_control param (inside member) next (inside hnext)) point
  have signedDerivative (param : Input) (member : param ∈ region) (direction : Input) :
      SignedTrace dim center (derivative param direction) := by
    constructor
    · intro rotation orthogonal point hpoint
      obtain ⟨left, hleft, dleft⟩ := evalDeriv param member (act rotation orthogonal point)
      obtain ⟨right, hright, dright⟩ := evalDeriv param member point
      have equal : (fun next => field next (act rotation orthogonal point)) =ᶠ[𝓝 param]
          (fun next => field next point) := by
        filter_upwards [region_open.mem_nhds member] with next hnext
        exact (signedAt hnext).1 rotation orthogonal point hpoint
      have compare := dleft.unique (dright.congr_of_eventuallyEq equal)
      rw [← hleft, ← hright, compare]
    · intro point hpoint
      obtain ⟨left, hleft, dleft⟩ := evalDeriv param member (reflection dim point)
      obtain ⟨right, hright, dright⟩ := evalDeriv param member point
      have equal : (fun next => field next (reflection dim point)) =ᶠ[𝓝 param]
          (fun next => -field next point) := by
        filter_upwards [region_open.mem_nhds member] with next hnext
        exact (signedAt hnext).2 point hpoint
      have compare := dleft.unique (dright.neg.congr_of_eventuallyEq equal)
      rw [← hleft, ← hright, compare]
      rfl
  obtain ⟨factor, factor_pos, lift⟩ := target.traceBound
  have fieldExists (param : Input) (member : param ∈ region) :
      ∃ value : target.Carrier, EqOn (target.rep value) (field param) (centerSet dim center) := by
    obtain ⟨bound, control⟩ := field_control param (inside member)
    obtain ⟨value, agree, _⟩ := lift _ bound (signedAt member) control
    exact ⟨value, agree⟩
  let residual (param : Input) : target.Carrier :=
    if member : param ∈ region then (fieldExists param member).choose else 0
  have residual_rep {param : Input} (member : param ∈ region) :
      EqOn (target.rep (residual param)) (field param) (centerSet dim center) := by
    simpa only [residual, dite_eq_left member] using (fieldExists param member).choose_spec
  have derivExists (param : Input) (member : param ∈ region) (direction : Input) :=
    lift _ _ (signedDerivative param member direction) (derivative_control param (inside member) direction)
  let coord (param : Input) (member : param ∈ region) (direction : Input) : target.Carrier :=
    (derivExists param member direction).choose
  have coord_rep (param : Input) (member : param ∈ region) (direction : Input) :
      EqOn (target.rep (coord param member direction)) (derivative param direction)
        (centerSet dim center) :=
    (derivExists param member direction).choose_spec.1
  let derivLinear (param : Input) (member : param ∈ region) : Input →ₗ[ℝ] target.Carrier :=
    { toFun := coord param member
      map_add' := fun left right => by
        apply signedDescent_repUnique target
        intro point hpoint
        simp only [map_add, Pi.add_apply]
        rw [coord_rep param member (left + right) hpoint, map_add, Pi.add_apply,
          coord_rep param member left hpoint, coord_rep param member right hpoint]
      map_smul' := fun scalar direction => by
        apply signedDescent_repUnique target
        intro point hpoint
        simp only [map_smul, Pi.smul_apply]
        rw [coord_rep param member (scalar • direction) hpoint, map_smul, Pi.smul_apply,
          coord_rep param member direction hpoint]
        rfl }
  let deriv (param : Input) (member : param ∈ region) : Input →L[ℝ] target.Carrier :=
    (derivLinear param member).mkContinuous (factor * constant) fun direction => by
      change ‖coord param member direction‖ ≤ (factor * constant) * ‖direction‖
      simpa only [mul_assoc] using (derivExists param member direction).choose_spec.2
  have deriv_rep {param : Input} (member : param ∈ region) (direction : Input) :
      EqOn (target.rep (deriv param member direction)) (derivative param direction)
        (centerSet dim center) := coord_rep param member direction
  have hasDeriv {param : Input} (member : param ∈ region) :
      HasFDerivAt residual (deriv param member) param := by
    apply signedDescent_quadratic (constant := factor * constant)
    filter_upwards [region_open.mem_nhds member] with next hnext
    have agree : EqOn (target.rep (residual next - residual param - deriv param member (next - param)))
        (field next - field param - derivative param (next - param)) (centerSet dim center) := by
      intro point hpoint
      simp only [map_sub, Pi.sub_apply, residual_rep hnext hpoint, residual_rep member hpoint,
        deriv_rep member next hpoint, deriv_rep member param hpoint]
    have sign := signedDescent_sub (signedDescent_sub (signedAt hnext) (signedAt member))
      (signedDerivative param member (next - param))
    simpa only [mul_assoc] using signedDescent_repBound target lift agree sign
      (remainder_control param (inside member) next (inside hnext))
  have derivDist {param next : Input} (member : param ∈ region) (hnext : next ∈ region) :
      ‖deriv next hnext - deriv param member‖ ≤ (factor * constant) * ‖next - param‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg _))
    intro direction
    have agree : EqOn (target.rep ((deriv next hnext - deriv param member) direction))
        (derivative next direction - derivative param direction) (centerSet dim center) := by
      intro point hpoint
      simp only [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply,
        deriv_rep hnext direction hpoint, deriv_rep member direction hpoint]
    have sign := signedDescent_sub (signedDerivative next hnext direction)
      (signedDerivative param member direction)
    simpa only [mul_assoc] using signedDescent_repBound target lift agree sign
      (change_control param (inside member) next (inside hnext) direction)
  have region_nhds : region ∈ 𝓝 base := Metric.ball_mem_nhds _ small_pos
  refine ⟨residual, ?_, ?_⟩
  · apply ContDiffOn.contDiffAt _ region_nhds
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen region_open]
    refine ⟨fun param member => (hasDeriv member).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    apply Metric.continuousOn_iff.mpr
    intro param member ε εpos
    refine ⟨ε / (factor * constant), div_pos εpos (mul_pos factor_pos constant_pos), ?_⟩
    intro next hnext distance
    rw [dist_eq_norm, (hasDeriv hnext).fderiv, (hasDeriv member).fderiv]
    apply (derivDist member hnext).trans_lt
    rw [mul_comm, ← lt_div_iff₀ (mul_pos factor_pos constant_pos), ← dist_eq_norm]
    exact distance
  · filter_upwards [region_nhds] with param member
    exact residual_rep member

end Cartan.Proof
