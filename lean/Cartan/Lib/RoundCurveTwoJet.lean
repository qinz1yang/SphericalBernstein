import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Round

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure CurveJet (curve : ℝ → E) (point speed accel : E) : Prop where
  at_zero : curve 0 = point
  differential : ∃ field : ℝ → E, field 0 = speed ∧
    (∀ᶠ step in 𝓝 0, HasDerivAt curve (field step) step) ∧ HasDerivAt field accel 0

namespace CurveJet

variable {curve : ℝ → E} {point speed accel : E}

theorem velocity (jet : CurveJet curve point speed accel) : HasDerivAt curve speed 0 := by
  obtain ⟨field, hv, hfield, _⟩ := jet.differential
  exact hv ▸ hfield.self_of_nhds

theorem acceleration (jet : CurveJet curve point speed accel) : HasDerivAt (deriv curve) accel 0 := by
  obtain ⟨field, _, hfield, hacc⟩ := jet.differential
  exact hacc.congr_of_eventuallyEq (hfield.mono fun _ h => h.deriv)

theorem const (value : E) : CurveJet (fun _ => value) value 0 0 :=
  ⟨rfl, fun _ => 0, rfl, Eventually.of_forall fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem line (base direction : E) : CurveJet (fun step : ℝ => base + step • direction) base direction 0 := by
  refine ⟨by simp, fun _ => direction, rfl, Eventually.of_forall fun step => ?_, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id step).smul_const direction).const_add base

theorem map (jet : CurveJet curve point speed accel) (op : E →L[ℝ] F) :
    CurveJet (fun step => op (curve step)) (op point) (op speed) (op accel) := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  refine ⟨congrArg op jet.at_zero, fun step => op (field step), congrArg op hv, ?_, op.hasFDerivAt.comp_hasDerivAt _ ha⟩
  exact hd.mono fun step h => op.hasFDerivAt.comp_hasDerivAt step h

theorem add {other : ℝ → E} {pos vel acc : E} (jet : CurveJet curve point speed accel)
    (next : CurveJet other pos vel acc) : CurveJet (curve + other) (point + pos) (speed + vel) (accel + acc) := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  obtain ⟨field', hv', hd', ha'⟩ := next.differential
  refine ⟨congrArg₂ (· + ·) jet.at_zero next.at_zero, field + field', congrArg₂ (· + ·) hv hv', ?_, ha.add ha'⟩
  filter_upwards [hd, hd'] with step hs hs' using hs.add hs'

theorem smul {coef : ℝ → ℝ} {val rate acc : ℝ} (hc : CurveJet coef val rate acc)
    (jet : CurveJet curve point speed accel) : CurveJet (coef • curve) (val • point)
      (val • speed + rate • point) ((val • accel + rate • speed) + (rate • speed + acc • point)) := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  obtain ⟨coef', hv', hd', ha'⟩ := hc.differential
  refine ⟨by simp [hc.at_zero, jet.at_zero], fun step => coef step • field step + coef' step • curve step,
    by simp only [hc.at_zero, jet.at_zero, hv, hv'], ?_, ?_⟩
  · filter_upwards [hd, hd'] with step hs hs' using hs'.smul hs
  · simpa only [Pi.smul_def', Pi.add_def, hc.at_zero, jet.at_zero, hv, hv'] using ((hc.velocity.smul ha).add (ha'.smul jet.velocity))

theorem comp (jet : CurveJet curve point speed accel) {field : E → F} (hs : ContDiffAt ℝ ∞ field point) :
    CurveJet (field ∘ curve) (field point) (fderiv ℝ field point speed)
      (fderiv ℝ (fderiv ℝ field) point speed speed + fderiv ℝ field point accel) := by
  obtain ⟨vel, hv, hd, ha⟩ := jet.differential
  have hc : Tendsto curve (𝓝 0) (𝓝 point) := jet.at_zero ▸ jet.velocity.continuousAt.tendsto
  have hnear := hc.eventually ((hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
  have hD : DifferentiableAt ℝ (fderiv ℝ field) point :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  refine ⟨congrArg field jet.at_zero, fun step => fderiv ℝ field (curve step) (vel step), by simp only [jet.at_zero, hv], ?_, ?_⟩
  · filter_upwards [hd, hnear] with step hstep hsmooth using
      (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt step hstep
  · have hD' := (jet.at_zero.symm ▸ hD).hasFDerivAt.comp_hasDerivAt 0 jet.velocity
    simpa only [Function.comp_apply, jet.at_zero, hv] using hD'.clm_apply ha

theorem congr {other : ℝ → E} (jet : CurveJet curve point speed accel) (he : other =ᶠ[𝓝 0] curve) :
    CurveJet other point speed accel := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  refine ⟨he.self_of_nhds.trans jet.at_zero, field, hv, ?_, ha⟩
  filter_upwards [hd, eventually_eventually_nhds.mpr he] with step hs hlocal using hs.congr_of_eventuallyEq hlocal

theorem prod {other : ℝ → F} {pos vel acc : F} (jet : CurveJet curve point speed accel)
    (next : CurveJet other pos vel acc) :
    CurveJet (fun step => (curve step, other step)) (point, pos) (speed, vel) (accel, acc) := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  obtain ⟨field', hv', hd', ha'⟩ := next.differential
  refine ⟨Prod.ext jet.at_zero next.at_zero, fun step => (field step, field' step), Prod.ext hv hv', ?_, ha.prodMk ha'⟩
  filter_upwards [hd, hd'] with step hs hs' using hs.prodMk hs'

theorem reparam (jet : CurveJet curve point speed accel) (factor : ℝ) :
    CurveJet (fun step => curve (factor * step)) point (factor • speed) ((factor * factor) • accel) := by
  obtain ⟨field, hv, hd, ha⟩ := jet.differential
  have lin (step : ℝ) : HasDerivAt (fun x : ℝ => factor * x) factor step := by simpa using (hasDerivAt_id step).const_mul factor
  have ht : Tendsto (fun x : ℝ => factor * x) (𝓝 0) (𝓝 0) := by simpa using (lin 0).continuousAt.tendsto
  refine ⟨by simp [jet.at_zero], fun step => factor • field (factor * step), by simp [hv], ?_, ?_⟩
  · filter_upwards [ht.eventually hd] with step hs using hs.scomp step (lin step)
  · simpa [smul_smul, Pi.smul_def, Function.comp_def] using ((ha.scomp_of_eq 0 (lin 0) (by simp)).const_smul factor)

theorem scalar_comp {source : ℝ → ℝ} {pos vel acc : ℝ} (jet : CurveJet source pos vel acc)
    {field slope : ℝ → ℝ} {bend : ℝ} (hd : ∀ x, HasDerivAt field (slope x) x)
    (ha : HasDerivAt slope bend pos) : CurveJet (field ∘ source) (field pos) (slope pos * vel)
      (bend * vel * vel + slope pos * acc) := by
  obtain ⟨rate, hv, hr, hacc⟩ := jet.differential
  refine ⟨congrArg field jet.at_zero, fun step => slope (source step) * rate step, by simp [jet.at_zero, hv], ?_, ?_⟩
  · exact hr.mono fun step hs => (hd _).comp step hs
  · simpa only [Function.comp_apply, Pi.mul_def, jet.at_zero, hv] using ((ha.comp_of_eq 0 jet.velocity jet.at_zero.symm).mul hacc)

theorem inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {path : ℝ → V} {pos vel acc : V} (jet : CurveJet path pos vel acc) :
    CurveJet (fun step => ⟪path step, path step⟫_ℝ) ⟪pos, pos⟫_ℝ
      (⟪pos, vel⟫_ℝ + ⟪vel, pos⟫_ℝ)
      ((⟪pos, acc⟫_ℝ + ⟪vel, vel⟫_ℝ) + (⟪vel, vel⟫_ℝ + ⟪acc, pos⟫_ℝ)) := by
  obtain ⟨rate, hv, hr, hacc⟩ := jet.differential
  refine ⟨by rw [jet.at_zero], fun t => ⟪path t, rate t⟫_ℝ + ⟪rate t, path t⟫_ℝ, by simp only [jet.at_zero, hv], ?_, ?_⟩
  · exact hr.mono fun _ hs => hs.inner ℝ hs
  · simpa only [Pi.add_def, jet.at_zero, hv] using (jet.velocity.inner ℝ hacc).add (hacc.inner ℝ jet.velocity)

theorem sphere_constraints {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {path : ℝ → V} {pos vel acc : V} (jet : CurveJet path pos vel acc) (hu : ∀ᶠ step in 𝓝 0, ‖path step‖ = 1) :
    ⟪vel, pos⟫_ℝ = 0 ∧ ⟪acc, pos⟫_ℝ = -⟪vel, vel⟫_ℝ := by
  have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 0] fun step => ⟪path step, path step⟫_ℝ :=
    hu.mono fun _ h => by simp [real_inner_self_eq_norm_sq, h]
  have jet' := jet.inner_self.congr he
  have hv := jet'.velocity.unique (hasDerivAt_const 0 (1 : ℝ))
  have ha := jet'.acceleration.unique (CurveJet.const (1 : ℝ)).acceleration
  rw [real_inner_comm vel pos] at hv
  rw [real_inner_comm acc pos] at ha
  constructor <;> linarith

end CurveJet
end Cartan.Round
