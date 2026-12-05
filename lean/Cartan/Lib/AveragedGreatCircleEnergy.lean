import Cartan.Lib.SphericalOrthogonalAverage
import Cartan.Lib.AntiperiodicCircleWirtinger

noncomputable section

open MeasureTheory Set Real Filter
open scoped InnerProductSpace Topology

namespace Cartan.SphericalAverage

theorem exists_move_frame {dim : ℕ} {x v y w : Vec dim} (hx : ‖x‖ = ‖y‖) (hv : ‖v‖ = ‖w‖)
    (orth : ⟪x, v⟫_ℝ = ⟪y, w⟫_ℝ) :
    ∃ rot : Group dim, move rot x = y ∧ move rot v = w := by
  obtain ⟨first, hfirst⟩ := exists_move hx
  let plane := (ℝ ∙ (move first v - w))ᗮ
  let adjust : Group dim := Unitary.linearIsometryEquiv.symm plane.reflection
  have fix : y ∈ plane := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm, inner_sub_right, ← hfirst]
    change ⟪first.val x, first.val v⟫_ℝ - _ = 0
    rw [Unitary.inner_map_map, orth, hfirst]
    ring
  refine ⟨adjust * first, ?_, ?_⟩
  · rw [move_mul, hfirst]
    exact plane.reflection_mem_subspace_eq_self fix
  · rw [move_mul]
    exact Submodule.reflection_sub ((norm_move first v).trans hv)

def arc {dim : ℕ} (x v : Vec dim) (t : ℝ) := cos t • x + sin t • v
def arcVelocity {dim : ℕ} (x v : Vec dim) (t : ℝ) := -sin t • x + cos t • v

theorem arc_frame {dim : ℕ} {x v : Vec dim} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪x, v⟫_ℝ = 0)
    (t : ℝ) : ‖arc x v t‖ = 1 ∧ ‖arcVelocity x v t‖ = 1 ∧ ⟪arc x v t, arcVelocity x v t⟫_ℝ = 0 := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [arc, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
      hx, hv, Real.norm_eq_abs, sq_abs, cos_sq_add_sin_sq]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [arcVelocity, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
      hx, hv, Real.norm_eq_abs, sq_abs, sin_sq_add_cos_sq]
  · have hvo : ⟪v, x⟫_ℝ = 0 := (real_inner_comm x v).trans ho
    simp [arc, arcVelocity, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, hvo, hx, hv]
    ring

def frameDensity {dim : ℕ} (field : Vec dim → ℝ) (x v : Vec dim) : ℝ :=
  (fderiv ℝ field x v) ^ 2 - field x ^ 2

set_option maxHeartbeats 1000000 in
theorem rotation_pair_energy {dim : ℕ} (field : Vec dim → ℝ)
    (smooth : ∀ p, ‖p‖ = 1 → ContDiffAt ℝ 1 field p) (anti : ∀ p, ‖p‖ = 1 → field (-p) = -field p)
    {x v : Vec dim} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (ortho : ⟪x, v⟫_ℝ = 0) :
    0 ≤ ∫ rot, frameDensity field (move rot x) (move rot v) ∂haar dim := by
  let integrand := fun pair : ℝ × Group dim => frameDensity field
    (move pair.2 (arc x v pair.1)) (move pair.2 (arcVelocity x v pair.1))
  have unit (t : ℝ) := arc_frame hx hv ortho t
  have arcCont : Continuous (arc x v) := (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)
  have velCont : Continuous (arcVelocity x v) := (continuous_sin.neg.smul continuous_const).add (continuous_cos.smul continuous_const)
  have positions : Continuous (fun pair : ℝ × Group dim => move pair.2 (arc x v pair.1)) :=
    (continuous_move dim).comp (continuous_snd.prodMk (arcCont.comp continuous_fst))
  have velocities : Continuous (fun pair : ℝ × Group dim => move pair.2 (arcVelocity x v pair.1)) :=
    (continuous_move dim).comp (continuous_snd.prodMk (velCont.comp continuous_fst))
  have c : Continuous integrand := by
    apply continuous_iff_continuousAt.mpr
    intro pair
    have sm := smooth _ ((norm_move pair.2 _).trans (unit pair.1).1)
    let atPos := fun arg : ℝ × Group dim => move arg.2 (arc x v arg.1)
    have cf := sm.continuousAt.comp (x := pair) (f := atPos) positions.continuousAt
    have cd := (sm.continuousAt_fderiv (by simp)).comp (x := pair) (f := atPos) positions.continuousAt
    exact ((cd.clm_apply velocities.continuousAt).pow 2).sub (cf.pow 2)
  have onCircle (rot : Group dim) : 0 ≤ ∫ t in (0 : ℝ)..π, integrand (t, rot) := by
    let pos := fun t => move rot (arc x v t)
    have hd (t : ℝ) : HasDerivAt pos (move rot (arcVelocity x v t)) t := by
      apply rot.val.hasFDerivAt.comp_hasDerivAt t
      change HasDerivAt (fun y => cos y • x + sin y • v) (-sin t • x + cos t • v) t
      exact ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const v)
    have sm (t : ℝ) := smooth (pos t) ((norm_move rot _).trans (unit t).1)
    have cs : ContDiff ℝ 1 (field ∘ pos) := by
      apply contDiff_iff_contDiffAt.mpr
      intro t
      apply (sm t).comp t
      exact rot.val.contDiff.contDiffAt.comp t (by unfold arc; fun_prop)
    have odd (t : ℝ) : (field ∘ pos) (t + π) = -(field ∘ pos) t := by
      have pneg : pos (t + π) = -pos t := by
        change rot.val _ = -rot.val _
        rw [← map_neg]
        simp [arc, neg_add_rev, add_comm]
      rw [Function.comp_apply, pneg]
      exact anti _ ((norm_move rot _).trans (unit t).1)
    have dc (t : ℝ) : deriv (field ∘ pos) t = fderiv ℝ field (pos t) (move rot (arcVelocity x v t)) :=
      ((sm t).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
    simpa only [dc, Function.comp_apply, integrand, frameDensity, pos] using
      Round.antiperiodic_circle_wirtinger _ cs odd
  have average (t : ℝ) : (∫ rot, integrand (t, rot) ∂haar dim) =
      ∫ rot, frameDensity field (move rot x) (move rot v) ∂haar dim := by
    obtain ⟨rot, hp, hw⟩ := exists_move_frame (hx.trans (unit t).1.symm) (hv.trans (unit t).2.1.symm)
      (ortho.trans (unit t).2.2.symm)
    change (∫ g, frameDensity field (move g (arc x v t)) (move g (arcVelocity x v t)) ∂haar dim) = _
    rw [← hp, ← hw]
    exact integral_mul_right_eq_self (fun g => frameDensity field (move g x) (move g v)) rot
  let interval := Icc (0 : ℝ) π
  let : SigmaFinite (haar dim) := IsFiniteMeasure.toSigmaFinite _
  have int : Integrable integrand ((volume.restrict interval).prod (haar dim)) := by
    have hi := c.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod (haar dim))
      ((isCompact_Icc (a := 0) (b := π)).prod (isCompact_univ : IsCompact (univ : Set (Group dim))))
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, interval] using hi
  have nonnegative : 0 ≤ ∫ rot, (∫ t in (0 : ℝ)..π, integrand (t, rot)) ∂haar dim := integral_nonneg onCircle
  simp only [intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc] at nonnegative
  change 0 ≤ ∫ rot, ∫ t in interval, integrand (t, rot) ∂volume ∂haar dim at nonnegative
  rw [integral_integral_swap (f := fun (g : Group dim) (t : ℝ) => integrand (t, g)) int.swap] at nonnegative
  simp only [average, integral_const, Measure.real, Measure.restrict_apply_univ, interval,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul] at nonnegative
  exact nonneg_of_mul_nonneg_right nonnegative pi_pos

end Cartan.SphericalAverage
