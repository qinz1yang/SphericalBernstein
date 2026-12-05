import Mathlib

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cartan.Variation

structure Jet (field : ℝ → ℝ) (value slope accel : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 field 0
  val_eq : field 0 = value
  slope_eq : deriv field 0 = slope
  accel_eq : iteratedDeriv 2 field 0 = accel

namespace Jet

variable {f g : ℝ → ℝ} {a b c d e k : ℝ}

theorem ofSmooth (hs : ContDiffAt ℝ 2 f 0) : Jet f (f 0) (deriv f 0) (iteratedDeriv 2 f 0) :=
  ⟨hs, rfl, rfl, rfl⟩

theorem hasDerivAt_deriv (hf : Jet f a b c) : HasDerivAt (deriv f) c 0 := by
  rw [← hf.accel_eq, show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hf.smooth.derivWithin (m := 1) le_rfl).differentiableAt (by decide) |>.hasDerivAt

theorem const (value : ℝ) : Jet (fun _ => value) value 0 0 := by
  constructor <;> simp [contDiffAt_const, iteratedDeriv_succ]

theorem id : Jet (fun t => t) 0 1 0 := by
  refine ⟨contDiffAt_id, rfl, by simp, ?_⟩
  simp [iteratedDeriv_succ]

theorem congr (hf : Jet f a b c) (heq : g =ᶠ[𝓝 0] f) : Jet g a b c :=
  ⟨hf.smooth.congr_of_eventuallyEq heq, heq.eq_of_nhds.trans hf.val_eq,
    heq.deriv_eq.trans hf.slope_eq, (heq.iteratedDeriv_eq 2).trans hf.accel_eq⟩

theorem add (hf : Jet f a b c) (hg : Jet g d e k) :
    Jet (fun t => f t + g t) (a+d) (b+e) (c+k) := by
  refine ⟨hf.smooth.add hg.smooth, by simp [hf.val_eq,hg.val_eq], ?_, ?_⟩
  · rw [deriv_fun_add (hf.smooth.differentiableAt (by decide)) (hg.smooth.differentiableAt (by decide)), hf.slope_eq, hg.slope_eq]
  · exact (iteratedDeriv_add hf.smooth hg.smooth).trans (by rw [hf.accel_eq, hg.accel_eq])

theorem mul (hf : Jet f a b c) (hg : Jet g d e k) :
    Jet (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+2*b*e+a*k) := by
  refine ⟨hf.smooth.mul hg.smooth, by simp [hf.val_eq,hg.val_eq], ?_, ?_⟩
  · rw [deriv_fun_mul (hf.smooth.differentiableAt (by decide)) (hg.smooth.differentiableAt (by decide)),
      hf.slope_eq, hg.slope_eq, hf.val_eq, hg.val_eq]
  · change iteratedDeriv 2 (f * g) 0 = _
    rw [iteratedDeriv_mul hf.smooth hg.smooth]
    norm_num [Finset.sum_range_succ, Nat.choose, hf.accel_eq, hg.accel_eq, hf.slope_eq, hg.slope_eq, hf.val_eq, hg.val_eq]
    <;> ring

theorem comp (hf : Jet f a b c) (hg : Jet g 0 e k) :
    Jet (fun t => f (g t)) a (b*e) (c*e^2+b*k) := by
  have hs : ContDiffAt ℝ 2 f (g 0) := by rw [hg.val_eq]; exact hf.smooth
  refine ⟨hs.comp 0 hg.smooth, by rw [hg.val_eq,hf.val_eq], ?_, ?_⟩
  · exact (deriv_comp 0 (hs.differentiableAt (by decide)) (hg.smooth.differentiableAt (by decide))).trans
      (by rw [hg.val_eq,hf.slope_eq,hg.slope_eq])
  · exact (iteratedDeriv_comp_two hs hg.smooth).trans (by rw [hg.val_eq,hf.accel_eq,hg.slope_eq,hf.slope_eq,hg.accel_eq])

theorem sin : Jet Real.sin 0 1 0 := by
  constructor <;> simp [Real.contDiff_sin.contDiffAt, iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos]

theorem cos : Jet Real.cos 1 0 (-1) := by
  constructor <;> simp [Real.contDiff_cos.contDiffAt, iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos, deriv.fun_neg]

theorem sqrt (hf : Jet f a b c) (ha : 0 < a) : Jet (fun t => Real.sqrt (f t))
    (Real.sqrt a) (b / (2 * Real.sqrt a)) (c / (2 * Real.sqrt a) - b^2 / (4 * Real.sqrt a ^ 3)) := by
  have hfpos : 0 < f 0 := hf.val_eq ▸ ha
  have hs := ofSmooth (hf.smooth.sqrt hfpos.ne')
  have hsq := (hs.mul hs).congr (g := f) (by
    filter_upwards [hf.smooth.continuousAt.tendsto.eventually_const_lt hfpos] with t ht
    exact (Real.mul_self_sqrt ht.le).symm)
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hfirst := hsq.slope_eq.symm.trans hf.slope_eq
  have hsecond := hsq.accel_eq.symm.trans hf.accel_eq
  simp only [hf.val_eq] at hfirst hsecond hs
  refine ⟨hs.smooth, by rw [hf.val_eq], ?_, ?_⟩
  · apply (eq_div_iff (by positivity)).2; linarith only [hfirst]
  · rw [← hfirst, ← hsecond]; field_simp; ring

end Jet

theorem movingAngularScalarHessian {jacobian angular mixed : ℝ → ℝ}
    (base speed height transported curvature squaredShape dimension : ℝ)
    (hj : Jet jacobian 1 (curvature * height) ((curvature^2 - squaredShape - dimension) * height^2))
    (ha : ContDiffAt ℝ 2 angular 0) (hm : ContDiffAt ℝ 2 mixed 0) :
    HasDerivAt (deriv (fun t : ℝ => base * jacobian t * Real.sqrt
      (1 + t ^ 2 * angular t + (speed + t * transported + t * Real.sin (t * height) * mixed t)^2)))
      (base * Real.sqrt (1+speed^2) * (transported^2/(1+speed^2)^2 + angular 0/(1+speed^2) +
       2*curvature*speed*height*transported/(1+speed^2) + 2*speed*height*mixed 0/(1+speed^2) +
       (curvature^2 - squaredShape - dimension)*height^2)) 0 := by
  have js := Jet.sin.comp (by simpa using Jet.id.mul (Jet.const height))
  have jb := ((Jet.const speed).add (Jet.id.mul (Jet.const transported))).add ((Jet.id.mul js).mul (Jet.ofSmooth hm))
  have jr := ((Jet.const 1).add ((Jet.id.mul Jet.id).mul (Jet.ofSmooth ha))).add (jb.mul jb)
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one] at jr
  have hpos : 0 < 1 + speed * speed := by nlinarith [sq_nonneg speed]
  have jj := (((Jet.const base).mul hj).mul (jr.sqrt hpos)).hasDerivAt_deriv
  simp only [← sq, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one] at jj
  apply jj.congr_deriv
  have hr := Real.sq_sqrt (show 0 ≤ 1 + speed^2 by positivity)
  have hroot : 0 < Real.sqrt (1+speed^2) := Real.sqrt_pos.2 (by positivity)
  generalize Real.sqrt (1+speed^2) = root at *
  rw [← hr]; field_simp; ring_nf
  rw [show speed^2 = root^2 - 1 by linarith only [hr]]; ring

end Cartan.Variation
