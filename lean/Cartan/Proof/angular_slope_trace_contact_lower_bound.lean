import Cartan.Spec.angular_slope_trace_contact_lower_bound
import Cartan.Lib.AngularCylinderContactContractions
import Cartan.Lib.AngularCylinderContactNormal
import Cartan.Proof.angular_slope_trace_contact_lower_bound.Scalar

noncomputable section

open scoped ContDiff Topology
open Cartan.AngularCylinder Cartan.AngularCylinder.Contact

namespace Cartan.Proof

theorem angular_slope_trace_contact_lower_bound : Cartan.Spec.angular_slope_trace_contact_lower_bound := by
  intro size graph center quotient prescribed point speed curvature thirdSize traceSize traceGrad force forceGrad scale
    hcarrier hpositive hslope hK hT hforce hregular hjets
  dsimp only
  rintro ⟨hrate, hchange⟩
  obtain ⟨hcReg, hqReg, hpReg⟩ := hregular
  obtain ⟨hspeed, hhess, hthird, hq, hdq, hc, hp, hdc, hdp⟩ := hjets
  let dir := graph.surfaceGrad graph.distance point
  let slope := length dir
  let value := graph.distance point
  let normal := unitNormal graph.defining
  let parallel := unitNormal graph.distance
  let rate := normalVariation graph.defining point dir
  let weight := fun pos => pairing (grad graph.distance pos) (normal pos)
  let parallelTerm := fun pos => hessian graph.distance pos (parallel pos) (parallel pos)
  let normalTerm := fun pos => hessian graph.distance pos (normal pos) (normal pos)
  change slope ≤ 1 / 4 at hslope
  change length rate ≤ 3 * curvature * slope at hrate
  have hs : 0 ≤ slope := length_nonneg _
  have hx : inner ℝ point.2 point.2 = 1 := by rw [real_inner_self_eq_norm_sq, hcarrier.2.1]; norm_num
  have nh := graph.tube_open.mem_nhds hcarrier.1
  have ha := graph.smooth_distance.contDiffAt nh
  have hdef := graph.smooth_defining.contDiffAt nh
  have had := ha.differentiableAt (by simp)
  have hgrad := (gradSmoothAt ha).differentiableAt (by simp)
  have hgd := (gradSmoothAt hdef).differentiableAt (by simp)
  have hQ := distance_length_ge hcarrier
  have haNe : length (grad graph.distance point) ≠ 0 := by linarith only [hQ]
  have hgNe := defining_length_ne hpositive
  have hn : DifferentiableAt ℝ normal point := normal_diff hgd hgNe
  have hn0 : DifferentiableAt ℝ parallel point := normal_diff hgrad haNe
  have hu : length (normal point) = 1 := normal_length hgNe
  have hu0 : length (parallel point) = 1 := normal_length haNe
  have ht : IsTangent point dir := surface_grad_mem hx _
  have htN : IsTangent point (normal point) := normal_mem hx _
  have htP : IsTangent point (parallel point) := normal_mem hx _
  have hgap : length (parallel point - normal point) ≤ 2 * slope := by
    change _ ≤ 2 * length (graph.surfaceGrad graph.distance point)
    rw [surface_grad_eq hx]
    exact normalized_close hQ (normalized_self hgNe) hpositive.le
  have hpar := parallel_variation_le hx ht hgrad hQ hK hhess
  have hdelta : |parallelTerm point - normalTerm point| ≤ 4 * curvature * slope :=
    hessian_diagonal_bound htP htN hu0 hu hgap hK hhess
  have hddelta : |fderiv ℝ parallelTerm point dir - fderiv ℝ normalTerm point dir| ≤
      (4 * thirdSize + 8 * curvature ^ 2) * slope ^ 2 + 4 * curvature * scale ^ 2 * |value| * slope :=
    contraction_derivative_bound ha hx ht hn0 hn hu0 hu hgap hpar hchange hK hT hhess hthird
  have hw : |weight point| ≤ speed := calc
    _ ≤ _ := pair_abs_le (grad graph.distance point) (normal point)
    _ ≤ _ := by rwa [hu, mul_one]
  have hdw : |fderiv ℝ weight point dir| ≤ 3 * curvature * slope := by
    rw [weight_deriv hx (show dir = graph.surfaceGrad graph.distance point from rfl) hgrad hgd hgNe]
    have hpRate := (pair_abs_le dir rate).trans (mul_le_mul_of_nonneg_left hrate hs)
    have hentry := hhess dir (normal point)
    rw [hu, mul_one] at hentry
    calc
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hpRate hentry)
      _ ≤ _ := by
        change slope * (3 * curvature * slope) + curvature * slope ≤ _
        have hsmall : 3 * slope ≤ 2 := by linarith only [hslope]
        linarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hK hs)]
  have hda : fderiv ℝ graph.distance point dir = slope ^ 2 := by
    rw [← pairing_grad_apply had dir ht]
    change pairing _ (graph.surfaceGrad graph.distance point) = length (graph.surfaceGrad graph.distance point) ^ 2
    rw [surface_grad_eq hx]; exact pair_residual (normalized_self hgNe)
  have hcD := hcReg.differentiableOn_one.differentiableAt nh
  have hqD := hqReg.differentiableOn_one.differentiableAt nh
  have hpD := hpReg.differentiableOn_one.differentiableAt nh
  have directional {field : Point size → ℝ} {bound : ℝ} (hd : DifferentiableAt ℝ field point)
      (hb : length (grad field point) ≤ bound) : |fderiv ℝ field point dir| ≤ bound * slope := by
    rw [← pairing_grad_apply hd dir ht]
    exact (pair_abs_le _ _).trans (mul_le_mul_of_nonneg_right hb hs)
  have hwD : DifferentiableAt ℝ weight point := pair_diff hgrad hn
  have hparD : DifferentiableAt ℝ parallelTerm point := contraction_diff ha hn0
  have hnorD : DifferentiableAt ℝ normalTerm point := contraction_diff ha hn
  let trace := graph.traceRemainder center quotient prescribed
  have htrace : trace point = -(center point + value * quotient point) + weight point * prescribed point +
      (parallelTerm point - normalTerm point) := by
    change 0 - (center point + value * quotient point) + weight point * prescribed point +
      parallelTerm point - normalTerm point = _
    ring
  have hneg := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) point).sub
    (hcD.hasFDerivAt.add (had.hasFDerivAt.mul hqD.hasFDerivAt))
  have hfull := ((hneg.add (hwD.hasFDerivAt.mul hpD.hasFDerivAt)).add hparD.hasFDerivAt).sub hnorD.hasFDerivAt
  have htraceD : fderiv ℝ trace point dir = 0 - (fderiv ℝ center point dir +
      (value * fderiv ℝ quotient point dir + quotient point * fderiv ℝ graph.distance point dir)) +
      (weight point * fderiv ℝ prescribed point dir + prescribed point * fderiv ℝ weight point dir) +
      fderiv ℝ parallelTerm point dir - fderiv ℝ normalTerm point dir := DFunLike.congr_fun hfull.fderiv dir
  apply AngularTraceContact.combine hs (length_nonneg rate) hrate hforce hc hq hp hw
    (directional hcD hdc) (directional hqD hdq) (directional hpD hdp) hdw hdelta hddelta htrace
  change fderiv ℝ trace point dir = _
  rw [htraceD, hda]; ring

end Cartan.Proof
