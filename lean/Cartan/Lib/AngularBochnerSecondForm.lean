import Cartan.Lib.AngularBochnerFrames
import Cartan.Lib.AngularBochnerRegularity
import Cartan.Lib.AngularCylinderContactHessian
import Cartan.Lib.AngularCylinderContactNormal

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

local notation "D" => fderiv ℝ
variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

theorem Regular.distance_smooth (reg : Regular graph point) : ContDiffAt ℝ ∞ graph.distance point :=
  graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds reg.mem.1)

theorem Regular.defining_smooth (reg : Regular graph point) : ContDiffAt ℝ ∞ graph.defining point :=
  graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds reg.mem.1)

theorem Regular.normal_smooth (reg : Regular graph point) : ContDiffAt ℝ ∞ (normal graph) point :=
  smoothNormal reg.defining_smooth reg.length_pos.ne'

theorem Regular.extend_smooth (reg : Regular graph point) (vec : Point size) : ContDiffAt ℝ ∞ (extend graph vec) point :=
  smoothProjection reg.defining_smooth reg.length_pos.ne' contDiffAt_const

theorem Regular.near (reg : Regular graph point) : ∀ᶠ pos in 𝓝 point, pos ∈ graph.carrier → Regular graph pos := by
  have hc := (smoothPair (gradSmoothAt reg.distance_smooth) reg.normal_smooth).continuousAt
  filter_upwards [Filter.Tendsto.eventually_const_lt reg.pos hc] with pos hpos using fun hmem => ⟨hmem, hpos⟩

theorem Regular.surface_diff {field : Point size → ℝ} (reg : Regular graph point) (hf : ContDiffAt ℝ ∞ field point) :
    DifferentiableAt ℝ (graph.surfaceGrad field) point := (smoothSurfaceGrad reg.mem reg.pos hf).differentiableAt (by simp)

theorem Regular.variation_tangent (reg : Regular graph point) (vec : Point size) :
    Tangent graph point (normalVariation graph.defining point vec) :=
  ⟨tangent_mem reg.mem.2.1 _, (dot_comm _ _).trans (Contact.normal_variation_orthogonal
    (by simp [reg.mem.2.1]) ((gradSmoothAt reg.defining_smooth).differentiableAt (by simp)) reg.length_pos.ne' _)⟩

def shape (graph : LevelGraph size) (point left right : Point size) := pairing (D (normal graph) point left) right

def bend (graph : LevelGraph size) (point left right : Point size) : Point size :=
  (-inner ℝ left.2 right.2) • radial point - shape graph point left right • normal graph point

theorem Tangent.bend_orth {vec : Point size} (hv : Tangent graph point vec) (left right : Point size) :
    pairing (bend graph point left right) vec = 0 := by
  simp only [bend, dot_sub_left, dot_smul_left, hv.pair_radial, dot_comm (normal graph point) vec, hv.orth]; ring

theorem radial_diff : DifferentiableAt ℝ (radial (size := size)) point :=
  (differentiableAt_const (0 : ℝ)).prodMk differentiableAt_snd

theorem radial_deriv (vec : Point size) : D radial point vec = radial vec := by
  let linear := (0 : Point size →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Vector size))
  exact DFunLike.congr_fun (linear.fderiv (x := point)) vec

theorem Tangent.extend_deriv {vec : Point size} (hv : Tangent graph point vec) (reg : Regular graph point)
    (dir : Point size) : D (extend graph vec) point dir = bend graph point dir vec := by
  let raw := fun pos : Point size => tangent pos vec
  have hraw : DifferentiableAt ℝ raw point := (smoothTangent (order := ∞) (contDiffAt_const (c := vec))).differentiableAt (by simp)
  have hn := reg.normal_smooth.differentiableAt (by simp)
  have dRaw : D raw point dir = (-inner ℝ dir.2 vec.2) • radial point := by
    have eqraw : raw = fun pos => vec - pairing (radial pos) vec • radial pos := funext (fun _ => tangent_decomp _ _)
    rw [eqraw, fderiv_fun_sub (g := fun pos => pairing (radial pos) vec • radial pos) (differentiableAt_const vec) ((Contact.pair_diff radial_diff (differentiableAt_const vec)).smul radial_diff),
      fderiv_fun_smul (Contact.pair_diff radial_diff (differentiableAt_const vec)) radial_diff]
    have dcoef : D (fun pos => pairing (radial pos) vec) point dir = inner ℝ dir.2 vec.2 := by
      rw [Contact.pair_deriv (right := fun _ => vec) radial_diff (differentiableAt_const vec), radial_deriv]
      simp [pairing, radial]
    change D (fun _ => vec) point dir - (pairing (radial point) vec • D radial point dir +
      D (fun pos => pairing (radial pos) vec) point dir • radial point) = _
    simp [hv.pair_radial, dcoef, neg_smul]
  have hcoef := Contact.pair_diff hraw hn
  change D (fun pos => raw pos - pairing (raw pos) (normal graph pos) • normal graph pos) point dir = _
  rw [fderiv_fun_sub (g := fun pos => pairing (raw pos) (normal graph pos) • normal graph pos) hraw (hcoef.smul hn), fderiv_fun_smul hcoef hn]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Contact.pair_deriv hraw hn, dRaw,
    show raw point = vec from tangent_fixed hv.cyl, hv.orth, zero_smul, zero_add,
    dot_smul_left, dot_radial, show inner ℝ point.2 (normal graph point).2 = 0 from normal_mem reg.mem.2.1 _,
    mul_zero, add_zero, bend, shape, dot_comm vec (D (normal graph) point dir)]

theorem shape_eq_hessian (reg : Regular graph point) {left right : Point size}
    (hl : Tangent graph point left) (hr : Tangent graph point right) :
    shape graph point left right = (length (grad graph.defining point))⁻¹ * hessian graph.defining point left right := by
  have hg := (gradSmoothAt reg.defining_smooth).differentiableAt (by simp)
  have normalDeriv := DFunLike.congr_fun (fderiv_fun_smul (c := fun pos => (length (grad graph.defining pos))⁻¹)
    ((Contact.length_grad_diff hg reg.length_pos.ne').inv reg.length_pos.ne') hg) left
  change D (normal graph) point left = _ at normalDeriv
  have orth : pairing (grad graph.defining point) right = 0 := by
    rw [grad_eq_length_normal reg.length_pos, dot_smul_left, dot_comm _ right, hr.orth, mul_zero]
  simp only [shape, normalDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, dot_add_left, dot_smul_left, orth, mul_zero, add_zero,
    hessian, tangent_fixed hl.cyl, tangent_fixed hr.cyl]

theorem Tangent.surface_apply {vec : Point size} (hv : Tangent graph point vec) {field : Point size → ℝ}
    (hf : DifferentiableAt ℝ field point) : pairing (graph.surfaceGrad field point) vec = D field point vec :=
  (hv.pair_proj _).trans (dot_grad hf hv.cyl)

theorem shape_symm (reg : Regular graph point) {left right : Point size}
    (hl : Tangent graph point left) (hr : Tangent graph point right) : shape graph point left right = shape graph point right left := by
  have mixed {first second : Point size} (ha : Tangent graph point first) (hb : Tangent graph point second) :
      D (D graph.defining) point first second + D graph.defining point (bend graph point first second) = 0 := by
    have hdd := (reg.defining_smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hx := (reg.extend_smooth second).differentiableAt (by simp)
    have hz := ha.deriv_congr reg (hdd.clm_apply hx) (differentiableAt_const (0 : ℝ)) (by
      filter_upwards [reg.near] with pos near member
      have rp := near member
      have ht := rp.extension second
      rw [← dot_grad (rp.defining_smooth.differentiableAt (by simp)) ht.cyl, grad_eq_length_normal rp.length_pos,
        dot_smul_left, dot_comm _ (extend graph second pos), ht.orth, mul_zero])
    rw [Contact.eval_deriv hdd hx, hb.fixed, hb.extend_deriv reg] at hz
    simpa [add_comm] using hz
  have first := mixed hl hr
  have second := mixed hr hl
  have normEval : D graph.defining point (normal graph point) = length (grad graph.defining point) := by
    rw [← dot_grad (reg.defining_smooth.differentiableAt (by simp)) (normal_mem reg.mem.2.1 _)]
    conv_lhs => rw [grad_eq_length_normal reg.length_pos, dot_smul_left, reg.normal_unit, mul_one]
  rw [(reg.defining_smooth.isSymmSndFDerivAt (by simp)).eq left right] at first
  simp only [bend, map_sub, map_smul, smul_eq_mul, normEval, real_inner_comm left.2 right.2] at first second
  exact (mul_right_cancel₀ reg.length_pos.ne') (by linarith)

theorem bend_symm (reg : Regular graph point) {left right : Point size} (hl : Tangent graph point left)
    (hr : Tangent graph point right) : bend graph point left right = bend graph point right left := by
  simp only [bend, real_inner_comm left.2 right.2, shape_symm reg hl hr]

theorem surface_hessian_symm (reg : Regular graph point) {field : Point size → ℝ} (hf : ContDiffAt ℝ ∞ field point)
    {left right : Point size} (hl : Tangent graph point left) (hr : Tangent graph point right) :
    pairing (D (graph.surfaceGrad field) point left) right = pairing (D (graph.surfaceGrad field) point right) left := by
  have mixed {first second : Point size} (ha : Tangent graph point first) (hb : Tangent graph point second) :
      pairing (D (graph.surfaceGrad field) point first) second =
        D field point (bend graph point first second) + D (D field) point first second := by
    have hg := reg.surface_diff hf
    have hx := (reg.extend_smooth second).differentiableAt (by simp)
    have hdd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have heq := ha.deriv_congr reg (Contact.pair_diff hg hx) (hdd.clm_apply hx) (by
      filter_upwards [reg.near, (hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with pos near hpos mem
      exact ((near mem).extension second).surface_apply (hpos.differentiableAt (by simp)))
    have hgrad : Tangent graph point (graph.surfaceGrad field point) := reg.extension (grad field point)
    rw [Contact.pair_deriv hg hx, Contact.eval_deriv hdd hx, hb.fixed, hb.extend_deriv reg,
      dot_comm (graph.surfaceGrad field point) (bend _ _ _ _), hgrad.bend_orth, zero_add] at heq
    exact heq
  rw [mixed hl hr, mixed hr hl, bend_symm reg hl hr, (hf.isSymmSndFDerivAt (by simp)).eq left right]

end Cartan.AngularCylinder.Bochner
