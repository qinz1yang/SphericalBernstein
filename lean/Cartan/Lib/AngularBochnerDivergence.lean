import Cartan.Lib.AngularBochnerSecondForm

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

local notation "D" => fderiv ℝ
variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

abbrev direction (graph : LevelGraph size) := graph.surfaceGrad graph.distance

theorem Regular.direction_tangent (reg : Regular graph point) : Tangent graph point (direction graph point) :=
  reg.extension _

theorem Regular.direction_smooth (reg : Regular graph point) : ContDiffAt ℝ ∞ (direction graph) point :=
  smoothSurfaceGrad reg.mem reg.pos reg.distance_smooth

def entry (graph : LevelGraph size) (field : Point size → Point size) (vec point : Point size) :=
  pairing (D field point (extend graph vec point)) (extend graph vec point)

def divergence (graph : LevelGraph size) (field : Point size → Point size) (point : Point size) :=
  ∑ index, entry graph field (cylinderBasis index) point

theorem drift_eq (graph : LevelGraph size) (drift : ℝ → ℝ) (field : Point size → ℝ) (point : Point size) :
    graph.driftLaplacian drift field point = divergence graph (graph.surfaceGrad field) point +
      drift point.1 * (graph.surfaceGrad field point).1 := by
  rw [divergence, Fintype.sum_option]; rfl

theorem entry_smooth {field : Point size → Point size} (reg : Regular graph point)
    (hf : ContDiffAt ℝ ∞ field point) (vec : Point size) : ContDiffAt ℝ ∞ (entry graph field vec) point :=
  smoothPair ((hf.fderiv_right (m := ∞) (by simp)).clm_apply (reg.extend_smooth vec)) (reg.extend_smooth vec)

theorem divergence_smooth {field : Point size → Point size} (reg : Regular graph point)
    (hf : ContDiffAt ℝ ∞ field point) : ContDiffAt ℝ ∞ (divergence graph field) point := by
  exact ContDiffAt.sum (fun _ _ => entry_smooth reg hf _)

theorem entry_deriv {field : Point size → Point size} (reg : Regular graph point)
    (hf : ContDiffAt ℝ ∞ field point) (vec dir : Point size) : D (entry graph field vec) point dir =
      pairing (D field point (extend graph vec point)) (D (extend graph vec) point dir) +
      pairing (D field point (D (extend graph vec) point dir) + D (D field) point dir (extend graph vec point))
        (extend graph vec point) := by
  have hdd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hx := (reg.extend_smooth vec).differentiableAt (by simp)
  unfold entry
  rw [Contact.pair_deriv (hdd.clm_apply hx) hx, Contact.eval_deriv hdd hx]

theorem divergence_deriv {field : Point size → Point size} (reg : Regular graph point)
    (hf : ContDiffAt ℝ ∞ field point) (dir : Point size) : D (divergence graph field) point dir =
      ∑ index, D (entry graph field (frame graph point index)) point dir := by
  let form := fun pos : Point size =>
    ((pairingForm (size := size)).compl₁₂ ((D field pos).comp (projCL graph pos)).toLinearMap
      (projCL graph pos).toLinearMap)
  have eval (pos vec : Point size) : form pos vec vec = entry graph field vec pos := by
    change pairing (D field pos (projCL graph pos vec)) (projCL graph pos vec) = _
    rw [projCL_apply]; rfl
  have eqfun : divergence graph field = fun pos => (∑ index, entry graph field (frame graph point index) pos) +
      entry graph field (normal graph point) pos + entry graph field (radial point) pos := by
    funext pos
    simpa only [eval, divergence] using trace_split reg (form pos)
  have he (vec : Point size) := (entry_smooth reg hf vec).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun pos => ∑ index, entry graph field (frame graph point index) pos) point :=
    DifferentiableAt.fun_sum fun _ _ => he _
  have dz (vec : Point size) (hz : extend graph vec point = 0) : D (entry graph field vec) point dir = 0 := by
    rw [entry_deriv reg hf, hz]; simp [pairing]
  rw [eqfun, fderiv_fun_add (f := fun pos => (∑ index, entry graph field (frame graph point index) pos) +
      entry graph field (normal graph point) pos) (hs.add (he _)) (he _),
    fderiv_fun_add hs (he _), fderiv_fun_sum (fun _ _ => he _)]
  simp only [add_apply, ContinuousLinearMap.sum_apply, dz _ (extend_normal reg), dz _ (extend_radial reg), add_zero]

theorem derivative_projected_pair {projected field : Point size → Point size} {vec : Point size}
    (reg : Regular graph point) (hv : Tangent graph point vec) (hz : Tangent graph point (projected point))
    (hproj : DifferentiableAt ℝ projected point) (hf : DifferentiableAt ℝ field point)
    (matchOn : ∀ᶠ pos in 𝓝 point, pos ∈ graph.carrier →
      pairing (projected pos) (extend graph vec pos) = pairing (field pos) (extend graph vec pos)) :
    pairing (D projected point vec) vec = pairing (D field point vec) vec + pairing (field point) (bend graph point vec vec) := by
  have hx := (reg.extend_smooth vec).differentiableAt (by simp)
  have heq := hv.deriv_congr reg (Contact.pair_diff hproj hx) (Contact.pair_diff hf hx) matchOn
  rw [Contact.pair_deriv hproj hx, Contact.pair_deriv hf hx, hv.fixed, hv.extend_deriv reg,
    dot_comm (projected point) (bend _ _ _ _), hz.bend_orth, zero_add] at heq
  linarith

theorem shape_sum (reg : Regular graph point) (drift : ℝ → ℝ) :
    (∑ index, shape graph point (frame graph point index) (frame graph point index)) =
      -weightedMean drift graph.defining point - drift point.1 * (normal graph point).1 := by
  rw [weightedMean_trace]
  simp_rw [shape_eq_hessian reg (reg.extension _) (reg.extension _), ← Finset.mul_sum]
  change _ * tangentTrace point (normal graph point) (hessianForm graph.defining point) = _
  ring

theorem surface_entry {field : Point size → ℝ} (reg : Regular graph point) (hf : ContDiffAt ℝ ∞ field point)
    {vec : Point size} (hv : Tangent graph point vec) : pairing (D (graph.surfaceGrad field) point vec) vec =
      hessian field point vec vec - pairing (grad field point) (normal graph point) * shape graph point vec vec := by
  have he := derivative_projected_pair (projected := graph.surfaceGrad field) reg hv (reg.extension (grad field point)) (reg.surface_diff hf)
    ((gradSmoothAt hf).differentiableAt (by simp)) (by
      filter_upwards [reg.near] with pos near mem
      exact ((near mem).extension vec).pair_proj (grad field pos))
  rw [he, hessian, tangent_fixed hv.cyl]
  have hrad : pairing (grad field point) (radial point) = 0 :=
    (dot_comm _ _).trans ((dot_radial _ _).trans (grad_mem reg.mem.2.1 _))
  simp only [bend, dot_sub_right, dot_smul_right, hrad, mul_zero]; ring

theorem surface_trace {field : Point size → ℝ} (reg : Regular graph point) (hf : ContDiffAt ℝ ∞ field point)
    (drift : ℝ → ℝ) : graph.driftLaplacian drift field point =
      tangentTrace point (normal graph point) (hessianForm field point) + drift point.1 * (grad field point).1 +
      pairing (grad field point) (normal graph point) * weightedMean drift graph.defining point := by
  rw [drift_eq, divergence]
  change (∑ index, pairing (D (graph.surfaceGrad field) point (frame graph point index)) (frame graph point index)) + _ = _
  simp_rw [surface_entry reg hf (reg.extension _)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, shape_sum reg drift]
  have he := tangent_fixed (grad_mem reg.mem.2.1 field)
  change _ + drift point.1 * (tangent point (grad field point) - pairing (tangent point (grad field point)) (normal graph point) • normal graph point).1 = _
  rw [he]
  change tangentTrace point (normal graph point) (hessianForm field point) - _ +
    drift point.1 * ((grad field point).1 - pairing (grad field point) (normal graph point) * (normal graph point).1) = _
  ring

theorem distance_trace (reg : Regular graph point) (drift : ℝ → ℝ) (centerTrace quotient prescribed : Point size → ℝ)
    (par : parallelTrace drift graph.distance point = centerTrace point + graph.distance point * quotient point)
    (eqn : weightedMean drift graph.defining point = prescribed point) :
    graph.driftLaplacian drift graph.distance point = graph.traceRemainder centerTrace quotient prescribed point := by
  have pos : 0 < length (grad graph.distance point) := zero_lt_one.trans_le (angular_unit_length reg.mem)
  have htime : length (grad graph.distance point) * (unitNormal graph.distance point).1 = (grad graph.distance point).1 := by
    exact (congrArg Prod.fst (grad_eq_length_normal pos)).symm
  rw [parallelTrace, weightedMean_trace, mul_sub, mul_div_cancel₀ _ pos.ne'] at par
  rw [show length (grad graph.distance point) * (drift point.1 * (unitNormal graph.distance point).1) =
    drift point.1 * (grad graph.distance point).1 by rw [mul_left_comm, htime]] at par
  rw [tangentTrace_eq (normal_mem reg.mem.2.1 _) (normal_length_one pos)] at par
  rw [surface_trace reg reg.distance_smooth, tangentTrace_eq (normal_mem reg.mem.2.1 _) reg.normal_unit, eqn]
  unfold LevelGraph.traceRemainder
  change -(_ - hessian graph.distance point _ _) - _ = _ at par
  change (_ - hessian graph.distance point _ _) + _ + _ = _
  linarith only [par]

end Cartan.AngularCylinder.Bochner
