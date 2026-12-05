import Cartan.Spec.angular_slope_punctured_bochner_inequality
import Cartan.Lib.AngularBochnerGauss

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open AngularCylinder AngularCylinder.Bochner
local notation "D" => fderiv ℝ
local notation "direction" => AngularCylinder.Bochner.direction

private theorem trace_derivative {size : ℕ} {graph : LevelGraph size} {point : Point size} {drift : ℝ → ℝ}
    {trace : Point size → ℝ} (reg : Regular graph point) (hb : DifferentiableAt ℝ drift point.1)
    (hr : DifferentiableAt ℝ trace point) (identity : ∀ᶠ pos in 𝓝 point, pos ∈ graph.carrier →
      graph.driftLaplacian drift graph.distance pos = trace pos) :
    D trace point (direction graph point) = D (divergence graph (direction graph)) point (direction graph point) +
      drift point.1 * (D (direction graph) point (direction graph point)).1 + deriv drift point.1 * (direction graph point).1 ^ 2 := by
  have hp := reg.direction_smooth.differentiableAt (by simp)
  have hd := (divergence_smooth reg reg.direction_smooth).differentiableAt (by simp)
  let weight := fun pos : Point size => drift pos.1
  have hw : DifferentiableAt ℝ weight point := hb.comp point differentiableAt_fst
  have dw (vec : Point size) : D weight point vec = deriv drift point.1 * vec.1 := by
    change D (drift ∘ Prod.fst) point vec = _
    rw [fderiv_comp point hb differentiableAt_fst, fderiv_fst]
    exact fderiv_eq_deriv_mul
  have he := reg.direction_tangent.deriv_congr (left := fun pos => divergence graph (direction graph) pos +
    weight pos * (direction graph pos).1) reg (hd.add (hw.mul hp.fst)) hr (by
      filter_upwards [identity] with pos heq mem using (drift_eq graph drift graph.distance pos).symm.trans (heq mem))
  rw [fderiv_fun_add (g := fun pos => weight pos * (direction graph pos).1) hd (hw.mul hp.fst),
    fderiv_fun_mul hw hp.fst] at he
  simp only [add_apply, smul_apply, smul_eq_mul, dw, fderiv.fst hp, ContinuousLinearMap.comp_apply, weight] at he
  change _ + (drift point.1 * (D (direction graph) point (direction graph point)).1 + _) = _ at he
  linarith only [he]

theorem angular_slope_punctured_bochner_inequality : Cartan.Spec.angular_slope_punctured_bochner_inequality := by
  intro size _ graph drift centerTrace quotient prescribed scale driftHyp dataHyp parallel equation point member positive
  have reg : Regular graph point := ⟨member, positive⟩
  have ht := graph.tube_open.mem_nhds member.1
  have hc := dataHyp.1.contDiffAt ht
  have hq := dataHyp.2.1.contDiffAt ht
  have hf := dataHyp.2.2.contDiffAt ht
  refine ⟨(smoothEnergy member positive scale).of_le (by simp), continuousLower hc hq hf member positive scale, ?_⟩
  intro punctured
  let trace := graph.traceRemainder centerTrace quotient prescribed
  have htrace {pos : Point size} (rpos : Regular graph pos) (off : pos.1 ≠ 0) :
      graph.driftLaplacian drift graph.distance pos = trace pos :=
    distance_trace rpos drift centerTrace quotient prescribed (parallel pos rpos.mem.1 rpos.mem.2.1 off) (equation pos rpos.mem off)
  have hd := trace_derivative (trace := trace) reg ((driftHyp point.1 punctured).1.differentiableAt (by simp))
    ((diffTraceRemainder hc hq hf member positive).differentiableAt (by simp)) (by
      filter_upwards [reg.near, continuous_fst.continuousAt.eventually_ne punctured] with pos near off mem using htrace (near mem) off)
  have eq := htrace reg punctured
  rw [drift_eq] at eq
  let velocity := direction graph point
  let variation := normalVariation graph.defining point velocity
  have normSq : graph.slope point = length velocity := rfl
  have shapeBound : |shape graph point velocity velocity| ≤ length variation * length velocity := by
    have htang : IsCylTangent point velocity := reg.direction_tangent.cyl
    have he : pairing variation velocity = shape graph point velocity velocity := pairing_tangent htang
    rw [← he]; exact Contact.pair_abs_le _ _
  have cost : prescribed point * shape graph point velocity velocity ≤
      |prescribed point| * length variation * length velocity := by
    calc _ ≤ |prescribed point * shape graph point velocity velocity| := le_abs_self _
         _ = |prescribed point| * |shape graph point velocity velocity| := abs_mul _ _
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left shapeBound (abs_nonneg _)
  have dg := divergence_lower reg scale
  rw [shape_sum reg drift, equation point member punctured] at dg
  rw [drift_eq, energy_time reg]
  change D trace point velocity - |prescribed point| * length variation * graph.slope point - length variation ^ 2 +
    scale ^ 2 * (graph.distance point * trace point + graph.slope point ^ 2) ≤ _
  rw [normSq, hd, ← eq]
  have driftSign := mul_nonpos_of_nonpos_of_nonneg (driftHyp point.1 punctured).2 (sq_nonneg velocity.1)
  change _ + shape graph point velocity velocity * _ - length variation ^ 2 + _ + scale ^ 2 * length velocity ^ 2 ≤ _ at dg
  change divergence graph (direction graph) point + drift point.1 * velocity.1 = trace point at eq
  change _ ≤ divergence graph (graph.surfaceGrad (graph.slopeEnergy scale)) point +
    drift point.1 * ((D (direction graph) point velocity).1 + shape graph point velocity velocity * (normal graph point).1 +
    (scale ^ 2 * graph.distance point) * velocity.1)
  dsimp only [velocity, variation, AngularCylinder.Bochner.direction] at *
  linarith only [dg, cost, driftSign]

end Cartan.Proof
