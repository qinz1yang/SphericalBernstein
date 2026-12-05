import Cartan.Lib.CylinderLiftTransport
import Cartan.Lib.RoundPatchCurveTrace

noncomputable section

open Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

variable {dim : ℕ}

theorem join_jet {front back : ℕ} {f : ℝ → Space front} {g : ℝ → Space back} {p v b : Space front} {q w c : Space back}
    (hf : CurveJet f p v b) (hg : CurveJet g q w c) :
    CurveJet (fun x => join (f x) (g x)) (join p q) (join v w) (join b c) := by
  simpa only [joinCLM_apply] using (hf.prod hg).map (joinCLM front back)

theorem smul_join {front back : ℕ} (scalar : ℝ) (left : Space front) (right : Space back) :
    scalar • join left right = join (scalar • left) (scalar • right) := by
  simpa only [← joinCLM_apply, Prod.smul_mk] using ((joinCLM front back).map_smul scalar (left, right)).symm

theorem fixedVectorJet {dim : ℕ} {path : ℝ → ℝ} {pos vel acc : ℝ} (h : CurveJet path pos vel acc) (vec : Space dim) :
    CurveJet (fun x => path x • vec) (pos • vec) (vel • vec) (acc • vec) :=
  h.map ((ContinuousLinearMap.id ℝ ℝ).smulRight vec)

theorem tanhJet {path : ℝ → ℝ} {pos vel acc : ℝ} (h : CurveJet path pos vel acc) :
    CurveJet (Real.tanh ∘ path) (Real.tanh pos) (warp pos ^ 2 * vel)
      ((-2 * warp pos ^ 2 * Real.tanh pos) * vel * vel + warp pos ^ 2 * acc) := by
  apply h.scalar_comp hasDerivAt_tanh_warp
  convert (hasDerivAt_warp pos).pow 2 using 1 <;> ring

theorem warpJet {path : ℝ → ℝ} {pos vel acc : ℝ} (h : CurveJet path pos vel acc) :
    CurveJet (warp ∘ path) (warp pos) (-(warp pos * Real.tanh pos) * vel)
      ((warp pos * (Real.tanh pos ^ 2 - warp pos ^ 2)) * vel * vel + -(warp pos * Real.tanh pos) * acc) := by
  apply h.scalar_comp hasDerivAt_warp
  convert ((hasDerivAt_warp pos).mul (hasDerivAt_tanh_warp pos)).neg using 1 <;> ring

def horizontalBend (point vel acc : Space 7) (direction : Space dim) : Space (dim + 6) :=
  let scale := warp (axial point)
  let height := Real.tanh (axial point)
  let rate := axial vel
  let slope := -(scale * height) * rate
  join (((-2 * scale ^ 2 * height) * rate * rate + scale ^ 2 * axial acc) • direction)
    ((scale • horizontal acc + slope • horizontal vel) + (slope • horizontal vel +
      ((scale * (height ^ 2 - scale ^ 2)) * rate * rate + -(scale * height) * axial acc) • horizontal point))

theorem horizontalLiftJet {path : ℝ → Space 7} {point vel acc : Space 7}
    (jet : CurveJet path point vel acc) (direction : Space dim) :
    CurveJet (fun step => liftAt (path step) direction) (liftAt point direction)
      (warp (axial point) • transport point direction vel) (horizontalBend point vel acc direction) := by
  have timeJet : CurveJet (fun step => axial (path step)) (axial point) (axial vel) (axial acc) := jet.map axialCLM
  have angleJet : CurveJet (fun step => horizontal (path step)) (horizontal point) (horizontal vel) (horizontal acc) := jet.map horizontalCLM
  have hj := join_jet (fixedVectorJet (tanhJet timeJet) direction) ((warpJet timeJet).smul angleJet)
  have he : warp (axial point) • transport point direction vel =
      join ((warp (axial point) ^ 2 * axial vel) • direction)
        (warp (axial point) • horizontal vel + (-(warp (axial point) * Real.tanh (axial point)) * axial vel) • horizontal point) := by
    rw [transport, smul_join, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2 <;> first | ring | (congr 1; ring)
  rw [he]
  simpa only [Function.comp_def, Pi.smul_def', liftAt, location, horizontalBend] using hj

theorem horizontalBend_pair {point vel acc normal : Space 7} {direction : Space dim}
    (hp : ‖horizontal point‖ = 1) (hd : ‖direction‖ = 1)
    (hn : ⟪horizontal normal, horizontal point⟫_ℝ = 0)
    (hv : ⟪horizontal vel, horizontal point⟫_ℝ = 0)
    (ha : ⟪horizontal acc, horizontal point⟫_ℝ = -⟪horizontal vel, horizontal vel⟫_ℝ)
    (hvn : ⟪vel, normal⟫_ℝ = 0) :
    ⟪horizontalBend point vel acc direction, transport point direction normal⟫_ℝ =
      warp (axial point) * (⟪acc, normal⟫_ℝ + Real.tanh (axial point) * axial normal * ⟪vel, vel⟫_ℝ) := by
  rw [inner_horizontal_axial] at hvn
  have hvn' : ⟪horizontal vel, horizontal normal⟫_ℝ = -(axial vel * axial normal) := by linarith
  rw [horizontalBend, transport, join_inner, inner_horizontal_axial acc normal, inner_horizontal_axial vel vel]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (horizontal normal) (horizontal point), hn, hv, ha, hvn']
  rw [real_inner_self_eq_norm_sq direction, real_inner_self_eq_norm_sq (horizontal point), hp, hd]
  linear_combination warp (axial point) * axial normal * (axial acc - Real.tanh (axial point) * axial vel ^ 2) * warp_sq_add_tanh_sq (axial point)

end Cartan.Cylinder
