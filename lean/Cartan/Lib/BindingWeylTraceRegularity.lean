import Cartan.Lib.BindingWeylSignedJets

noncomputable section

open Filter Metric
open scoped ContDiff Topology

namespace Cartan.BindingWeylTraceRegularity

open BindingWeylGenerators BindingWeylJetAlgebra BindingWeylSignedJets

def traceField (dim : ℕ) (axial : Scalar false) (height : Scalar true) (point : Disk) :=
  traceValue dim (radial point) (cubic point) (jet axial point) (jet height point)

attribute [local fun_prop] Scalar.smooth

theorem trace_smooth (dim : ℕ) (axial : Scalar false) (height : Scalar true)
    (hax : axial 0 = 1) (hheight : height 0 = 0) :
    ∃ width > (0 : ℝ), ContDiffOn ℝ ∞ (traceField dim axial height) (ball 0 width) := by
  let det := fun point => determinant (radial point) (cubic point) (jet axial point) (jet height point)
  let nrm := fun point => normalSq (radial point) (cubic point) (jet axial point) (jet height point)
  let lower := fun point => axialNormal (radial point) (cubic point) (jet height point)
  let upper := fun point => heightNormal (radial point) (cubic point) (jet axial point)
  let plane := fun point => (planeNormal (radial point) (cubic point) (jet axial point) (jet height point)).1
  let con {tag} (field : Scalar tag) := fun point => contract (radial point) (cubic point) (jet axial point) (jet height point) (jet field point)
  have hdet : ContDiff ℝ ∞ det := by
    dsimp [det, determinant, radial, cubic, pairing, jet]; fun_prop
  have hnrm : ContDiff ℝ ∞ nrm := by
    dsimp [nrm, normalSq, planeNormal, axialNormal, heightNormal, radial, cubic, pairing, jet]; fun_prop
  have hlower : ContDiff ℝ ∞ lower := by
    dsimp [lower, axialNormal, radial, cubic, pairing, jet]; fun_prop
  have hupper : ContDiff ℝ ∞ upper := by
    dsimp [upper, heightNormal, radial, cubic, pairing, jet]; fun_prop
  have hplane : ContDiff ℝ ∞ plane := by
    dsimp [plane, planeNormal, axialNormal, heightNormal, radial, cubic, pairing, jet]; fun_prop
  have hcon {tag} (field : Scalar tag) : ContDiff ℝ ∞ (con field) := by
    dsimp [con, contract, lap, hessOn, pairing, radial, cubic, jet]; fun_prop
  have det0 : det 0 = 1 := by simp [det, determinant, radial, cubic, pairing]
  have nrm0 : nrm 0 = 1 := by simp [nrm, normalSq, pairing, axialNormal, heightNormal, radial, cubic, jet, hax, hheight]
  have good : ∀ᶠ point in 𝓝 (0 : Disk), det point ≠ 0 ∧ 0 < nrm point ∧ axial point ≠ 0 := by
    filter_upwards [hdet.continuous.continuousAt.eventually_ne (by rw [det0]; norm_num : det 0 ≠ 0),
      hnrm.continuous.continuousAt.eventually (lt_mem_nhds (by rw [nrm0]; norm_num : 0 < nrm 0)),
      axial.smooth.continuous.continuousAt.eventually_ne (by rw [hax]; norm_num : axial 0 ≠ 0)]
      with point hd hn ha using ⟨hd, hn, ha⟩
  obtain ⟨width, pos, member⟩ := Metric.eventually_nhds_iff_ball.mp good
  refine ⟨width, pos, fun point small => ContDiffAt.contDiffWithinAt ?_⟩
  obtain ⟨hd, hn, ha⟩ := member point small
  change ContDiffAt ℝ ∞ (fun arg => (√(nrm arg))⁻¹ * ((det arg)⁻¹ *
    (lower arg * con axial arg + upper arg * con height arg) - 3 * plane arg -
      (dim - 1 : ℕ) * lower arg / axial arg)) point
  exact ((hnrm.contDiffAt.sqrt hn.ne').inv (Real.sqrt_pos_of_pos hn).ne').mul
    ((((hdet.contDiffAt.inv hd).mul ((hlower.contDiffAt.mul (hcon axial).contDiffAt).add
      (hupper.contDiffAt.mul (hcon height).contDiffAt))).sub (contDiffAt_const.mul hplane.contDiffAt)).sub
      ((contDiffAt_const.mul hlower.contDiffAt).div axial.smooth.contDiffAt ha))

end Cartan.BindingWeylTraceRegularity
