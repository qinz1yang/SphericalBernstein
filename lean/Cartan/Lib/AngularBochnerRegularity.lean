import Cartan.Lib.AngularSlopeBochner
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.CylinderProjectedVectors

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

variable {size : ℕ} {point : Point size} {graph : LevelGraph size}

theorem smoothPair {order : ℕ∞ω} {left right : Point size → Point size}
    (hl : ContDiffAt ℝ order left point) (hr : ContDiffAt ℝ order right point) :
    ContDiffAt ℝ order (fun pos => pairing (left pos) (right pos)) point :=
  (hl.fst.mul hr.fst).add (hl.snd.inner ℝ hr.snd)

theorem smoothTangent {order : ℕ∞ω} {field : Point size → Point size}
    (hf : ContDiffAt ℝ order field point) :
    ContDiffAt ℝ order (fun pos => tangent pos (field pos)) point :=
  hf.fst.prodMk (hf.snd.sub ((contDiffAt_snd.inner ℝ hf.snd).smul contDiffAt_snd))

theorem smoothLength {order : ℕ∞ω} {field : Point size → Point size}
    (hf : ContDiffAt ℝ order field point) (hne : length (field point) ≠ 0) :
    ContDiffAt ℝ order (fun pos => length (field pos)) point :=
  (smoothPair hf hf).sqrt (by rw [← length_sq]; exact pow_ne_zero 2 hne)

theorem smoothNormal {level : Point size → ℝ} (hl : ContDiffAt ℝ ∞ level point)
    (reg : length (grad level point) ≠ 0) : ContDiffAt ℝ ∞ (unitNormal level) point :=
  ((smoothLength (gradSmoothAt hl) reg).inv reg).smul (gradSmoothAt hl)

theorem smoothProjection {level : Point size → ℝ} {field : Point size → Point size}
    (hl : ContDiffAt ℝ ∞ level point) (reg : length (grad level point) ≠ 0)
    (hf : ContDiffAt ℝ ∞ field point) :
    ContDiffAt ℝ ∞ (fun pos => levelProjection level pos (field pos)) point :=
  (smoothTangent hf).sub ((smoothPair (smoothTangent hf) (smoothNormal hl reg)).smul
    (smoothNormal hl reg))

theorem smoothSurfaceGrad {field : Point size → ℝ} (hp : point ∈ graph.carrier)
    (regular : graph.positivePairing point) (hf : ContDiffAt ℝ ∞ field point) :
    ContDiffAt ℝ ∞ (graph.surfaceGrad field) point :=
  smoothProjection (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds hp.1))
    (pairing_pos_regular regular).ne' (gradSmoothAt hf)

theorem smoothEnergy (hp : point ∈ graph.carrier) (regular : graph.positivePairing point)
    (scale : ℝ) : ContDiffAt ℝ ∞ (graph.slopeEnergy scale) point := by
  have hd := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hp.1)
  have hs := smoothSurfaceGrad hp regular hd
  change ContDiffAt ℝ ∞ (fun pos => (graph.slope pos ^ 2 + scale ^ 2 * graph.distance pos ^ 2) / 2) point
  simpa only [LevelGraph.slopeEnergy, LevelGraph.slope, length_sq, LevelGraph.surfaceGrad] using
    ((smoothPair hs hs).add (contDiffAt_const.mul (hd.pow 2)) |>.div_const 2 :
      ContDiffAt ℝ ∞ (fun pos => (pairing (graph.surfaceGrad graph.distance pos)
        (graph.surfaceGrad graph.distance pos) + scale ^ 2 * graph.distance pos ^ 2) / 2) point)

theorem smoothHessian {field : Point size → ℝ} {left right : Point size → Point size}
    (hf : ContDiffAt ℝ ∞ field point) (hl : ContDiffAt ℝ ∞ left point)
    (hr : ContDiffAt ℝ ∞ right point) :
    ContDiffAt ℝ ∞ (fun pos => hessian field pos (left pos) (right pos)) point :=
  smoothPair (((gradSmoothAt hf).fderiv_right (m := ∞) (by simp)).clm_apply (smoothTangent hl))
    (smoothTangent hr)

theorem diffTraceRemainder {centerTrace quotient prescribed : Point size → ℝ}
    (hc : ContDiffAt ℝ 1 centerTrace point) (hq : ContDiffAt ℝ 1 quotient point)
    (hf : ContDiffAt ℝ 1 prescribed point) (hp : point ∈ graph.carrier)
    (regular : graph.positivePairing point) :
    ContDiffAt ℝ 1 (graph.traceRemainder centerTrace quotient prescribed) point := by
  have ht := graph.tube_open.mem_nhds hp.1
  have hd := graph.smooth_distance.contDiffAt ht
  have hn := smoothNormal (graph.smooth_defining.contDiffAt ht) (pairing_pos_regular regular).ne'
  have hm := smoothNormal hd (lt_of_lt_of_le zero_lt_one (angular_unit_length hp)).ne'
  exact ((((contDiffAt_const.sub (hc.add ((hd.of_le (by simp)).mul hq))).add
    (((smoothPair (gradSmoothAt hd) hn).of_le (by simp)).mul hf)).add
    ((smoothHessian hd hm hm).of_le (by simp))).sub ((smoothHessian hd hn hn).of_le (by simp)))

theorem continuousLower {centerTrace quotient prescribed : Point size → ℝ}
    (hc : ContDiffAt ℝ 1 centerTrace point) (hq : ContDiffAt ℝ 1 quotient point)
    (hf : ContDiffAt ℝ 1 prescribed point) (hp : point ∈ graph.carrier)
    (regular : graph.positivePairing point) (scale : ℝ) :
    ContinuousAt (graph.slopeBochnerLower centerTrace quotient prescribed scale) point := by
  have ht := graph.tube_open.mem_nhds hp.1
  have hd := graph.smooth_distance.contDiffAt ht
  have hs := smoothSurfaceGrad hp regular hd
  have hn := smoothNormal (graph.smooth_defining.contDiffAt ht) (pairing_pos_regular regular).ne'
  have hv := smoothTangent ((hn.fderiv_right (m := ∞) (by simp)).clm_apply hs)
  have hlen := (smoothPair hv hv).continuousAt.sqrt
  have hslope := (smoothPair hs hs).continuousAt.sqrt
  have hr := diffTraceRemainder hc hq hf hp regular
  exact (((((hr.continuousAt_fderiv (by simp)).clm_apply hs.continuousAt).sub
    ((hf.continuousAt.abs.mul hlen).mul hslope)).sub (hlen.pow 2)).add
    (continuousAt_const.mul ((hd.continuousAt.mul hr.continuousAt).add (hslope.pow 2))))

end Cartan.AngularCylinder.Bochner
