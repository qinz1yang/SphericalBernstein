import Cartan.Lib.PhysicalEulerChartSampling
import Cartan.Lib.HolderCompactSuperposition
import Cartan.Lib.PhysicalHolderLocalization
import Cartan.Lib.SchauderPatchRayCoordinates

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Cartan.PhysicalEulerHolderPatch

open Set Filter DivergenceJets PhysicalDistanceSchauder PhysicalHolderJetBounds PhysicalHolderAmbient
open PhysicalSchauderAtlas PhysicalEulerAtlas PhysicalEulerFiberFormula HolderFieldCalculus
open HolderCompactSuperposition SchauderChartRayImmersion
open scoped Topology NNReal ContDiff

private theorem arguments_germ {dim amb : ℕ} {x : Vec dim} {left right nleft nright : Vec dim → Vec amb}
    (chart : left =ᶠ[𝓝 x] right) (normals : nleft =ᶠ[𝓝 x] nright) (time : ℝ) (height : Vec amb → ℝ) :
    arguments left nleft time (height ∘ left) =ᶠ[𝓝 x] arguments right nright time (height ∘ right) := by
  have h : height ∘ left =ᶠ[𝓝 x] height ∘ right := chart.mono fun _ eq => congrArg height eq
  filter_upwards [chart,normals,chart.fderiv (𝕜 := ℝ),normals.fderiv (𝕜 := ℝ),h,h.gradient] with y hg hn hd hm hh hb
  simp only [arguments, geometry, hg, hn, hd, hm, hh, hb]

theorem patch_model {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (patch : Patch (dim+4) (dim+6) (centerSet dim center)) (base : ℝ × Ambient dim 2)
    (short : ∀ x ∈ centerSet dim center, |valueMap base.2 x| < 1/1024) :
    ∃ model : ℝ × Ambient dim 2 → Ambient dim 0, ContDiffAt ℝ 1 model base ∧
      ∀ᶠ p in 𝓝 base, ∀ x, model p x = patch.cutoff x *
        chartValue patch.chart normal p.1 (valueMap p.2 ∘ patch.chart) (patch.project (x - patch.origin)) := by
  let clip := clamp (dim+4)
  obtain ⟨clipSmooth, ⟨cap, clipLip⟩, bounded, identity⟩ := clamp_data (dim+4)
  have clipInside (y) : clip y ∈ ball (dim+4) 3 := Metric.closedBall_subset_ball (by norm_num : (2:ℝ) < 3) (bounded y)
  let chart := patch.chart ∘ clip
  let normals := normal ∘ chart
  have chartReg : ContDiff ℝ 3 chart := contDiff_iff_contDiffAt.mpr fun y =>
    ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (clipInside y))).of_le (by decide)).comp y (clipSmooth.of_le (by simp)).contDiffAt
  have normalsReg : ContDiff ℝ 3 normals := contDiff_iff_contDiffAt.mpr fun y =>
    ((patch_data_at tube patch (clipInside y)).1).comp (f := clip) y (clipSmooth.of_le (by simp)).contDiffAt
  let coord (x : Vec (dim+6)) := patch.project (x - patch.origin)
  let loc := clip ∘ coord
  have coordLip : LipschitzWith ‖patch.project‖₊ coord := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa [coord, dist_eq_norm, sub_sub_sub_cancel_right] using patch.project.lipschitz.dist_le_mul (x - patch.origin) (y - patch.origin)
  obtain ⟨data, regular, values⟩ := PhysicalEulerChartSampling.data_family chart normals chartReg normalsReg
    (loc := loc) (clipLip.comp coordLip) (isCompact_closedBall (0 : Vec (dim+4)) 2) (fun x => bounded (coord x))
  let actual (p : ℝ × Ambient dim 2) := arguments patch.chart (normal ∘ patch.chart) p.1 (valueMap p.2 ∘ patch.chart)
  have original (p : ℝ × Ambient dim 2) (x) (hx : x ∈ tsupport patch.cutoff) :
      data p x = (actual p (coord x), fderiv ℝ (actual p) (coord x)) := by
    have fixed := identity _ (patch.cutoffInside x hx)
    have same : chart =ᶠ[𝓝 (coord x)] patch.chart := fixed.mono fun _ h => congrArg patch.chart h
    have fieldSame : normals =ᶠ[𝓝 (coord x)] normal ∘ patch.chart := same.mono fun _ eq => congrArg normal eq
    have pairEq := arguments_germ same fieldSame p.1 (valueMap p.2)
    rw [values p x, show loc x = coord x from fixed.eq_of_nhds]
    exact Prod.ext pairEq.eq_of_nhds pairEq.fderiv_eq
  have big (x) (hx : x ∈ tsupport patch.cutoff) : coord x ∈ ball (dim+4) 3 :=
    Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 3) (patch.cutoffInside x hx)
  have safe (x) (hx : x ∈ tsupport patch.cutoff) : data base x ∈ region (dim+4) (dim+6) := by
    rw [original base x hx]
    have chartDiff := (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (big x hx))).differentiableAt (by decide)
    obtain ⟨ns,rank⟩ := patch_data_at tube patch (big x hx)
    have nd := ns.differentiableAt (by decide)
    exact ⟨positive_gram chartDiff nd _ _ (rank _ (short _ (SchauderPatchRayCoordinates.chart_mem patch (big x hx))).le),
      positive_gram chartDiff nd 0 0 (rank 0 (by norm_num))⟩
  obtain ⟨result, resultReg, agrees⟩ := local_superposition data (regular.of_le (by simp)).contDiffAt
    (tsupport patch.cutoff) patch.cutoffCompact region_open safe kernel_smooth
  have cutHolder := localHolder_of_succ (order := 0) (exponent := (1/8:ℝ)) isOpen_univ (by norm_num) (by norm_num)
    (patch.cutoffRegular.of_le (by decide)).contDiffOn
  obtain ⟨bound, cutBound⟩ := PhysicalHolderLocalization.compact_local_jetBound (dim := dim) cutHolder patch.cutoffCompact
  obtain ⟨cut, cutEq, _⟩ := ambient_of_jetBound cutBound
  let scaling : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  let multiplier : Ambient dim 0 →L[ℝ] Ambient dim 0 := applyOperator (HolderSuperpositionDifferentiability.compose scaling.lipschitz cut)
  refine ⟨multiplier ∘ result, multiplier.contDiff.contDiffAt.comp base resultReg, ?_⟩
  filter_upwards [agrees] with p hap x
  change cut x * result p x = _
  rw [show cut x = patch.cutoff x from congrFun cutEq x]
  by_cases hx : patch.cutoff x = 0
  · rw [hx, zero_mul, zero_mul]
  · have supp := subset_tsupport _ hx
    obtain ⟨member, eq⟩ := hap x supp
    rw [original p x supp] at member eq
    have site := Metric.isOpen_ball.mem_nhds (big x supp)
    have cs := (patch.regular.contDiffAt site).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
    have ns := (patch_data_at tube patch (big x supp)).1.of_le (by decide : (2 : ℕ∞ω) ≤ 3)
    have gs := (contDiffOn_univ.mp (jetBound_norm p.2).regular).contDiffAt.comp (coord x) cs
    exact congrArg (patch.cutoff x * ·) (eq.trans (chart_formula cs ns gs member).symm)

end Cartan.PhysicalEulerHolderPatch
