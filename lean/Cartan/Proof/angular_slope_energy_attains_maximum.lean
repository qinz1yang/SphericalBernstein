import Cartan.Spec.angular_slope_energy_attains_maximum

open scoped ContDiff Topology

namespace Cartan.Proof

open AngularCylinder

private theorem tangent_continuousAt {size : ℕ} {point : Point size}
    {field : Point size → Point size} (hf : ContinuousAt field point) :
    ContinuousAt (fun pos => tangent pos (field pos)) point :=
  hf.fst.prodMk (hf.snd.sub ((continuous_snd.continuousAt.inner (𝕜 := ℝ) hf.snd).smul
    continuous_snd.continuousAt))

private theorem pairing_continuousAt {size : ℕ} {point : Point size}
    {left right : Point size → Point size} (hl : ContinuousAt left point)
    (hr : ContinuousAt right point) : ContinuousAt (fun pos => pairing (left pos) (right pos)) point :=
  (hl.fst.mul hr.fst).add (hl.snd.inner hr.snd)

private theorem grad_continuousAt {size : ℕ} {point : Point size} {field : Point size → ℝ}
    (hs : ContDiffAt ℝ ∞ field point) : ContinuousAt (grad field) point := by
  have htime : ContinuousAt (fun pos : Point size => fderiv ℝ field pos (1, 0)) point :=
    (hs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hunc : ContDiffAt ℝ ∞
      (Function.uncurry (fun (pos : Point size) (vec : AngularCylinder.Vector size) =>
        field (pos.1, vec))) (point, point.2) :=
    hs.comp (point, point.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hpartial : ContDiffAt ℝ 0 (fun pos : Point size =>
      fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point :=
    hunc.fderiv contDiffAt_snd (by simp)
  have hang : ContinuousAt (fun pos : Point size =>
      gradient (fun vec => field (pos.1, vec)) pos.2) point :=
    (InnerProductSpace.toDual ℝ (AngularCylinder.Vector size)).symm.continuous.continuousAt.comp
      hpartial.continuousAt
  exact tangent_continuousAt (htime.prodMk hang)

private theorem energy_continuousOn {size : ℕ} (graph : LevelGraph size) (scale : ℝ)
    (regular : ∀ point ∈ graph.carrier, graph.positivePairing point) :
    ContinuousOn (graph.slopeEnergy scale) graph.carrier := by
  intro point hp
  have htube := graph.tube_open.mem_nhds hp.1
  have hd := graph.smooth_distance.contDiffAt htube
  have hgrad := grad_continuousAt (graph.smooth_defining.contDiffAt htube)
  have hlen : length (grad graph.defining point) ≠ 0 := by
    intro hz
    simpa [LevelGraph.positivePairing, unitNormal, hz, pairing] using regular point hp
  have hn : ContinuousAt (unitNormal graph.defining) point :=
    (((pairing_continuousAt hgrad hgrad).sqrt).inv₀ hlen).smul hgrad
  have ht := tangent_continuousAt (grad_continuousAt hd)
  have hproj := ht.sub ((pairing_continuousAt ht hn).smul hn)
  have hslope : ContinuousAt graph.slope point := (pairing_continuousAt hproj hproj).sqrt
  exact (((hslope.pow 2).add (continuousAt_const.mul (hd.continuousAt.pow 2))).div_const 2).continuousWithinAt

theorem angular_slope_energy_attains_maximum : Cartan.Spec.angular_slope_energy_attains_maximum := by
  intro size graph scale nonempty closed regular decay
  by_cases positive : ∃ point ∈ graph.carrier, 0 < graph.slopeEnergy scale point
  · obtain ⟨base, hbase, henergy⟩ := positive
    have hden : 0 < 1 + scale ^ 2 := by positivity
    let error := Real.sqrt (graph.slopeEnergy scale base / (1 + scale ^ 2))
    have herr : 0 < error := Real.sqrt_pos.2 (div_pos henergy hden)
    have hbalance : error ^ 2 * (1 + scale ^ 2) = graph.slopeEnergy scale base :=
      (eq_div_iff hden.ne').mp (Real.sq_sqrt (div_nonneg henergy.le hden.le))
    obtain ⟨cutoff, hcut⟩ := decay error herr
    apply (energy_continuousOn graph scale regular).exists_isMaxOn' closed hbase
    apply (Filter.hasBasis_cocompact.inf_principal _).eventually_iff.mpr
    refine ⟨Set.Icc (-cutoff) cutoff ×ˢ Metric.sphere (0 : AngularCylinder.Vector size) 1,
      isCompact_Icc.prod (isCompact_sphere _ _), ?_⟩
    rintro point ⟨hout, hp⟩
    have hfar : cutoff ≤ |point.1| := by
      by_contra! hnear
      apply hout
      refine ⟨abs_le.mp hnear.le, ?_⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hp.2.1
    have hsmall := hcut point hp hfar
    have hslope : 0 ≤ graph.slope point := Real.sqrt_nonneg _
    have hs : graph.slope point ≤ error := by linarith [abs_nonneg (graph.distance point)]
    have hd : |graph.distance point| ≤ error := by linarith
    have hs2 := pow_le_pow_left₀ hslope hs 2
    have hd2 : graph.distance point ^ 2 ≤ error ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
    change (graph.slope point ^ 2 + scale ^ 2 * graph.distance point ^ 2) / 2 ≤ _
    nlinarith only [hs2, mul_le_mul_of_nonneg_left hd2 (sq_nonneg scale), hbalance, henergy]
  · obtain ⟨point, hp⟩ := nonempty
    refine ⟨point, hp, isMaxOn_iff.mpr fun pos hpos => ?_⟩
    have hzero : graph.slopeEnergy scale pos ≤ 0 := le_of_not_gt fun h => positive ⟨pos, hpos, h⟩
    exact hzero.trans (by unfold LevelGraph.slopeEnergy; positivity)

end Cartan.Proof
