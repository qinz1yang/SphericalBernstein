import Cartan.Lib.SmoothIntegralWallDivision
import Cartan.Lib.FoldedBarrierFittedRegularity
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Cartan.FoldedParametricGapJets

open FoldedBarrierRawEuler (wall)

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem secant_chart {field : Base × ℝ → ℝ} {base : Base} {edge : ℝ}
    (regular : ContDiffAt ℝ 2 field (base,edge)) :
    ∃ quotient : Base × ℝ → ℝ, ContDiffAt ℝ 1 quotient (base,edge) ∧
      ∀ᶠ point in 𝓝 (base,edge), field point - field (point.1,edge) = (edge-point.2) * quotient point := by
  let path (point : Base × ℝ) (time : ℝ) : Base × ℝ := (point.1,edge + time * (point.2-edge))
  let integrand := fun arg : (Base × ℝ) × ℝ => fderiv ℝ field (path arg.1 arg.2) (0,1)
  obtain ⟨domain,ho,hm,hs⟩ := regular.contDiffOn' le_rfl (by decide)
  rw [insert_eq_of_mem (mem_univ _),univ_inter] at hs
  let region := (fun arg : (Base × ℝ) × ℝ => path arg.1 arg.2) ⁻¹' domain
  have pathSmooth : ContDiff ℝ 1 (fun arg : (Base × ℝ) × ℝ => path arg.1 arg.2) := by dsimp [path]; fun_prop
  have regionOpen : IsOpen region := ho.preimage pathSmooth.continuous
  have slice : {(base,edge)} ×ˢ Icc (0:ℝ) 1 ⊆ region := by
    rintro ⟨point,time⟩ ⟨rfl,ht⟩
    simpa [region,path] using hm
  obtain ⟨near,span,nearOpen,_,baseIn,spanIn,covered⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc regionOpen slice
  have tube : near ×ˢ Icc (0:ℝ) 1 ⊆ region := (prod_mono_right spanIn).trans covered
  have smooth : ContDiffOn ℝ 1 integrand region :=
    ((hs.fderiv_of_isOpen ho (by decide : (1:WithTop ℕ∞) + 1 ≤ 2)).comp
      pathSmooth.contDiffOn (fun _ mem => mem)).clm_apply contDiffOn_const
  let quotient := fun point : Base × ℝ => -(∫ time in Icc (0:ℝ) 1, integrand (point,time))
  have integralReg := Polar.contDiffOn_integral_of_isCompact (1 : ℕ∞) isCompact_Icc volume
    nearOpen regionOpen tube smooth
  have centerIn := singleton_subset_iff.mp baseIn
  refine ⟨quotient, (integralReg.contDiffAt (nearOpen.mem_nhds centerIn)).neg, ?_⟩
  filter_upwards [nearOpen.mem_nhds centerIn] with point inside
  have line (time : ℝ) : HasDerivAt (path point) (0,point.2-edge) time :=
    (hasDerivAt_const time point.1).prodMk (by simpa [path] using
      (((hasDerivAt_id time).mul_const (point.2-edge)).const_add edge))
  have tangent (time : ℝ) (ht : time ∈ Icc 0 1) : HasDerivAt (fun t => field (path point t))
      ((point.2-edge) * integrand (point,time)) time := by
    have member := tube (show (point,time) ∈ near ×ˢ Icc (0:ℝ) 1 from ⟨inside,ht⟩)
    have diff := (hs.contDiffAt (ho.mem_nhds member)).differentiableAt (by decide)
    have chain := diff.hasFDerivAt.comp_hasDerivAt time (line time)
    rwa [show (0,point.2-edge) = (point.2-edge) • ((0,1) : Base × ℝ) by simp, map_smul] at chain
  have integrable : IntervalIntegrable (fun time => (point.2-edge) * integrand (point,time)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply continuousOn_const.mul
    exact smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => tube ⟨inside,ht⟩)
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun time ht => tangent time (by simpa [uIcc_of_le zero_le_one] using ht)) integrable
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_const_mul] at identity
  simp only [path,one_mul,zero_mul,add_zero,add_sub_cancel,Prod.mk.eta] at identity
  dsimp only [quotient]
  linarith only [identity, show (edge-point.2) * -(∫ time in Icc (0:ℝ) 1, integrand (point,time)) =
    (point.2-edge) * (∫ time in Icc (0:ℝ) 1, integrand (point,time)) by ring]

theorem ratio_chart {top bottom : Base × ℝ → ℝ} {base : Base} {label reserve : ℝ} (index : Fin 3)
    (inside : label ∈ Icc (0:ℝ) wall) (positive : 0 < reserve)
    (topReg : ContDiffAt ℝ 2 top (base,label)) (bottomReg : ContDiffAt ℝ 2 bottom (base,label))
    (lower : ∀ᶠ z in 𝓝[Ioo 0 wall] label, reserve * FoldedSquareTube.sourceGap z index ≤ bottom (base,z))
    (atWall : index = 2 → label = wall → bottom (base,wall) = 0) :
    ∃ ratio : Base × ℝ → ℝ, ContDiffAt ℝ 1 ratio (base,label) ∧
      ∀ᶠ point in 𝓝 (base,label), point.2 ∈ Ioo 0 wall →
        (index = 2 → label = wall → top (point.1,wall) = 0 ∧ bottom (point.1,wall) = 0) →
        ratio point = top point / bottom point := by
  let _ := FoldedBarrierFittedRegularity.label_limit inside
  have line : ContinuousAt (fun z : ℝ => (base,z)) label := by fun_prop
  by_cases collapsed : index = 2 ∧ label = wall
  · obtain ⟨rfl,rfl⟩ := collapsed
    obtain ⟨num,ns,ne⟩ := secant_chart topReg
    obtain ⟨den,ds,de⟩ := secant_chart bottomReg
    have nz : reserve ≤ den (base,wall) := by
      apply ge_of_tendsto ((ds.continuousAt.comp (f := fun z : ℝ => (base,z)) line).continuousWithinAt (s := Ioo 0 wall))
      filter_upwards [lower, line.continuousWithinAt.tendsto de, self_mem_nhdsWithin] with z hz he iz
      have src := (FoldedOrbitGapForms.half_source_bounds iz).2.2
      have h := (mul_le_mul_of_nonneg_left src positive.le).trans hz
      change bottom (base,z) - bottom (base,wall) = (wall-z) * den (base,z) at he
      simp only [atWall rfl rfl,sub_zero] at he
      rw [he, mul_comm (wall-z)] at h
      exact le_of_mul_le_mul_right h (sub_pos.mpr iz.2)
    refine ⟨fun arg => num arg / den arg, ns.div ds (positive.trans_le nz).ne', ?_⟩
    filter_upwards [ne,de] with point hn hd member zero
    obtain ⟨zn,zd⟩ := zero rfl rfl
    rw [zn,sub_zero] at hn
    rw [zd,sub_zero] at hd
    rw [hn,hd,mul_div_mul_left _ _ (sub_ne_zero.mpr member.2.ne')]
  · have sourceContinuous := (FoldedOrbitGapForms.source_continuous index).continuousAt (x := label)
    have limit := le_of_tendsto_of_tendsto ((continuousAt_const.mul sourceContinuous).continuousWithinAt (s := Ioo 0 wall))
      ((bottomReg.continuousAt.comp (f := fun z : ℝ => (base,z)) line).continuousWithinAt (s := Ioo 0 wall)) lower
    have src : 0 < FoldedSquareTube.sourceGap label index := by
      by_cases last : index = 2
      · subst index
        rw [FoldedOrbitGapForms.source_two]
        have below := inside.2.lt_of_ne (fun eq => collapsed ⟨rfl,eq⟩)
        have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr below)
          (by change Real.pi / 6 - label < Real.pi; linarith [inside.1,Real.pi_pos])
        exact mul_pos (by norm_num) pos
      · have half : 1/2 ≤ FoldedSquareTube.sourceGap label index := by
          apply ge_of_tendsto (sourceContinuous.continuousWithinAt (s := Ioo 0 wall))
          filter_upwards [self_mem_nhdsWithin] with z hz
          obtain ⟨first,second,_⟩ := FoldedOrbitGapForms.half_source_bounds hz
          fin_cases index <;> first | exact first | exact second | contradiction
        linarith
    exact ⟨_,(topReg.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).div (bottomReg.of_le (by decide))
      ((mul_pos positive src).trans_le limit).ne', Eventually.of_forall fun _ _ _ => rfl⟩

end Cartan.FoldedParametricGapJets
