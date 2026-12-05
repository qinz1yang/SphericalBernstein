import Cartan.Spec.cartan_folded_binding_polar_meridian
import Cartan.Lib.FoldedBindingRadialChart
import Cartan.Lib.FoldedMeridianAngularNormal
import Cartan.Lib.FoldedMeridianWall

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedBindingCollar FoldedCenterPreparation FoldedBindingSignedSource
  FoldedMeridianSampling FoldedMeridianWall FoldedMeridianAngularNormal FoldedBindingRadialChart

set_option maxHeartbeats 4000000 in
theorem cartan_folded_binding_polar_meridian : Cartan.Spec.cartan_folded_binding_polar_meridian := by
  intro data param hp _ rows capRows
  let sectionMap := roundSection data rows
  change SectionBuffer sectionMap → Nonempty (PolarFrame param sectionMap)
  intro buffer
  obtain ⟨field, origin, sourceReg, factor⟩ := exists_signed_factor data rows (fun band => (capRows band).1)
  let chamber := Icc (0 : ℝ) wallAngle
  let extended := Icc (-1 : ℝ) (wallAngle+1)
  have interior {z : ℝ} (hz : z ∈ chamber) : z ∈ Ioo (-1 : ℝ) (wallAngle+1) :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨beta, inverse⟩ := radial_inverse hp origin (fun z => (sourceReg z).mono (fun _ h => h.1)) (-1) (wallAngle+1)
  let feet := fun p : ℝ × ℝ => (beta p,p.2)
  let point := fun p : ℝ × ℝ => direction (field (feet p))
  let normal := angularNormal point
  have baseFoot {z : ℝ} (hz : z ∈ extended) : feet (0,z) = (0,z) := Prod.ext (inverse z hz).1 rfl
  have basePoint {z : ℝ} (hz : z ∈ extended) : point (0,z) = equator z := by
    simp only [point,baseFoot hz,origin,direction,equator_norm,inv_one,one_smul]
  have footLim {z : ℝ} (hz : z ∈ extended) : Tendsto feet (𝓝 ((0 : ℝ),z)) (𝓝 ((0 : ℝ),z)) := by
    have smooth : ContDiffAt ℝ ∞ feet (0,z) := (inverse z hz).2.self_of_nhds.1.prodMk contDiffAt_snd
    simpa only [baseFoot hz] using smooth.continuousAt.tendsto
  have pointReg {z : ℝ} (hz : z ∈ extended) : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ point p := by
    have nz : field (0,z) ≠ 0 := by
      intro vanish
      have unit := equator_norm z
      rw [← origin,vanish,norm_zero] at unit; norm_num at unit
    filter_upwards [(inverse z hz).2, footLim hz (sourceReg z),
      footLim hz ((sourceReg z).self_of_nhds.1.continuousAt.eventually_ne nz)] with p hb hs hn
    exact CylinderOpenSliceJets.direction_regular (hs.1.comp p (hb.1.prodMk contDiffAt_snd)) hn
  have normalData {z : ℝ} (hz : z ∈ chamber) : normal (0,z) = !₂[0,0,1] ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ normal p := by
    apply normal_extension (pointReg (Ioo_subset_Icc_self (interior hz)))
    filter_upwards [isOpen_Ioo.mem_nhds (interior hz)] with label hlabel using basePoint (Ioo_subset_Icc_self hlabel)
  let good := fun p : ℝ × ℝ => ContDiffAt ℝ ∞ point p ∧ ContDiffAt ℝ ∞ normal p ∧
    ‖sectionMap (beta p) p.2‖ = 1 ∧ signedRadius param field (feet p) = p.1 ∧
    (0 < p.1 → 0 < beta p) ∧ beta p < Real.pi/2
  have nearGood (z : ℝ) (hz : z ∈ chamber) : ∀ᶠ p in 𝓝 ((0 : ℝ),z), good p := by
    have hl : z ∈ extended := Ioo_subset_Icc_self (interior hz)
    have small : beta (0,z) < Real.pi/2 := by rw [(inverse z hl).1]; positivity
    filter_upwards [pointReg hl,(normalData hz).2,footLim hl (sourceReg z),(inverse z hl).2,
      (inverse z hl).2.self_of_nhds.1.continuousAt.eventually_mem (Iio_mem_nhds small)] with p hP hN hU hI hB
    exact ⟨hP,hN,hU.2,hI.2.1,hI.2.2,hB⟩
  obtain ⟨outer, ho, strip⟩ := UniformMeridianInverse.compact_strip (region := chamber) isCompact_Icc nearGood
  let width := min (outer/2) (1/2)
  have positive : 0 < width := lt_min (by linarith) (by norm_num)
  have small : width < 1 := (min_le_right ..).trans_lt (by norm_num : (1 : ℝ)/2 < 1)
  have inStrip {r z : ℝ} (hr : r ∈ Icc 0 width) (hz : z ∈ chamber) : good (r,z) := by
    exact strip r (by rw [abs_of_nonneg hr.1]; linarith [hr.2, show width ≤ outer/2 from min_le_left ..]) z hz
  have sample (logq z : ℝ) (hz : z ∈ chamber) (test : radiusAt param logq ≤ width) :
      let r := radiusAt param logq
      sectionBeta sectionMap logq z = beta (r,z) ∧ sectionSlice sectionMap logq z = point (r,z) ∧
        dilatedSection param sectionMap (beta (r,z)) z =
          !₂[r * point (r,z) 0,r * point (r,z) 1,√(1-r^2),r * point (r,z) 2] := by
    let r := radiusAt param logq
    have hr : 0 < r := (radius_range hp logq).1
    have hg := inStrip ⟨hr.le,test⟩ hz
    have hb : beta (r,z) ∈ Ioo 0 (Real.pi/2) := ⟨hg.2.2.2.2.1 hr,hg.2.2.2.2.2⟩
    have hl : z ∈ Icc (-(Real.pi/6)) (Real.pi/6) := ⟨(neg_nonpos.mpr (by positivity)).trans hz.1,hz.2⟩
    exact at_sample hp hb hl buffer (factor _ _ (Real.sin_nonneg_of_nonneg_of_le_pi hb.1.le
      (by linarith [hb.2,Real.pi_pos]))) hg.2.2.1 hg.2.2.2.1
  have samplesAt (logq z : ℝ) (hz : z ∈ Ioo 0 wallAngle) (test : radiusAt param logq ≤ width) :
      sectionSlice sectionMap logq z = point (radiusAt param logq,z) ∧
        sliceNormal (sectionSlice sectionMap) logq z = normal (radiusAt param logq,z) := by
    refine ⟨(sample logq z (Ioo_subset_Icc_self hz) test).2.1,normal_sample ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hz] with label hl using (sample logq label (Ioo_subset_Icc_self hl) test).2.1
  refine ⟨⟨width,positive,small,point,normal,fun _ hr _ hz => (inStrip hr hz).1,
    fun _ hr _ hz => (inStrip hr hz).2.1, fun z hz => ⟨basePoint (Ioo_subset_Icc_self (interior hz)),(normalData hz).1⟩,
    ?_, ?_, ?_⟩⟩
  · intro r hr
    have wallMem : wallAngle ∈ chamber := ⟨by unfold wallAngle; positivity,le_rfl⟩
    rcases hr.1.eq_or_lt with eqn | pos
    · subst r
      rw [basePoint (Ioo_subset_Icc_self (interior wallMem)), (normalData wallMem).1]
      change Real.cos (Real.pi/6) - √3 * Real.sin (Real.pi/6) = 0 ∧ (0 : ℝ) - √3 * 0 = 0
      rw [Real.cos_pi_div_six,Real.sin_pi_div_six]; constructor <;> ring
    · obtain ⟨logq, radiusEq⟩ := exists_logq hp ⟨pos,hr.2.trans_lt small⟩
      have test := radiusEq.trans_le hr.2
      have pw : sliceGap (point (r,wallAngle)) 2 = 0 := by
        rw [← radiusEq, ← (sample logq wallAngle wallMem test).2.1]
        exact round_gap_wall data rows _
      refine ⟨pw, normal_gap_of_buffer buffer logq (point := fun z => point (r,z))
        (normal := fun z => normal (r,z)) ?_ ?_ pw ?_⟩
      · exact (inStrip hr wallMem).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      · exact (inStrip hr wallMem).2.1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      · intro z hz; simpa only [radiusEq] using samplesAt logq z hz test
  · intro logq z hz hr
    obtain ⟨selected,_,physical⟩ := sample logq z (Ioo_subset_Icc_self hz) hr.le
    exact ⟨(samplesAt logq z hz hr.le).1,(samplesAt logq z hz hr.le).2,selected ▸ physical⟩
  · intro cap hc
    have nearCap (z : ℝ) (hz : z ∈ chamber) : ∀ᶠ p in 𝓝 ((0 : ℝ),z), beta p < cap := by
      have hi := inverse z (Ioo_subset_Icc_self (interior hz))
      have atBase : beta (0,z) < cap := by rw [hi.1]; exact hc
      exact hi.2.self_of_nhds.1.continuousAt.eventually_mem (Iio_mem_nhds atBase)
    obtain ⟨collar,hcpos,bound⟩ := UniformMeridianInverse.compact_strip (region := chamber) isCompact_Icc nearCap
    refine ⟨min width collar,lt_min positive hcpos,?_⟩
    intro logq z hz test
    have hr := (radius_range hp logq).1
    have hwidth := (lt_min_iff.mp test).1.le
    have hlabel := Ioo_subset_Icc_self hz
    rw [(sample logq z hlabel hwidth).1]
    exact ⟨(inStrip ⟨hr.le,hwidth⟩ hlabel).2.2.2.2.1 hr,
      bound _ (by rw [abs_of_pos hr]; exact (lt_min_iff.mp test).2) z hlabel⟩

end Cartan.Proof
