import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedCayleyRelativeGaps

open Folded FoldedCenterPreparation FoldedOrbitGapForms FoldedHessianPreparedCoefficients

def vertical (points : Field (Vec 3)) (time label angle : ℝ) :=
  (-Real.sin angle) • points time label + Real.cos angle • sliceNormal points time label

private theorem curvature_size {data : MovingData} {param time label : ℝ}
    (tube : BufferedTube data param) (inside : label ∈ Ioo 0 (Real.pi/6)) (index : Fin 3) :
    |sliceGap (sliceNormal (angularSlice data param) time label) index /
      sliceGap (angularSlice data param time label) index| ≤ 65536 := by
  let angle : ℝ := 1 / 2^15
  let ratio := sliceGap (sliceNormal (angularSlice data param) time label) index /
    sliceGap (angularSlice data param time label) index
  have plus := (tube.regular time label angle inside (by norm_num [angle])).1.2.2.2.2.2 index.succ
  have minus := (tube.regular time label (-angle) inside (by norm_num [angle])).1.2.2.2.2.2 index.succ
  change 0 < Real.cos angle - (-_ / _) * Real.sin angle at plus
  change 0 < Real.cos (-angle) - (-_ / _) * Real.sin (-angle) at minus
  rw [neg_div] at plus
  rw [Real.cos_neg,Real.sin_neg,neg_div] at minus
  change 0 < Real.cos angle - -ratio * Real.sin angle at plus
  change 0 < Real.cos angle - -ratio * -Real.sin angle at minus
  have slope : (1/2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have sine := Real.mul_le_sin (x := angle) (by norm_num [angle]) (by dsimp [angle]; linarith [Real.pi_gt_three])
  have low : (1/65536 : ℝ) ≤ Real.sin angle := by
    calc (1/65536 : ℝ) = 1/2 * angle := by norm_num [angle]
         _ ≤ _ := (mul_le_mul_of_nonneg_right slope (by norm_num [angle] : 0 ≤ angle)).trans sine
  change |ratio| ≤ 65536
  have scaled : 1 ≤ (65536 : ℝ) * Real.sin angle := (div_le_iff₀' (by norm_num : (0:ℝ) < 65536)).mp low
  have sinePos : 0 < Real.sin angle := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/65536) low
  have cosine := Real.cos_le_one angle
  generalize Real.sin angle = sn at plus minus sinePos scaled
  generalize Real.cos angle = cs at plus minus cosine
  apply abs_le.mpr
  constructor
  · by_contra! bad
    linarith only [plus,cosine,scaled,mul_lt_mul_of_pos_right bad sinePos]
  · by_contra! bad
    linarith only [minus,cosine,scaled,mul_lt_mul_of_pos_right bad sinePos]

private def radial (shift site : ℝ × ℝ) := Real.cos site.2 * (1 + shift.1) + Real.sin site.2 * (site.1 + shift.2)
private def transverse (shift site : ℝ × ℝ) := -Real.sin site.2 * (1 + shift.1) + Real.cos site.2 * (site.1 + shift.2)

private theorem gap_threshold {error : ℝ} (positive : 0 < error) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ shift site : ℝ × ℝ, ‖shift‖ ≤ eps → |site.1| ≤ 65536 → |site.2| ≤ 1/2^22 →
      |radial 0 site ^ 2 - radial shift site ^ 2| ≤ error * radial shift site ^ 2 ∧
      |radial 0 site * transverse 0 site - radial shift site * transverse shift site| ≤ error * radial shift site ^ 2 := by
  let box := Icc (-65536 : ℝ) 65536 ×ˢ Icc (-(1/2^22 : ℝ)) (1/2^22)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let holds := fun shift site => |radial 0 site ^ 2 - radial shift site ^ 2| < error * radial shift site ^ 2 ∧
      |radial 0 site * transverse 0 site - radial shift site * transverse shift site| < error * radial shift site ^ 2
  have joint : ∀ site ∈ box, ∀ᶠ arg : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0,site), holds arg.1 arg.2 := by
    intro site member
    have theta := abs_le.mpr member.2
    have ratio := abs_le.mpr member.1
    have rc : |Real.cos site.2 - 1| ≤ |site.2| := by simpa using Real.abs_cos_sub_cos_le site.2 0
    have prod := (abs_mul (Real.sin site.2) site.1).le.trans
      (mul_le_mul (Real.abs_sin_le_abs.trans theta) ratio (abs_nonneg _) (by norm_num))
    have pos : 0 < radial 0 site := by
      simp only [radial,Prod.fst_zero,Prod.snd_zero,add_zero,mul_one]
      linarith only [(abs_le.mp rc).1,(abs_le.mp prod).1,theta]
    have budget := mul_pos positive (sq_pos_of_pos pos)
    dsimp only [holds]
    apply Filter.Eventually.and
    all_goals
      apply ContinuousAt.eventually_lt (by dsimp only [radial,transverse]; fun_prop) (by unfold radial; fun_prop)
      simpa using budget
  obtain ⟨radius,hr,near⟩ := Metric.eventually_nhds_iff.mp (compact.eventually_forall_of_forall_eventually joint)
  refine ⟨radius/2, half_pos hr, fun shift site small ratio theta => ?_⟩
  have h := near (y := shift) (by simpa only [dist_zero_right] using small.trans_lt (half_lt_self hr)) site
    (show site ∈ box from ⟨abs_le.mp ratio,abs_le.mp theta⟩)
  exact ⟨h.1.le,h.2.le⟩

def OrbitErrors (ref actual : Field (Vec 3)) (error time label angle : ℝ) : Prop := ∀ index,
  let first := sliceGap (parallelSlice ref time label angle) index
  let second := sliceGap (parallelSlice actual time label angle) index
  |first^2 - second^2| ≤ error * second^2 ∧
    |first * sliceGap (vertical ref time label angle) index - second * sliceGap (vertical actual time label angle) index| ≤ error * second^2

theorem fine_orbit_errors {data : MovingData} {dim : ℕ} {error : ℝ} (positive : 0 < error)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) : SharpContinuation.FineCenters data dim (fun rows _ =>
      ∀ time label angle, label ∈ Ioo 0 (Real.pi/6) → |angle| ≤ 1/2^22 → OrbitErrors (angularSlice data (SharpContinuation.parameter dim))
        (sectionSlice (roundSection data rows)) error time label angle) := by
  let param := SharpContinuation.parameter dim
  obtain ⟨eps,he,threshold⟩ := gap_threshold positive
  obtain ⟨cut,hc,stable⟩ := rows_gaps tube he
  refine ⟨cut,hc,?_⟩
  intro rows force ready time label angle inside small index
  let ref := angularSlice data param
  let actual := sectionSlice (roundSection data rows)
  let base := sliceGap (ref time label) index
  have hb : 0 < base := (tube.regular time label 0 inside (by norm_num)).1.2.2.1 index
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows data param) rows cut := fun band => (ready.1 band).2.2
  obtain ⟨pointE,normalE⟩ := stable rows caps close time label (FoldedBarrierFittedRegularity.chamber_mem (Ioo_subset_Icc_self inside)) index
  let ratio := sliceGap (sliceNormal ref time label) index / base
  let site := (ratio,angle)
  let shift := ((sliceGap (actual time label) index - base) / base,
    (sliceGap (sliceNormal actual time label) index - sliceGap (sliceNormal ref time label) index) / base)
  have bound : ‖shift‖ ≤ eps := by
    rw [Prod.norm_def,max_le_iff]
    constructor <;> change |_ / base| ≤ eps <;> rw [abs_div,abs_of_pos hb,div_le_iff₀ hb] <;> assumption
  obtain ⟨rad,normal⟩ := threshold shift site bound (curvature_size tube inside index) small
  have fit : sliceGap (parallelSlice ref time label angle) index = radial 0 site * base := by
    simp only [parallelSlice,gap_add,gap_smul,radial,site,Prod.fst_zero,Prod.snd_zero,add_zero,mul_one,ratio]; field_simp [hb.ne'] <;> rfl
  have fitN : sliceGap (vertical ref time label angle) index = transverse 0 site * base := by
    simp only [vertical,gap_add,gap_smul,transverse,site,Prod.fst_zero,Prod.snd_zero,add_zero,mul_one,ratio]; field_simp [hb.ne'] <;> rfl
  have prep : sliceGap (parallelSlice actual time label angle) index = radial shift site * base := by
    simp only [parallelSlice,gap_add,gap_smul,radial,site,shift,ratio]; field_simp [hb.ne']; ring
  have prepN : sliceGap (vertical actual time label angle) index = transverse shift site * base := by
    simp only [vertical,gap_add,gap_smul,transverse,site,shift,ratio]; field_simp [hb.ne']; ring
  change |_ - _| ≤ _ ∧ |_ - _| ≤ _
  rw [fit,prep,fitN,prepN]
  constructor
  · convert mul_le_mul_of_nonneg_right rad (sq_nonneg base) using 1
    · rw [← abs_of_nonneg (sq_nonneg base),← abs_mul]; congr 1; ring
    · ring
  · convert mul_le_mul_of_nonneg_right normal (sq_nonneg base) using 1
    · rw [← abs_of_nonneg (sq_nonneg base),← abs_mul]; congr 1; ring
    · ring

end Cartan.FoldedCayleyRelativeGaps
