import Cartan.Lib.FoldedSliceFieldRegularity
import Cartan.Lib.FoldedSliceRadial

noncomputable section

open Set

namespace Cartan.FoldedRawRaySpatialRegularity

open FoldedSlice

private theorem rotate_direction {angle : ℝ × ℝ → ℝ} {vec : ℝ × ℝ → Vec 4} {site : ℝ × ℝ}
    (ha : ContDiffAt ℝ 2 angle site) (hv : ContDiffAt ℝ 2 vec site) (hn : vec site ≠ 0) :
    ContDiffAt ℝ 2 (fun arg => rotateSection (angle arg) (direction (vec arg))) site := by
  have hd : ContDiffAt ℝ 2 (fun arg => direction (vec arg)) site :=
    ((hv.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hv
  have coords := (contDiffAt_piLp 2).mp hd
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact (ha.cos.mul (coords 0)).sub (ha.sin.mul (coords 1))
  · exact (ha.sin.mul (coords 0)).add (ha.cos.mul (coords 1))
  · exact coords 2
  · exact coords 3

theorem rawRay_contDiffAt (data : MovingData) (chart : closedChart data) (param : ℂ)
    (site : ℝ × ℝ) (hr : Real.sin site.1 ^ 2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => rawRay data.base data.seed data.profile param arg.1 arg.2) site := by
  let base := data.base
  let rad := fun arg : ℝ × ℝ => Real.sin arg.1 ^ 2
  let sine := fun arg : ℝ × ℝ => Real.sin (3 * arg.2)
  let square := fun arg => sine arg ^ 2
  have hrad : ContDiffAt ℝ 2 rad site := by dsimp [rad]; fun_prop
  have hsine : ContDiffAt ℝ 2 sine site := by dsimp [sine]; fun_prop
  have hs : ContDiffAt ℝ 2 square site := hsine.pow 2
  have hm : rad site ∈ Ioo (0 : ℝ) 1 := hr
  have hsm : square site ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hheight := height_regular base hrad hm
  have htan := tangent_regular base hrad hs hm hsm
  have hsl := slope_regular base hrad hs hm hsm
  have rot : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => rotAngle base arg.1 arg.2) site := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => arg.2 + Real.arctan
      (sine arg * Real.cos (3 * arg.2) * turning base (rad arg) (square arg))) site
    apply contDiffAt_snd.add (Real.contDiff_arctan.contDiffAt.comp site _)
    fun_prop (disch := assumption)
  have ray : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => baseRay base arg.1 arg.2) site := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => rayVec (Real.sin arg.1) (Real.cos arg.1)
      (sine arg) (heightAt base (rad arg))) site
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [rayVec] <;> fun_prop (disch := assumption)
  have normal : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => baseNormal base arg.1 arg.2) site := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => normalVec (Real.sin arg.1) (Real.cos arg.1)
      (sine arg) (Real.cos (3 * arg.2)) (heightAt base (rad arg))
      (tangentAt base (rad arg) (square arg)) (slopeAt base (rad arg) (square arg))) site
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [normalVec] <;> fun_prop (disch := assumption)
  have hn : baseNormal base site.1 site.2 ≠ 0 := by
    have hp : geoParams 0 := Or.inl ⟨le_rfl, by norm_num⟩
    have pos := (chart_all_labels data chart hp site.2 ⟨hr.1.le, hr.2.le⟩).1
    rw [← baseNormal_norm_sq] at pos
    intro hzero
    change baseNormal data.base site.1 site.2 = 0 at hzero
    simp [hzero] at pos
  have left := (contDiffAt_piLp 2).mp (rotate_direction rot ray (baseRay_ne_zero base site.1 site.2))
  have right := (contDiffAt_piLp 2).mp (rotate_direction rot normal hn)
  have angle := angle_regular data.seed data.profile param hrad hsine hm
  have cosine := (Complex.contDiff_cos.restrict_scalars ℝ).contDiffAt.comp site angle
  have sinus := (Complex.contDiff_sin.restrict_scalars ℝ).contDiffAt.comp site angle
  apply contDiffAt_pi.mpr
  intro slot
  simp only [rawRay, frame_eq]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp site (left slot)).mul cosine).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp site (right slot)).mul sinus)

end Cartan.FoldedRawRaySpatialRegularity
