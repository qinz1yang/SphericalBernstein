import Cartan.Lib.FoldedSliceFieldRegularity
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

open Set

namespace Cartan.FoldedSlice

private theorem direction_regular {dim : ℕ} {vec : ℝ → Vec dim} {site : ℝ}
    (hv : ContDiffAt ℝ 2 vec site) (hn : vec site ≠ 0) :
    ContDiffAt ℝ 2 (fun arg => direction (vec arg)) site :=
  ((hv.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hv

private theorem rotate_regular {alpha : ℝ → ℝ} {vec : ℝ → Vec 4} {site : ℝ}
    (ha : ContDiffAt ℝ 2 alpha site) (hv : ContDiffAt ℝ 2 vec site) :
    ContDiffAt ℝ 2 (fun arg => rotateSection (alpha arg) (vec arg)) site := by
  have coords := (contDiffAt_piLp 2).mp hv
  apply (contDiffAt_piLp 2).mpr
  intro index; fin_cases index <;> simp [rotateSection] <;> fun_prop (disch := assumption)

theorem angularSlice_contDiffAt_of_source (data : MovingData) {param : ℝ} (chart : closedChart data)
    (hp : geoParams param) (logq site : ℝ) (hb : ContDiffAt ℝ 2 (sourceBeta data param logq) site) :
    ContDiffAt ℝ 2 (angularSlice data param logq) site := by
  let beta := sourceBeta data param logq
  let rad := fun arg => Real.sin (beta arg) ^ 2
  let sine := fun arg : ℝ => Real.sin (3 * arg)
  let square := fun arg => sine arg ^ 2
  let base := data.base
  change ContDiffAt ℝ 2 beta site at hb
  have hrad : ContDiffAt ℝ 2 rad site := hb.sin.pow 2
  have hsine : ContDiffAt ℝ 2 sine site := by dsimp [sine]; fun_prop
  have hs : ContDiffAt ℝ 2 square site := hsine.pow 2
  have hm : rad site ∈ Ioo (0 : ℝ) 1 := by
    dsimp [rad, beta]; rw [source_sin_sq data chart hp]; exact (root_spec data chart hp logq site).1
  have hsm : square site ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hheight := height_regular base hrad hm
  have htan := tangent_regular base hrad hs hm hsm
  have hsl := slope_regular base hrad hs hm hsm
  have rot : ContDiffAt ℝ 2 (fun arg => rotAngle base (beta arg) arg) site := by
    change ContDiffAt ℝ 2 (fun arg => arg + Real.arctan (sine arg * Real.cos (3*arg) * turning base (rad arg) (square arg))) site
    apply contDiffAt_id.add (Real.contDiff_arctan.contDiffAt.comp site _)
    fun_prop (disch := assumption)
  have ray : ContDiffAt ℝ 2 (fun arg => baseRay base (beta arg) arg) site := by
    change ContDiffAt ℝ 2 (fun arg => rayVec (Real.sin (beta arg)) (Real.cos (beta arg)) (sine arg) (heightAt base (rad arg))) site
    apply (contDiffAt_piLp 2).mpr
    intro index; fin_cases index <;> simp [rayVec] <;> fun_prop (disch := assumption)
  have normal : ContDiffAt ℝ 2 (fun arg => baseNormal base (beta arg) arg) site := by
    change ContDiffAt ℝ 2 (fun arg => normalVec (Real.sin (beta arg)) (Real.cos (beta arg)) (sine arg)
      (Real.cos (3*arg)) (heightAt base (rad arg)) (tangentAt base (rad arg) (square arg))
      (slopeAt base (rad arg) (square arg))) site
    apply (contDiffAt_piLp 2).mpr
    intro index; fin_cases index <;> simp [normalVec] <;> fun_prop (disch := assumption)
  have left := rotate_regular rot (direction_regular ray (baseRay_ne_zero base (beta site) site))
  have right := rotate_regular rot (direction_regular normal (sourceNormal_ne_zero data chart hp logq site))
  have hangle := angle_regular data.seed data.profile (param : ℂ) hrad hsine hm
  have hre : ContDiffAt ℝ 2 (fun arg => (normalAngle data.seed data.profile (param : ℂ) (rad arg) (sine arg)).re) site :=
    Complex.reCLM.contDiff.contDiffAt.comp site hangle
  have comp : ContDiffAt ℝ 2 (fun arg => compactPoint data param (beta arg) arg) site := by
    simp only [compactPoint_eq, frame_eq]
    exact (hre.cos.smul left).add (hre.sin.smul right)
  have coords := (contDiffAt_piLp 2).mp comp
  apply direction_regular (vec := fun arg => nonaxial (compactPoint data param (beta arg) arg)) _
    (nonaxial_source_ne_zero data chart hp logq site)
  apply (contDiffAt_piLp 2).mpr
  intro index; fin_cases index <;> exact coords _

end Cartan.FoldedSlice
