import Cartan.Lib.FoldedRowBanachParameter
import Cartan.Lib.SquareRadialSelector
import Cartan.Lib.FoldedSliceFieldRegularity

noncomputable section

set_option maxRecDepth 4096

namespace Cartan.SquareRoundSpatialModel

open Set Filter Folded FoldedSquareTube FoldedSlice FoldedRowBanachParameter
open SquareRadialSelector (beta sin_beta_sq)

variable {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space] {site : space}

theorem factor_pos {data : MovingData} {param : ℝ} (buffer : BufferedTube data param)
    {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label) ^ 2)).2.1 := by
  let other := Real.arcsin |Real.sin (3*label)| / 3
  have hm : other ∈ Icc (0 : ℝ) (Real.pi/6) :=
    ⟨div_nonneg (Real.arcsin_nonneg.mpr (abs_nonneg _)) (by norm_num),
      by dsimp [other]; linarith [Real.arcsin_le_pi_div_two |Real.sin (3*label)|]⟩
  have eq : 3 * other = Real.arcsin |Real.sin (3*label)| := by dsimp [other]; ring
  simpa only [eq, Real.sin_arcsin (by linarith [abs_nonneg (Real.sin (3*label))])
    (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩), sq_abs] using (buffer.radial other hm radial hr).1

theorem beta_regular {rad : space → ℝ} (hs : ContDiffAt ℝ 2 rad site) (hr : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => beta (rad arg)) site := by
  have lo := Real.sqrt_nonneg (rad site)
  have hi : √(rad site) < 1 := by nlinarith [Real.sq_sqrt hr.1.le, hr.2]
  exact (Real.contDiffAt_arcsin (by linarith : √(rad site) ≠ -1) hi.ne).comp site (hs.sqrt hr.1.ne')

theorem direction_regular {size : ℕ} {vec : space → Vec size} {order : WithTop ℕ∞}
    (smooth : ContDiffAt ℝ order vec site) (hn : vec site ≠ 0) : ContDiffAt ℝ order (fun arg => direction (vec arg)) site :=
  ((smooth.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul smooth

private theorem rotate_regular {angle : space → ℝ} {vec : space → Vec 4} (hs : ContDiffAt ℝ 2 angle site)
    (hv : ContDiffAt ℝ 2 vec site) : ContDiffAt ℝ 2 (fun arg => rotateSection (angle arg) (vec arg)) site := by
  have coords := (contDiffAt_piLp 2).1 hv
  apply (contDiffAt_piLp 2).2
  intro slot; fin_cases slot <;> simp [rotateSection] <;> fun_prop

theorem section_regular {data : MovingData} {param : ℝ} (buffer : BufferedTube data param)
    {rad label : space → ℝ} {change : space → Parameter} (hs : ContDiffAt ℝ 2 rad site)
    (hl : ContDiffAt ℝ 2 label site) (hc : ContDiffAt ℝ 2 change site) (hr : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => roundSection data (model (fittedRows data param) (change arg)) (beta (rad arg)) (label arg)) site := by
  let angle := fun arg => beta (rad arg)
  let radial := fun arg => Real.sin (angle arg) ^ 2
  let sine := fun arg => Real.sin (3 * label arg)
  let square := fun arg => sine arg ^ 2
  have ha := beta_regular hs hr
  change ContDiffAt ℝ 2 angle site at ha
  have hrad : ContDiffAt ℝ 2 radial site := ha.sin.pow 2
  have hsin : ContDiffAt ℝ 2 sine site := by dsimp [sine]; fun_prop
  have hang : ContDiffAt ℝ 2 square site := hsin.pow 2
  have hm : radial site ∈ Ioo (0 : ℝ) 1 := by simpa only [radial, angle, sin_beta_sq (Ioo_subset_Icc_self hr)] using hr
  have hm' : square site ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  let base := data.base
  have hh := height_regular base hrad hm
  have ht := tangent_regular base hrad hang hm hm'
  have hsl := slope_regular base hrad hang hm hm'
  have cosine : ContDiffAt ℝ 2 (fun arg => Real.cos (3*label arg)) site := by fun_prop
  have rot : ContDiffAt ℝ 2 (fun arg => rotAngle base (angle arg) (label arg)) site := by
    apply hl.add (Real.contDiff_arctan.contDiffAt.comp site _)
    exact (hsin.mul cosine).mul (turning_regular base hrad hang hm)
  have ray : ContDiffAt ℝ 2 (fun arg => baseRay base (angle arg) (label arg)) site := by
    apply (contDiffAt_piLp 2).2
    intro slot; fin_cases slot <;> simp [baseRay, rayVec] <;> fun_prop (disch := assumption)
  have normal : ContDiffAt ℝ 2 (fun arg => baseNormal base (angle arg) (label arg)) site := by
    apply (contDiffAt_piLp 2).2
    intro slot; fin_cases slot <;> simp [baseNormal, normalVec] <;> fun_prop (disch := assumption)
  have hn : baseNormal base (angle site) (label site) ≠ 0 := by
    intro he
    have eq := baseNormal_norm_sq base (angle site) (label site)
    rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at eq
    exact (factor_pos buffer (Ioo_subset_Icc_self hm) (label site)).ne eq
  have left := rotate_regular rot (direction_regular ray (baseRay_ne_zero base (angle site) (label site)))
  have right := rotate_regular rot (direction_regular normal hn)
  let val := fun arg => native splineScale (radial arg)
  have hscale : 0 < splineScale := by norm_num [splineScale]
  have hv : ContDiffAt ℝ 2 val site := native_regular _ hscale hrad hm
  have hiv := (native_interior hscale hm).2
  have piece (band : Fin 96) : ContDiffAt ℝ 2 (fun arg => model (fittedRows data param) (change arg) band (val arg)) site := by
    unfold model
    apply ContDiffAt.add
    · exact ((fitted_regular data param band hiv).of_le (show (2 : WithTop ℕ∞) ≤ 6 by decide)).comp (f := val) site hv
    · exact (TriplePrimitiveRows.kernel_regular.contDiffAt.comp site hv).clm_apply ((contDiffAt_pi.mp hc) band)
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hss : 0 < secondScale := by norm_num [secondScale]
  have hns := (native_interior hss hm).2.1.ne'
  have hnv : val site ≠ 0 := hiv.1.ne'
  have theta : ContDiffAt ℝ 2 (fun arg => seedAngle firstScale secondScale data.seed (radial arg) (sine arg) +
      (√(val arg))^3 * ∑ band : Fin 96, legendre (2*band.val+1) (sine arg) * model (fittedRows data param) (change arg) band (val arg)) site := by
    unfold seedAngle
    fun_prop (disch := assumption)
  simp only [roundSection, frame_eq]
  exact (theta.cos.smul left).add (theta.sin.smul right)

theorem round_congr {data : MovingData} {rows other : BandRows} (angle label : ℝ)
    (eq : ∀ band, rows band (native splineScale (Real.sin angle ^ 2)) = other band (native splineScale (Real.sin angle ^ 2))) :
    roundSection data rows angle label = roundSection data other angle label := by simp only [roundSection, eq]

theorem native_mem {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) : native splineScale radial ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hr.1 with he | pos
  · simp [← he, native]
  rcases eq_or_lt_of_le hr.2 with he | small
  · simp [he, native, stretch]
  exact Ioo_subset_Icc_self (native_interior (by norm_num [splineScale]) ⟨pos, small⟩).2

theorem round_model_eq {data : MovingData} {param : ℝ} {change : Parameter} {rows : BandRows}
    (eq : ∀ band value, value ∈ Icc (0 : ℝ) 1 → model (fittedRows data param) change band value = rows band value)
    (angle label : ℝ) : roundSection data (model (fittedRows data param) change) angle label = roundSection data rows angle label :=
  round_congr _ _ fun band => eq band _ (native_mem (square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)))

end Cartan.SquareRoundSpatialModel
