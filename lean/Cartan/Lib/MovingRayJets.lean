import Cartan.Lib.MovingFoldedFrameSmooth
import Cartan.Lib.SpatialHolomorphicJets

noncomputable section

open Set Complex
open scoped ContDiff Real

namespace Cartan.MovingRayJets

open MovingSplineSpans SpatialHolomorphicJets

def toSquare (pos : ℝ × ℝ) : ℝ × ℝ := (Real.sin pos.1 ^ 2, Real.sin (3 * pos.2) ^ 2)

def angleDomain : Set (ℝ × ℝ) := toSquare ⁻¹' chamber ∩ (Ioo 0 (π/2) ×ˢ Ioo 0 (π/6))

theorem angle_open : IsOpen angleDomain :=
  (chamber_open.preimage (by unfold toSquare; fun_prop)).inter (isOpen_Ioo.prod isOpen_Ioo)

def chartPoint (pos : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin (√pos.1), Real.arcsin (√pos.2) / 3)

theorem good_chart {pos : ℝ × ℝ} (member : pos ∈ chamber) : chartPoint pos ∈ angleDomain := by
  have ray : pos.1 ∈ Ioo (0 : ℝ) 1 := member.1.1
  have angular : pos.2 ∈ Ioo (0 : ℝ) 1 := member.2
  have root {val : ℝ} (hv : val ∈ Ioo (0 : ℝ) 1) : √val ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 hv.1, by simpa using (Real.sqrt_lt_sqrt hv.1.le hv.2)⟩
  have angle {val : ℝ} (hv : val ∈ Ioo (0 : ℝ) 1) : Real.arcsin (√val) ∈ Ioo (0 : ℝ) (π/2) :=
    ⟨Real.arcsin_pos.2 (root hv).1, Real.arcsin_lt_pi_div_two.2 (root hv).2⟩
  have back {val : ℝ} (hv : val ∈ Ioo (0 : ℝ) 1) : Real.sin (Real.arcsin (√val)) ^ 2 = val := by
    rw [Real.sin_arcsin (by linarith [(root hv).1]) (root hv).2.le, Real.sq_sqrt hv.1.le]
  refine ⟨?_, angle ray, div_pos (angle angular).1 (by norm_num), ?_⟩
  · have eqn : toSquare (chartPoint pos) = pos := by
      simp [toSquare, chartPoint, show 3 * (Real.arcsin (√pos.2) / 3) = Real.arcsin (√pos.2) by ring,
        back ray, back angular]
    change toSquare (chartPoint pos) ∈ chamber
    rwa [eqn]
  · change Real.arcsin (√pos.2) / 3 < π/6
    linarith [(angle angular).2]

theorem chart_smooth {pos : ℝ × ℝ} (member : pos ∈ chamber) : ContDiffAt ℝ ∞ chartPoint pos := by
  have root {val : ℝ} (hv : val ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ (fun arg : ℝ => Real.arcsin (√arg)) val := by
    have lt : √val < 1 := by simpa using Real.sqrt_lt_sqrt hv.1.le hv.2
    exact (Real.contDiffAt_arcsin (by linarith [Real.sqrt_nonneg val]) lt.ne).comp val (Real.contDiffAt_sqrt hv.1.ne')
  exact ((root member.1.1).comp pos contDiffAt_fst).prodMk (((root member.2).comp pos contDiffAt_snd).div_const 3)

theorem normalAngle_smooth (data : MovingData) (point : ℂ × ℝ × ℝ)
    (hr : point.2.1 ∈ Ioo (0 : ℝ) 1) (good : point.2.1 ∉ badRadials) :
    ContDiffAt ℝ ∞ (fun pos : ℂ × ℝ × ℝ => normalAngle data.seed data.profile pos.1 pos.2.1 pos.2.2) point := by
  have hp : 0 < splineScale := by norm_num [splineScale]
  have hnat := (native_smooth hp hr).comp point (contDiffAt_fst.comp point contDiffAt_snd)
  have hn : 0 < native splineScale point.2.1 := div_pos hr.1 (stretch_pos hp hr)
  have bas (index : Fin 525) := (basis_smooth (native_regular hr good) index).comp point hnat
  have seed := (seed_smooth data.seed point.2 hr).comp point contDiffAt_snd
  simp only [Function.comp_def] at hnat bas seed
  have control := control_smooth data.profile
  have leg := legendre_smooth
  have cast : ContDiff ℝ ∞ (fun val : ℝ => (val : ℂ)) := ofRealCLM.contDiff
  dsimp only [normalAngle]
  fun_prop (disch := positivity)

theorem normalAngle_entire (data : MovingData) (radial sine : ℝ) :
    Differentiable ℂ (fun param => normalAngle data.seed data.profile param radial sine) := by
  have control := control_entire data.profile
  unfold normalAngle
  fun_prop

theorem ray_regular (data : MovingData) (closed : closedChart data) :
    Regular angleDomain (fun point => rawRay data.base data.seed data.profile point.1 point.2.1 point.2.2) := by
  constructor
  · intro point hp
    have hr : Real.sin point.2.1 ^ 2 ∈ Ioo (0 : ℝ) 1 := hp.1.1.1
    have ha : Real.sin (3 * point.2.2) ^ 2 ∈ Ioo (0 : ℝ) 1 := hp.1.2
    have label : point.2.2 ∈ Ioo 0 (π/6) := hp.2.2
    have basepos := (closed 0 (Or.inl ⟨le_rfl, by norm_num⟩) _ ⟨label.1.le,label.2.le⟩ _
      ⟨hr.1.le, hr.2.le⟩).1
    have frame := MovingFoldedFrameSmooth.frame_smooth data.base point.2 hr ha
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, label.1], by linarith [label.2]⟩).ne' basepos
    have first (slot : Fin 4) := (contDiffAt_piLp 2).1 frame.fst slot
    have second (slot : Fin 4) := (contDiffAt_piLp 2).1 frame.snd slot
    have angle := normalAngle_smooth data (point.1, Real.sin point.2.1 ^ 2, Real.sin (3 * point.2.2)) hr hp.1.1.2
    have composed := angle.comp point (by fun_prop : ContDiffAt ℝ ∞ (fun pos : ℂ × ℝ × ℝ =>
      (pos.1, Real.sin pos.2.1 ^ 2, Real.sin (3 * pos.2.2))) point)
    simp only [Function.comp_def] at composed first second
    apply contDiffAt_pi.mpr
    intro slot
    have hf := (first slot).comp point (contDiffAt_snd (p := point))
    have hs := (second slot).comp point (contDiffAt_snd (p := point))
    have hcos := (Complex.contDiff_cos (n := ∞)).restrict_scalars ℝ
    have hsin := (Complex.contDiff_sin (n := ∞)).restrict_scalars ℝ
    have cast : ContDiff ℝ ∞ (fun val : ℝ => (val : ℂ)) := ofRealCLM.contDiff
    simp only [Function.comp_def] at hf hs
    dsimp only [rawRay]
    fun_prop
  · intro pos hp
    apply differentiable_pi.mpr
    intro slot
    have angle := normalAngle_entire data (Real.sin pos.1 ^ 2) (Real.sin (3 * pos.2))
    dsimp only [rawRay]
    exact (angle.ccos.const_mul ((foldedFrame firstScale secondScale data.base pos.1 pos.2).1 slot : ℂ)).add
      (angle.csin.const_mul ((foldedFrame firstScale secondScale data.base pos.1 pos.2).2 slot : ℂ))

theorem chart_pullback {value : Type*} [NormedAddCommGroup value] [NormedSpace ℂ value]
    {field : ℂ × ℝ × ℝ → value} (regular : Regular angleDomain field) :
    Regular chamber (fun point => field (point.1, chartPoint point.2)) := by
  refine ⟨fun point hp => ?_, fun pos hp => regular.holomorphic _ (good_chart hp)⟩
  simpa only [Function.comp_def] using (regular.smooth (point.1, chartPoint point.2) (good_chart hp)).comp point
    (contDiffAt_fst.prodMk ((chart_smooth hp).comp point contDiffAt_snd))

end Cartan.MovingRayJets
