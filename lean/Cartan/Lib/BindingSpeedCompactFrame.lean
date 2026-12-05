import Cartan.Lib.BindingSpeedCompactJets
import Cartan.Lib.BindingLevelPolarRayLimits
import Cartan.Proof.cartan_folded_binding_polar_meridian

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Cartan.BindingSpeedCompactFrame

open Folded SharpContinuation FoldedCenterPreparation BindingSpeedCompactJets FoldedBindingCollar

def root (param radius : ℝ) := √(1 + param * radius^2)
def axial (param radius : ℝ) := (root param radius)⁻¹
def scale (param radius : ℝ) := √param * axial param radius
def radius (param radius : ℝ) := radius * scale param radius
def displacement (param radius : ℝ) := -param * radius * axial param radius / (1 + root param radius)

theorem root_pos {param : ℝ} (hp : 0 < param) (coord : ℝ) : 0 < root param coord := by unfold root; positivity

theorem axial_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (axial param) := by
  unfold axial root; fun_prop (disch := intros; positivity)

theorem scale_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (scale param) := contDiff_const.mul (axial_smooth hp)

theorem radius_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (radius param) := contDiff_id.mul (scale_smooth hp)

theorem displacement_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (displacement param) := by
  unfold displacement axial root; fun_prop (disch := intros; positivity)

theorem displacement_identity {param : ℝ} (hp : 0 < param) (coord : ℝ) :
    1 + coord * displacement param coord = axial param coord := by
  have hs : root param coord ^ 2 = 1 + param*coord^2 := Real.sq_sqrt (by positivity)
  have hr := root_pos hp coord
  unfold displacement axial
  field_simp [show 1+root param coord ≠ 0 by linarith]
  nlinarith only [hs]

theorem weights {param : ℝ} (hp : 0 < param) (time : ℝ) :
    FoldedLogMeridianWeights.axis param time = axial param (exp (-time)) ∧
    FoldedLogMeridianWeights.radius param time = radius param (exp (-time)) ∧
    radiusAt param time = radius param (exp (-time)) := by
  have clock : timeRate param time = root param (exp (-time)) :=
    (sq_eq_sq₀ (FoldedLogMeridianWeights.rate_pos hp _).le (root_pos hp _).le).mp
      ((FoldedLogMeridianWeights.rate_sq hp time).trans (Real.sq_sqrt (by positivity)).symm)
  have ax : FoldedLogMeridianWeights.axis param time = axial param (exp (-time)) := congrArg (·⁻¹) clock
  refine ⟨ax,by unfold FoldedLogMeridianWeights.radius radius scale; rw [ax]; ring,?_⟩
  have he : exp (2*time) * exp (-time)^2 = 1 := by rw [← exp_nat_mul,← exp_add]; norm_num
  have hs : root param (exp (-time))^2 = 1+param*exp (-time)^2 := Real.sq_sqrt (by positivity)
  have hr := root_pos hp (exp (-time))
  apply (sq_eq_sq₀ (sqrt_nonneg _) (show 0 ≤ radius param (exp (-time)) by unfold radius scale axial; positivity)).mp
  unfold radius scale axial
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt hp.le,inv_pow,hs]
  field_simp
  linear_combination -he

structure Frame (param : ℝ) (sectionMap : Field (Vec 4)) (point : Plane) where
  center : Plane → Vec 3
  normal : Plane → Vec 3
  centerReg : ContDiffAt ℝ 1 center point
  normalReg : ContDiffAt ℝ 1 normal point
  represents : ∀ᶠ arg in 𝓝 point, ∀ site ∈ closedSites, base site = arg →
    sectionSlice sectionMap site.1 site.2 = center arg ∧ sliceNormal (sectionSlice sectionMap) site.1 site.2 = normal arg
  endpoint : point.1 = 0 → center point = !₂[cos point.2,sin point.2,0] ∧ normal point = !₂[0,0,1]

theorem frames {data : MovingData} {rows : BandRows} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (polar : PolarFrame param (roundSection data rows)) (point : Plane) (member : point ∈ baseBox) :
    Nonempty (Frame param (roundSection data rows) point) := by
  let points := sectionSlice (roundSection data rows)
  have regular := fun band => (cap band).1
  have label : point.2 ∈ closedLabels := member.2
  by_cases hz : point.1 = 0
  · let locate := fun pair : Plane => (radius param pair.1,pair.2)
    have reg : ContDiff ℝ ∞ locate := ((radius_smooth hp).comp contDiff_fst).prodMk contDiff_snd
    have atZero : locate point = (0,point.2) := by simp [locate,hz,radius]
    have inside : (0:ℝ) ∈ Icc 0 polar.width := ⟨le_rfl,polar.positive.le⟩
    refine ⟨⟨polar.point ∘ locate,polar.normal ∘ locate,?_,?_,?_,?_⟩⟩
    · exact ((atZero ▸ polar.point_smooth 0 inside _ label).comp point reg.contDiffAt).of_le (by simp)
    · exact ((atZero ▸ polar.normal_smooth 0 inside _ label).comp point reg.contDiffAt).of_le (by simp)
    · have near := (reg.continuous.continuousAt.fst (x := point)).eventually_lt_const (show (locate point).1 < polar.width by rw [atZero]; exact polar.positive)
      filter_upwards [near] with arg small
      intro site hit eqn
      subst arg
      have radEq := (weights hp site.1).2.2
      change radius param (exp (-site.1)) < polar.width at small
      have first := BindingLevelPolarRayLimits.model_closed hp tube regular buffer polar (radEq ▸ small) 0 hit.2
      have second := BindingLevelPolarRayLimits.model_closed hp tube regular buffer polar (radEq ▸ small) (π/2) hit.2
      simpa only [parallelSlice,BindingLevelPolarRayLimits.model,Real.sin_zero,Real.cos_zero,Real.cos_pi_div_two,Real.sin_pi_div_two,
        one_smul,zero_smul,zero_add,add_zero,radEq,comp_apply,locate,base] using And.intro first second
    · intro _; simpa only [comp_apply,atZero] using polar.limit_frame _ label
  · let read := fun pair : Plane => (-log pair.1,pair.2)
    have reg : ContDiffAt ℝ ∞ read point := ((contDiffAt_fst.log hz).neg).prodMk contDiffAt_snd
    have signed : point.2 ∈ labels := ⟨by linarith [label.1,pi_pos],label.2⟩
    refine ⟨⟨uncurry points ∘ read,uncurry (sliceNormal points) ∘ read,?_,?_,?_,fun bad => (hz bad).elim⟩⟩
    · exact (((FoldedEndpointAngularFrame.log_slice tube regular buffer _ signed).1).comp point reg).of_le (by simp)
    · exact (((FoldedEndpointAngularFrame.log_normal tube regular buffer _ signed).1).comp point reg).of_le (by simp)
    · exact .of_forall fun arg site _ eqn => by subst arg; simp [base,read,points,uncurry]

theorem uniform_center {param : ℝ} {sectionMap : Field (Vec 4)}
    (models : ∀ point ∈ baseBox, Nonempty (Frame param sectionMap point)) : ∃ bound : ℝ,
    ∀ site : Plane, 0 ≤ site.1 → site.2 ∈ chamber → ‖derivAxis 0 (sectionSlice sectionMap) site.1 site.2‖ ≤ bound := by
  let sites : Set Plane := Ici 0 ×ˢ chamber
  apply Exists.imp (p := fun bound => ∀ site ∈ sites, ‖derivAxis 0 (sectionSlice sectionMap) site.1 site.2‖ ≤ bound)
    (fun _ hyp site ht hl => hyp site ⟨ht,hl⟩)
  apply compact_bound (isCompact_Icc.prod isCompact_Icc) sites base _ (fun _ hit => base_mem hit.1 (Ioo_subset_Icc_self hit.2))
  intro point hit
  obtain ⟨frame⟩ := models point hit
  let top := ‖fderiv ℝ frame.center point‖ + 1
  have near := (frame.centerReg.continuousAt_fderiv (by simp)).norm.eventually_lt_const (show ‖fderiv ℝ frame.center point‖ < top by dsimp [top]; linarith)
  refine ⟨top, ?_⟩
  filter_upwards [near,frame.centerReg.eventually (by decide),eventually_eventually_nhds.mpr frame.represents] with arg bound regular agrees
  intro site member eqn
  subst arg
  have bd : DifferentiableAt ℝ base site := by unfold base; fun_prop
  have germ : uncurry (sectionSlice sectionMap) =ᶠ[𝓝 site] frame.center ∘ base :=
    model_germ member.2 bd.continuousAt (agrees.mono fun _ h next good same => (h next good same).1)
  have diff := (((regular.differentiableAt (by simp)).hasFDerivAt.comp site bd.hasFDerivAt).congr_of_eventuallyEq germ)
  rw [FoldedContactFrameCalculus.partial_eq diff.differentiableAt, diff.fderiv]
  apply ((fderiv ℝ frame.center (base site)).le_opNorm _).trans
  have one : ‖FoldedContactFrameCalculus.axisVector 0‖ = 1 := by norm_num [FoldedContactFrameCalculus.axisVector,Prod.norm_def]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((base_bound member.1 _).trans one.le)).trans bound.le

end Cartan.BindingSpeedCompactFrame
