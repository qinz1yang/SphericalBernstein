import Cartan.Lib.PhysicalTubeDefiningFunction
import Cartan.Lib.NormalTubeAmbient

noncomputable section

open Set Function Filter Topology Manifold InnerProductSpace
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.RoundGraphRayResidual

open Round NormalTube PhysicalTubeDefiningFunction

variable {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {width : ℝ}

structure Readout (base : Set (Sphere (dim+5))) (normal : Vec (dim+6) → Vec (dim+6)) (width : ℝ) where
  foot : Vec (dim+6) → Vec (dim+6)
  angle : Vec (dim+6) → ℝ
  smooth : ∀ point ∈ inSpace base, ∀ amount : ℝ, |amount| < width →
    let target := normalPoint point (normal point) amount
    ContDiffAt ℝ 4 foot target ∧ ContDiffAt ℝ 4 angle target
  reads : ∀ point ∈ inSpace base, ∀ amount : ℝ, |amount| < width → ∀ scale : ℝ, 0 < scale →
    let target := scale • normalPoint point (normal point) amount
    foot target = point ∧ angle target = amount

theorem exists_readout (tube : TubeData base normal width) : Nonempty (Readout base normal width) := by
  obtain ⟨opened,foot,angle,fs,ds,rec⟩ := tube.tubeCoordinates tube.pos le_rfl
  let target (point : Vec (dim+6)) (mem : point ∈ inSpace base) (amount : ℝ) : Sphere (dim+5) :=
    ⟨normalPoint point (normal point) amount, mem_sphere_zero_iff_norm.mpr (tube.norm_normalPoint mem amount)⟩
  refine ⟨⟨foot ∘ radialPoint,angle ∘ radialPoint,?_,?_⟩⟩
  · intro point mem amount short
    let placed := target point mem amount
    have eqn : radialPoint placed.val = placed := by simpa only [one_smul] using radialPoint_smul placed zero_lt_one
    have member : placed ∈ tubeRegion base normal width := ⟨point,mem,amount,short,rfl⟩
    have near := opened.mem_nhds (eqn.symm ▸ member)
    have reg := radialPoint_regular (dim := dim) (input := placed.val) (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp placed.property]; norm_num))
    constructor
    · exact contMDiffAt_iff_contDiffAt.mp (((fs.contMDiffAt near).of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)).comp _ reg)
    · exact contMDiffAt_iff_contDiffAt.mp (((ds.contMDiffAt near).of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)).comp _ reg)
  · intro point mem amount short scale positive
    change foot (radialPoint (scale • (target point mem amount).val)) = _ ∧ angle (radialPoint (scale • (target point mem amount).val)) = _
    rw [radialPoint_smul _ positive]
    exact rec point mem amount short _ rfl

namespace Readout

variable (coord : Readout base normal width)

def residual (offset : Vec (dim+6) → ℝ) (target : Vec (dim+6)) := coord.angle target - offset (coord.foot target)

theorem residual_zero : coord.residual 0 = coord.angle := by funext target; simp [residual]

theorem value {point : Vec (dim+6)} (mem : point ∈ inSpace base) {amount : ℝ} (short : |amount| < width) :
    coord.foot (normalPoint point (normal point) amount) = point ∧ coord.angle (normalPoint point (normal point) amount) = amount := by
  simpa only [one_smul] using coord.reads point mem amount short 1 zero_lt_one

theorem residual_smooth {point : Vec (dim+6)} (mem : point ∈ inSpace base) {amount : ℝ} (short : |amount| < width)
    {offset : Vec (dim+6) → ℝ} (smooth : ContDiff ℝ ∞ offset) :
    ContDiffAt ℝ 4 (coord.residual offset) (normalPoint point (normal point) amount) :=
  (coord.smooth point mem amount short).2.sub ((smooth.of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)).contDiffAt.comp _ (coord.smooth point mem amount short).1)

theorem graph_zero {offset : Vec (dim+6) → ℝ} (short : ∀ point ∈ inSpace base, |offset point| < width)
    {target : Vec (dim+6)} (member : target ∈ inSpace (graph base normal offset)) : coord.residual offset target = 0 := by
  obtain ⟨sp,⟨point,mem,eqn⟩,rfl⟩ := member
  obtain ⟨hf,ha⟩ := coord.value mem (short point mem)
  rw [residual,← eqn,hf,ha,sub_self]

theorem gradient_ray {point : Vec (dim+6)} (mem : point ∈ inSpace base) {amount : ℝ} (short : |amount| < width)
    {offset : Vec (dim+6) → ℝ} (smooth : ContDiff ℝ ∞ offset) :
    inner ℝ (gradient (coord.residual offset) (normalPoint point (normal point) amount))
      (normalDirection point (normal point) amount) = 1 := by
  have path : HasDerivAt (normalPoint point (normal point)) (normalDirection point (normal point) amount) amount :=
    ((Real.hasDerivAt_cos amount).smul_const _).add ((Real.hasDerivAt_sin amount).smul_const _)
  have rate := ((coord.residual_smooth mem short smooth).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt amount path
  rw [inner_gradient_left]
  apply rate.unique
  apply ((hasDerivAt_id amount).sub_const (offset point)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const short] with arg small
  have readArg := coord.value mem small
  simp only [comp_apply,residual,readArg.1,readArg.2,id_eq]

theorem gradient_radial {point : Vec (dim+6)} (mem : point ∈ inSpace base) {amount : ℝ} (short : |amount| < width)
    {offset : Vec (dim+6) → ℝ} (smooth : ContDiff ℝ ∞ offset) :
    let target := normalPoint point (normal point) amount
    inner ℝ (gradient (coord.residual offset) target) target = 0 := by
  intro target
  have path : HasDerivAt (fun scale : ℝ => scale • target) target 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const target
  have hs : DifferentiableAt ℝ (coord.residual offset) ((1:ℝ) • target) := by simpa only [one_smul] using (coord.residual_smooth mem short smooth).differentiableAt (by decide)
  have rate := hs.hasFDerivAt.comp_hasDerivAt 1 path
  rw [one_smul] at rate
  rw [inner_gradient_left]
  apply rate.unique
  apply (hasDerivAt_const 1 (amount-offset point)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds zero_lt_one] with scale positive
  obtain ⟨hf,ha⟩ := coord.reads point mem amount short scale positive
  simp only [comp_apply,residual,hf,ha,target]

theorem differential {offset : Vec (dim+6) → ℝ} (smooth : ContDiff ℝ ∞ offset) {point : Vec (dim+6)}
    (mem : point ∈ inSpace base) {amount : ℝ} (short : |amount| < width) (velocity : Vec (dim+6)) :
    let target := normalPoint point (normal point) amount
    inner ℝ (gradient (coord.residual offset) target) velocity =
      fderiv ℝ coord.angle target velocity - fderiv ℝ offset point (fderiv ℝ coord.foot target velocity) := by
  intro target
  obtain ⟨fs,hs⟩ := coord.smooth point mem amount short
  have rule := (hs.differentiableAt (by decide)).hasFDerivAt.sub
    ((smooth.differentiable (by simp) _).hasFDerivAt.comp target (fs.differentiableAt (by decide)).hasFDerivAt)
  rw [inner_gradient_left,show fderiv ℝ (coord.residual offset) target = _ from rule.fderiv]
  change _ - fderiv ℝ offset (coord.foot target) _ = _
  rw [(coord.value mem short).1]
  rfl

end Readout

theorem angle_trapping (tube : TubeData base normal width) {curve : ℝ → Vec (dim+6)} (continuous : Continuous curve)
    {gate : Set ℝ} (compact : IsCompact gate) {start : ℝ}
    (unique : ∀ amount ∈ gate, curve amount ∈ inSpace base → amount = start) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ radius > (0 : ℝ), ∀ amount ∈ gate, ∀ point ∈ inSpace base, ∀ step : ℝ, |step| < radius →
      normalPoint point (normal point) step = curve amount → dist amount start < epsilon := by
  let feet := inSpace base
  let : CompactSpace feet := isCompact_iff_compactSpace.mp tube.compact
  have hc : Continuous (fun p : feet => normal p.val) := continuousOn_iff_continuous_domRestrict.mp tube.continuousOn_normal
  let domain := gate ×ˢ (univ : Set feet)
  have comp : IsCompact domain := compact.prod isCompact_univ
  let moved := fun arg : ℝ × (ℝ × feet) => normalPoint arg.2.2.val (normal arg.2.2.val) arg.1
  have continuousMoved : Continuous moved := by
    unfold moved normalPoint
    exact ((Real.continuous_cos.comp continuous_fst).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
      ((Real.continuous_sin.comp continuous_fst).smul (hc.comp (continuous_snd.comp continuous_snd)))
  have all := comp.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun step arg => moved (step,arg) = curve arg.1 → dist arg.1 start < epsilon) (by
      rintro ⟨amount,point⟩ ⟨hit,_⟩
      by_cases eqn : point.val = curve amount
      · have hs := unique amount hit (eqn ▸ point.property)
        have near : ∀ᶠ arg : ℝ × (ℝ × feet) in 𝓝 (0,amount,point), dist arg.2.1 start < epsilon :=
          ((continuous_fst.comp continuous_snd).dist continuous_const).continuousAt.eventually_lt continuousAt_const (by simpa [hs] using positive)
        exact near.mono fun _ h _ => h
      · have neq : moved (0,amount,point) ≠ curve amount := by simpa [moved,normalPoint] using eqn
        have openSet := isOpen_ne_fun continuousMoved (continuous.comp (continuous_fst.comp continuous_snd))
        exact eventually_of_mem (openSet.mem_nhds neq) fun _ h bad => (h bad).elim)
  obtain ⟨radius,hr,near⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨radius,hr,fun amount hit point mem step small same => ?_⟩
  exact near (show step ∈ Metric.ball 0 radius by simpa [Metric.mem_ball,Real.dist_eq] using small)
    (amount,⟨point,mem⟩) ⟨hit,trivial⟩ same

theorem transverse_at_anchor (tube : TubeData base normal width) (coord : Readout base normal width)
    {curve : ℝ → Vec (dim+6)} (smoothCurve : ContDiff ℝ ∞ curve) {gate : Set ℝ} (compact : IsCompact gate) {start : ℝ}
    (member : curve start ∈ inSpace base) (unique : ∀ amount ∈ gate, curve amount ∈ inSpace base → amount = start)
    (positive : 0 < fderiv ℝ coord.angle (curve start) (deriv curve start)) :
    ∃ radius > (0 : ℝ), radius ≤ width ∧ ∀ (offset : Vec (dim+6) → ℝ), ContDiff ℝ ∞ offset →
      ∀ amount ∈ gate, ∀ point ∈ inSpace base, |offset point| < radius → ‖fderiv ℝ offset point‖ < radius →
      normalPoint point (normal point) (offset point) = curve amount →
      0 < inner ℝ (gradient (coord.residual offset) (curve amount)) (deriv curve amount) := by
  let E := Vec (dim+6)
  let eval := fun arg : ℝ × (E →L[ℝ] ℝ) => fderiv ℝ coord.angle (curve arg.1) (deriv curve arg.1) -
    arg.2 (fderiv ℝ coord.foot (curve arg.1) (deriv curve arg.1))
  let origin : ℝ × (E →L[ℝ] ℝ) := (start,0)
  have atStart := coord.smooth _ member 0 (by simpa using tube.pos)
  simp only [normalPoint,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at atStart
  have cc : ContinuousAt (fun arg : ℝ × (E →L[ℝ] ℝ) => curve arg.1) origin := smoothCurve.continuous.continuousAt.comp continuousAt_fst
  have vc : ContinuousAt (fun arg : ℝ × (E →L[ℝ] ℝ) => deriv curve arg.1) origin :=
    (smoothCurve.continuous_deriv (by simp)).continuousAt.comp continuousAt_fst
  have ec : ContinuousAt eval origin :=
    (((atStart.2.continuousAt_fderiv (by norm_num)).comp (f := fun arg : ℝ × (E →L[ℝ] ℝ) => curve arg.1) cc).clm_apply vc).sub
      (continuousAt_snd.clm_apply (((atStart.1.continuousAt_fderiv (by norm_num)).comp (f := fun arg : ℝ × (E →L[ℝ] ℝ) => curve arg.1) cc).clm_apply vc))
  have good : ∀ᶠ arg in 𝓝 origin, 0 < eval arg := continuousAt_const.eventually_lt ec (by simpa [eval,origin] using positive)
  obtain ⟨eps,he,near⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨rad,hr,trap⟩ := angle_trapping tube smoothCurve.continuous compact unique he
  refine ⟨min width (min eps rad),lt_min tube.pos (lt_min he hr),min_le_left ..,?_⟩
  intro offset smooth amount hit point mem size jet placed
  have nearA := trap amount hit point mem _ ((lt_min_iff.mp (lt_min_iff.mp size).2).2) placed
  have nearL : dist (fderiv ℝ offset point) (0 : E →L[ℝ] ℝ) < eps := by simpa using (lt_min_iff.mp (lt_min_iff.mp jet).2).1
  have pair : (amount,fderiv ℝ offset point) ∈ Metric.ball origin eps := max_lt nearA nearL
  have eqn := coord.differential smooth mem (lt_min_iff.mp size).1 (deriv curve amount)
  dsimp only at eqn
  rw [placed] at eqn
  exact eqn.symm ▸ near pair

end Cartan.RoundGraphRayResidual
