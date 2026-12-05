import Cartan.Lib.BindingCollarRadiusCalculus
import Cartan.Lib.BindingDecayPolarEstimates
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedEndpointSignedGraph

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.BindingLevelPolarRayLimits

open Folded FoldedBindingCollar SharpContinuation FoldedCenterPreparation

set_option maxHeartbeats 650000

def model {param sectionMap} (polar : PolarFrame param sectionMap) (amp : ℝ) (site : ℝ × ℝ) :=
  Real.cos amp • polar.point site + Real.sin amp • polar.normal site

private theorem parallel_continuous (points : Field (Vec 3)) (logq label amp : ℝ)
    (pc : ContinuousAt (Function.uncurry points) (logq,label)) (nc : ContinuousAt (Function.uncurry (sliceNormal points)) (logq,label)) :
    ContinuousAt (fun z => parallelSlice points logq z amp) label := by
  have incl : ContinuousAt (fun z : ℝ => (logq,z)) label := continuousAt_const.prodMk continuousAt_id
  exact (((continuousAt_const (y := Real.cos amp)).smul (pc.comp (x := label) incl)).add
    ((continuousAt_const (y := Real.sin amp)).smul (nc.comp (x := label) incl)))

theorem model_closed {param : ℝ} {data : MovingData} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) (polar : PolarFrame param (roundSection data rows))
    {logq : ℝ} (small : radiusAt param logq < polar.width) (amp : ℝ) {label : ℝ} (inside : label ∈ Icc 0 (Real.pi/6)) :
    parallelSlice (sectionSlice (roundSection data rows)) logq label amp = model polar amp (radiusAt param logq,label) := by
  let left := fun angle => parallelSlice (sectionSlice (roundSection data rows)) logq angle amp
  let right := fun angle => model polar amp (radiusAt param logq,angle)
  let region := Icc (0 : ℝ) (Real.pi/6)
  have rad : radiusAt param logq ∈ Icc 0 polar.width := ⟨(BindingCollarRadiusCalculus.radius_pos positive _).le,small.le⟩
  have first : ContinuousOn left region := by
    intro angle valid
    have signed : angle ∈ labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩
    exact (parallel_continuous (sectionSlice (roundSection data rows)) logq angle amp
      (FoldedEndpointAngularFrame.log_slice tube regular buffer logq signed).1.continuousAt
      (FoldedEndpointAngularFrame.log_normal tube regular buffer logq signed).1.continuousAt).continuousWithinAt
  have second : ContinuousOn right region := by
    intro angle valid
    have incl : ContinuousAt (fun z : ℝ => (radiusAt param logq,z)) angle := continuousAt_const.prodMk continuousAt_id
    have point := (polar.point_smooth _ rad angle valid).continuousAt.comp (x := angle) incl
    have normal := (polar.normal_smooth _ rad angle valid).continuousAt.comp (x := angle) incl
    exact (((continuousAt_const (y := Real.cos amp)).smul point).add ((continuousAt_const (y := Real.sin amp)).smul normal)).continuousWithinAt
  have closed : IsClosed {z ∈ region | left z = right z} := isClosed_Icc.isClosed_eq first second
  have interiorEq : Ioo (0 : ℝ) (Real.pi/6) ⊆ {z ∈ region | left z = right z} := by
    intro angle angleIn
    obtain ⟨point,normal,_⟩ := polar.samples logq angle angleIn small
    exact ⟨Ioo_subset_Icc_self angleIn, by simp only [left,right,model,parallelSlice,point,normal]⟩
  have ext := closure_minimal interiorEq closed
  rw [closure_Ioo (by positivity : 0 < Real.pi/6).ne] at ext
  exact (ext inside).2

theorem uniform_model {param sectionMap} (polar : PolarFrame param sectionMap) {eps : ℝ} (positive : 0 < eps) :
    ∃ width > (0 : ℝ), ∀ radial amp, |radial| < width → |amp| < width → ∀ label ∈ Icc 0 (Real.pi/6),
      |model polar amp (radial,label) 2| < eps ∧ ‖model polar (amp+Real.pi/2) (radial,label) - !₂[0,0,1]‖ < eps ∧
      |radial| * (‖fderiv ℝ polar.point (radial,label)‖ + ‖fderiv ℝ polar.normal (radial,label)‖) < eps := by
  let site := fun arg : (ℝ × ℝ) × ℝ => (arg.1.1,arg.2)
  let make := fun arg : (ℝ × ℝ) × ℝ => model polar arg.1.2 (site arg)
  let turn := fun arg : (ℝ × ℝ) × ℝ => model polar (arg.1.2+Real.pi/2) (site arg)
  let size := fun arg : (ℝ × ℝ) × ℝ => |arg.1.1| * (‖fderiv ℝ polar.point (site arg)‖ + ‖fderiv ℝ polar.normal (site arg)‖)
  let test := fun (ra : ℝ × ℝ) (label : ℝ) => |make (ra,label) 2| < eps ∧ ‖turn (ra,label) - !₂[0,0,1]‖ < eps ∧ size (ra,label) < eps
  have near (label : ℝ) (inside : label ∈ Icc 0 (Real.pi/6)) : ∀ᶠ arg in 𝓝 ((0,0),label), test arg.1 arg.2 := by
    let base : (ℝ × ℝ) × ℝ := ((0,0),label)
    have incl : ContinuousAt site base := continuousAt_fst.fst.prodMk continuousAt_snd
    have zeroRad : (0 : ℝ) ∈ Icc 0 polar.width := ⟨le_rfl,polar.positive.le⟩
    have ps := polar.point_smooth 0 zeroRad label inside
    have ns := polar.normal_smooth 0 zeroRad label inside
    have pc := ps.continuousAt.comp (x := base) incl
    have nc := ns.continuousAt.comp (x := base) incl
    have ac : ContinuousAt (fun arg : (ℝ × ℝ) × ℝ => arg.1.2) base := continuousAt_fst.snd
    have mc : ContinuousAt make base := ((Real.continuous_cos.continuousAt.comp ac).smul pc).add ((Real.continuous_sin.continuousAt.comp ac).smul nc)
    have shift := ac.add (continuousAt_const (y := Real.pi/2))
    have tc : ContinuousAt turn base := ((Real.continuous_cos.continuousAt.comp shift).smul pc).add ((Real.continuous_sin.continuousAt.comp shift).smul nc)
    have sc : ContinuousAt size base := continuousAt_fst.fst.abs.mul
      (((ps.fderiv_right (m := 0) (by simp)).continuousAt.norm.comp (x := base) incl).add ((ns.fderiv_right (m := 0) (by simp)).continuousAt.norm.comp (x := base) incl))
    obtain ⟨pointEq,normEq⟩ := polar.limit_frame label inside
    have origin : |make base 2| < eps ∧ ‖turn base - !₂[0,0,1]‖ < eps ∧ size base < eps := by
      simpa [make,turn,size,site,base,model,pointEq,normEq] using And.intro positive (And.intro positive positive)
    exact (((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp mc).abs.eventually_lt continuousAt_const origin.1).and
      (((tc.sub continuousAt_const).norm.eventually_lt continuousAt_const origin.2.1).and (sc.eventually_lt continuousAt_const origin.2.2))
  have uniform := isCompact_Icc.eventually_forall_of_forall_eventually (P := test) near
  obtain ⟨width,wpos,bound⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨width,wpos,?_⟩
  intro radial amp hr ha
  apply bound (show (radial,amp) ∈ Metric.ball ((0,0) : ℝ × ℝ) width from ?_)
  simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero,max_lt_iff] using And.intro hr ha

def Controlled (points : Field (Vec 3)) (logq label amp eps : ℝ) : Prop :=
  |parallelSlice points logq label amp 2| ≤ eps ∧
  ‖parallelSlice points logq label (amp+Real.pi/2) - !₂[0,0,1]‖ ≤ eps ∧
  ∃ vel : Vec 3, HasDerivAt (fun value => parallelSlice points value label amp) vel logq ∧ ‖vel‖ ≤ eps

theorem positive_control {param : ℝ} {data : MovingData} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) (polar : PolarFrame param (roundSection data rows))
    {eps : ℝ} (epsPos : 0 < eps) : ∃ width > (0 : ℝ), ∀ logq label amp, label ∈ Icc 0 (Real.pi/6) →
      radiusAt param logq < width → |amp| < width → Controlled (sectionSlice (roundSection data rows)) logq label amp eps := by
  obtain ⟨width,wpos,small⟩ := uniform_model polar epsPos
  refine ⟨min width polar.width,lt_min wpos polar.positive,?_⟩
  intro logq label amp inside smallRadius smallAmp
  let radial := radiusAt param logq
  let rate := -radial * (1-radial^2)
  have rpos := BindingCollarRadiusCalculus.radius_pos positive logq
  have inWidth := lt_min_iff.mp smallRadius
  have eqAt := fun val => model_closed positive tube regular buffer polar inWidth.2 val inside
  obtain ⟨scalar,turn,bound⟩ := small radial amp (by simpa [abs_of_pos rpos,radial] using inWidth.1) (smallAmp.trans_le (min_le_left ..)) label inside
  refine ⟨(eqAt amp) ▸ scalar.le,(eqAt (amp+Real.pi/2)) ▸ turn.le,?_⟩
  let site := (radial,label)
  let dir : ℝ × ℝ := (rate,0)
  have rs := BindingCollarRadiusCalculus.radius_hasDerivAt positive logq
  have inc := rs.prodMk (hasDerivAt_const logq label)
  have radIn : radial ∈ Icc 0 polar.width := ⟨rpos.le,inWidth.2.le⟩
  have pd := ((polar.point_smooth _ radIn _ inside).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt logq inc
  have nd := ((polar.normal_smooth _ radIn _ inside).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt logq inc
  let vel := Real.cos amp • fderiv ℝ polar.point site dir + Real.sin amp • fderiv ℝ polar.normal site dir
  have dv : HasDerivAt (fun value => model polar amp (radiusAt param value,label)) vel logq :=
    (pd.const_smul (Real.cos amp)).add (nd.const_smul (Real.sin amp))
  have near : ∀ᶠ value in 𝓝 logq, radiusAt param value < polar.width := rs.continuousAt.eventually_lt continuousAt_const inWidth.2
  refine ⟨vel,dv.congr_of_eventuallyEq (near.mono (fun _ ok => model_closed positive tube regular buffer polar ok amp inside)),?_⟩
  have dirLe : ‖dir‖ ≤ |radial| := by
    change max ‖rate‖ ‖(0 : ℝ)‖ ≤ |radial|
    rw [norm_zero, max_eq_left (norm_nonneg _), abs_of_pos rpos]; exact BindingCollarRadiusCalculus.abs_radius_rate_le positive logq
  have component (coeff : ℝ) (smallCoeff : |coeff| ≤ 1) (map : (ℝ × ℝ) →L[ℝ] Vec 3) : ‖coeff • map dir‖ ≤ |radial| * ‖map‖ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm |radial|]
    exact (mul_le_of_le_one_left (norm_nonneg _) smallCoeff).trans ((map.le_opNorm _).trans (mul_le_mul_of_nonneg_left dirLe (norm_nonneg _)))
  exact (norm_add_le ..).trans ((add_le_add (component _ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) _)
    (component _ (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) _)).trans (by simpa only [mul_add] using bound.le))

theorem reflect_control (data : MovingData) (rows : BandRows) {logq label amp eps : ℝ}
    (good : Controlled (sectionSlice (roundSection data rows)) logq label amp eps) :
    Controlled (sectionSlice (roundSection data rows)) logq (-label) (-amp) eps := by
  let points := sectionSlice (roundSection data rows)
  let mirror := FoldedOrbitGapReflection.mirror
  have refl := FoldedEndpointSignedGraph.parallel_reflect data rows
  have opposite : parallelSlice points logq (-label) (-amp+Real.pi/2) = -mirror (parallelSlice points logq label (amp+Real.pi/2)) := by
    rw [show -amp+Real.pi/2 = -(amp-Real.pi/2) by ring,refl]
    have flip : parallelSlice points logq label (amp-Real.pi/2) = -parallelSlice points logq label (amp+Real.pi/2) := by
      simp [parallelSlice, Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,neg_smul,add_comm]
    rw [flip,map_neg]
  obtain ⟨scalar,turn,vel,der,bound⟩ := good
  refine ⟨?_,?_,mirror vel,?_,by simpa only [FoldedOrbitGapReflection.mirror_norm,mirror] using bound⟩
  · rw [refl]; change |-(parallelSlice points logq label amp 2)| ≤ eps
    rwa [abs_neg]
  · rw [opposite]
    have eqn : !₂[0,0,1] = -mirror !₂[0,0,1] := by
      change (!₂[0,0,1] : Vec 3) = -!₂[0,-(0:ℝ),-(1:ℝ)]
      ext index; fin_cases index <;> norm_num
    calc ‖-mirror (parallelSlice points logq label (amp+Real.pi/2)) - !₂[0,0,1]‖ =
          ‖-(mirror (parallelSlice points logq label (amp+Real.pi/2)) - mirror !₂[0,0,1])‖ := by
            nth_rw 1 [eqn]; congr 1; abel
      _ = _ := by rw [norm_neg,← map_sub,FoldedOrbitGapReflection.mirror_norm]
      _ ≤ eps := turn
  · apply (mirror.hasFDerivAt.comp_hasDerivAt logq der).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun val => refl val label amp

theorem signed_control {param : ℝ} {data : MovingData} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) (polar : PolarFrame param (roundSection data rows))
    {eps : ℝ} (epsPos : 0 < eps) : ∃ width > (0 : ℝ), ∀ logq label amp, label ∈ labels →
      radiusAt param logq < width → |amp| < width → Controlled (sectionSlice (roundSection data rows)) logq label amp eps := by
  obtain ⟨width,wpos,small⟩ := positive_control positive tube regular buffer polar epsPos
  refine ⟨width,wpos,?_⟩
  intro logq label amp inside hr ha
  rcases le_total 0 label with pos | neg
  · exact small _ _ _ ⟨pos,inside.2⟩ hr ha
  · simpa only [neg_neg] using reflect_control data rows (small logq (-label) (-amp) ⟨neg_nonneg.mpr neg,neg_le.mp inside.1⟩ hr (by rwa [abs_neg]))

end Cartan.BindingLevelPolarRayLimits
