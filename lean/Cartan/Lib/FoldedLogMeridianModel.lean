import Cartan.Lib.FoldedLogMeridianWeights
import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.FoldedSquareInverse
import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.FoldedInteriorAngularChart

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 900000

namespace Cartan.FoldedLogMeridianModel

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights

def insert : Vec 3 × ℝ →L[ℝ] Vec 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun pair => !₂[pair.1 0,pair.1 1,pair.2,pair.1 2]
    map_add' := by intro left right; ext index; fin_cases index <;> rfl
    map_smul' := by intro scale value; ext index; fin_cases index <;> rfl }

theorem inner_insert (left right : Vec 3) (first second : ℝ) :
    ⟪insert (left,first), insert (right,second)⟫_ℝ = ⟪left,right⟫_ℝ + first * second := by
  simp [insert, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]; ring

def ray (points : Field (Vec 3)) (height : Field ℝ) : Field (Vec 3) := fun time label =>
  parallelSlice points time label (height time label)

def lift (param : ℝ) (angular : Field (Vec 3)) : Field (Vec 4) := fun time label =>
  insert (radius param time • angular time label, axis param time)

def model (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) :=
  lift param (ray (sectionSlice sectionMap) height)

theorem weights_log {param value : ℝ} (hp : 0 < param) (inside : value ∈ Ioo (0 : ℝ) 1) :
    let time := FoldedEndpointRadialWeights.logRadius value
    axis param time = FoldedEndpointRadialWeights.axial param value ∧
    radius param time = FoldedEndpointRadialWeights.radius param value := by
  intro time
  obtain ⟨rad,wp,ab,rp⟩ := FoldedEndpointRadialWeights.entries hp inside
  have sq := Real.sq_sqrt (Real.sqrt_pos.mp wp).le
  have eqexp : exp time = value / √(1 - value^2) := exp_log (div_pos inside.1 (sqrt_pos.mpr rad))
  have axisSq := rate_sq hp time
  rw [exp_neg, eqexp, inv_div, div_pow, sq_sqrt rad.le] at axisSq
  have mulSq : (timeRate param time * value)^2 = FoldedEndpointRadialWeights.weight param value ^ 2 := by
    rw [mul_pow, axisSq, FoldedEndpointRadialWeights.weight, sq]
    field_simp [inside.1.ne']; ring
  have weights := (sq_eq_sq₀ (mul_pos (rate_pos hp _) inside.1).le wp.le).mp mulSq
  have ax : axis param time = FoldedEndpointRadialWeights.axial param value := by
    simp only [axis,FoldedEndpointRadialWeights.axial,← weights]
    field_simp [inside.1.ne',(rate_pos hp time).ne']
  refine ⟨ax, (sq_eq_sq₀ (radius_pos hp time).le rp.le).mp ?_⟩
  have unit := unit_weights hp time
  rw [ax] at unit
  rw [FoldedEndpointRadialWeights.radius, sq_sqrt (sqrt_pos.mp rp).le]; linarith

theorem log_of_level {value time : ℝ} (pos : 0 < value) (level : value ^ 2 = FoldedSlice.targetLevel time) :
    FoldedEndpointRadialWeights.logRadius value = time := by
  have bound := (FoldedSlice.targetLevel_mem time).2
  have rad : 0 < 1-value^2 := by linarith
  have hp := exp_pos (2*time)
  have level' : value^2 * (1 + exp (2*time)) = exp (2*time) := (eq_div_iff (by positivity)).mp level
  have sq : (value / √(1 - value^2))^2 = exp time ^ 2 := by
    rw [div_pow,sq_sqrt rad.le,← exp_nat_mul]; norm_num only [Nat.cast_ofNat]
    apply (div_eq_iff rad.ne').mpr
    linarith only [level']
  rw [FoldedEndpointRadialWeights.logRadius, (sq_eq_sq₀ (div_pos pos (sqrt_pos.mpr rad)).le (exp_pos _).le).mp sq, log_exp]

private theorem place_eq (param value : ℝ) (hp : 0 < param) (inside : value ∈ Ioo (0 : ℝ) 1) (angular : Vec 3) :
    FoldedEndpointGraphChart.place param value angular = insert
      (radius param (FoldedEndpointRadialWeights.logRadius value) • angular,
        axis param (FoldedEndpointRadialWeights.logRadius value)) := by
  obtain ⟨ax,rad⟩ := weights_log hp inside
  rw [ax,rad]; rfl

theorem sample_coordinates (sectionMap : Field (Vec 4)) {param : ℝ} (hp : 0 < param)
    (height : Field ℝ) (beta label : ℝ) (unit : ‖sectionMap beta label‖ = 1)
    (inside : sectionMap beta label 2 ∈ Ioo (0 : ℝ) 1) :
    physicalAngularGraph param sectionMap height beta label =
      model param sectionMap height (FoldedEndpointRadialWeights.logRadius (sectionMap beta label 2)) label :=
  (FoldedEndpointRadialWeights.graph_coordinates sectionMap height beta label hp unit inside).trans
    (place_eq param (sectionMap beta label 2) hp inside _)

theorem sample_eq {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ)
    {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (π/2)) (hl : label ∈ labels) :
    let sectionMap := roundSection data rows
    let time := FoldedEndpointRadialWeights.logRadius (sectionMap beta label 2)
    physicalAngularGraph param sectionMap height beta label = model param sectionMap height time label := by
  intro sectionMap time
  exact sample_coordinates sectionMap hp height beta label (FoldedMeridianUndilation.roundSection_unit data rows tube hl)
    (FoldedEndpointRadialWeights.source_entry buffer hb hl)

theorem model_eq_sample {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) (height : Field ℝ)
    (time : ℝ) {label : ℝ} (hl : label ∈ labels) :
    let sectionMap := roundSection data rows
    let beta := sectionBeta sectionMap time label
    beta ∈ Ioo (0 : ℝ) (π/2) ∧ model param sectionMap height time label = physicalAngularGraph param sectionMap height beta label := by
  intro sectionMap beta
  obtain ⟨hb,pos,sq⟩ := FoldedSquareInverse.sectionBeta_facts buffer time hl
  refine ⟨hb, ?_⟩
  rw [sample_eq hp tube buffer height hb hl, log_of_level pos sq]

theorem lift_gap (param time label : ℝ) (angular : Field (Vec 3)) (index : Fin 3) :
    gap (lift param angular time label).ofLp index = radius param time * sliceGap (angular time label) index := by
  fin_cases index <;> simp [lift, insert, sliceGap, gap, PiLp.smul_apply] <;> ring

theorem ordered {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {param : ℝ} (hp : 0 < param)
    (height : Field ℝ) (time : ℝ) {label : ℝ} (valid : label ∈ labels) (small : |height time label| ≤ 1 / 2^18) :
    FoldedOrbitChordTransfer.Sorted (model param sectionMap height time label) := by
  apply FoldedChamberChordCoordinates.sorted_of_gaps
  intro index
  change 0 ≤ gap (lift param _ time label).ofLp index
  rw [lift_gap]
  apply mul_nonneg (radius_pos hp time).le
  obtain ⟨lower,positive,bounds⟩ := buffer.stretches
  have ht := FoldedSlice.targetLevel_mem time
  change 0 ≤ sliceGap (parallelSlice (sectionSlice sectionMap) time label (height time label)) index
  rw [FoldedInteriorAngularChart.parallel_at_logSquare]
  exact (mul_nonneg positive.le (FoldedBufferSampleRecovery.source_gap_nonneg valid index)).trans
    ((bounds _ ⟨ht.1.le,ht.2⟩ label valid _ small).2 index)

theorem same_site {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {param : ℝ} (hp : 0 < param)
    {left right : Field ℝ} {first second : ℝ × ℝ} (hl : first.2 ∈ labels) (hr : second.2 ∈ labels)
    (bl : |uncurry left first| ≤ 1/2^18) (br : |uncurry right second| ≤ 1/2^18)
    (eqn : uncurry (model param sectionMap left) first = uncurry (model param sectionMap right) second) : first = second := by
  obtain ⟨time,label⟩ := first
  obtain ⟨next,other⟩ := second
  have ax : axis param time = axis param next := congrArg (fun point : Vec 4 => point 2) eqn
  obtain rfl := (axis_strictMono hp).injective ax
  have ang := congrArg FoldedSlice.nonaxial eqn
  have back (angular : Vec 3) (axial : ℝ) : FoldedSlice.nonaxial (insert (angular,axial)) = angular := by
    ext index; fin_cases index <;> rfl
  simp only [uncurry,model,lift,back] at ang
  have projected := (smul_right_injective (Vec 3) (radius_pos hp time).ne') ang
  change parallelSlice _ time label (left time label) = parallelSlice _ time other (right time other) at projected
  rw [FoldedInteriorAngularChart.parallel_at_logSquare] at projected
  have ht := FoldedSlice.targetLevel_mem time
  have same := buffer.injective _ ⟨ht.1.le,ht.2⟩ (x₁ := (label,left time label)) (x₂ := (other,right time other))
    ⟨hl,abs_le.mp bl⟩ ⟨hr,abs_le.mp br⟩ projected
  exact Prod.ext rfl (congrArg Prod.fst same)

end Cartan.FoldedLogMeridianModel
