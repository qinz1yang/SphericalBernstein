import Cartan.Spec.folded_sharp_level_binding_decay
import Cartan.Lib.BindingLevelCarrierTails
import Cartan.Lib.BindingLevelPolarRayLimits
import Cartan.Lib.BindingLevelPhysicalSamples
import Cartan.Lib.BindingLevelSlopeReadout
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.cartan_folded_binding_polar_meridian

noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates FoldedBindingCollar
  SharpContinuation BindingLevelCarrierTails BindingLevelRayDifferential BindingLevelPhysicalSamples
  BindingSolutionNormalSecants BindingLevelPhysicalVelocity BindingLevelSlopeReadout

private theorem slope_at_ray {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)} {height : Field ℝ}
    {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph) {point : Point 6}
    (member : point ∈ graph.carrier) {logq label amp eps : ℝ} (epsPos : 0 < eps)
    (valid : label ∈ labels) (band : |amp| < 1/2^22) (timeEq : |point.1| = stripTime param (Real.exp logq))
    (rotation : FoldedBindingMatrix.Rotation) (rayEq : point.2 = orbitRay sectionMap rotation logq label amp)
    (unit : ‖parallelSlice (sectionSlice sectionMap) logq label (amp+Real.pi/2)‖ = 1) (rateLe : timeRate param logq ≤ 2)
    (control : BindingLevelPolarRayLimits.Controlled (sectionSlice sectionMap) logq label amp eps)
    (physical : ∀ (curve : ℝ → Point 6) (vel : Point 6), curve 0 = point → HasDerivAt curve vel 0 →
      (∀ᶠ step in 𝓝 0, curve step ∈ graph.carrier) → ⟪point.2,vel.2⟫_ℝ = 0 →
      |vel.2 (Fin.last 5)| ≤ (eps + |point.2 (Fin.last 5)|) * length vel) : graph.slope point ≤ 5*eps := by
  let embed := meridianEmbedding rotation
  have unitTurn : ‖orbitRay sectionMap rotation logq label (amp+Real.pi/2)‖ = 1 := by
    rw [orbit_eq,(meridianEmbedding rotation).norm_map]; exact unit
  obtain ⟨gradEq,nonzero⟩ := at_ray pres logq valid band rotation timeEq unitTurn
  rw [← rayEq,Prod.mk.eta] at gradEq nonzero
  apply slope_bound member nonzero epsPos.le
  · obtain ⟨vel,der,bound⟩ := control.2.2
    have mapped : HasDerivAt (fun value => orbitRay sectionMap rotation value label amp) (embed vel) logq := by
      simp only [orbit_eq]
      exact embed.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt logq der
    have ht := time_bound positive pres valid band timeEq rotation mapped
    rw [← rayEq,Prod.mk.eta,embed.norm_map] at ht
    exact ht.trans (mul_le_mul rateLe bound (norm_nonneg _) (by norm_num))
  · rw [gradEq,orbit_eq,← embed_vertical rotation,← map_sub,(meridianEmbedding rotation).norm_map]
    exact control.2.1
  · intro vel tangent orth
    obtain ⟨curve,base,_,der,onCurve⟩ := regularCylinderLevelCurve member nonzero tangent orth
    have bound := physical curve vel base der onCurve tangent
    have lastEq : point.2 (Fin.last 5) = parallelSlice (sectionSlice sectionMap) logq label amp 2 := by rw [rayEq]; rfl
    rw [lastEq] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by linarith only [control.1]) (Contact.len_nonneg _))

private theorem decay_on_carrier {dim : ℕ} (large : 8 ≤ dim) {moving : MovingData} {rows : BandRows}
    (tube : BufferedTube moving (parameter dim)) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (polar : PolarFrame (parameter dim) (roundSection moving rows))
    {force phase map height} (solution : Solution dim (roundSection moving rows) force phase map height)
    {graph : LevelGraph 6} (pres : Presentation (parameter dim) (roundSection moving rows) height graph)
    (heights : ∀ error > (0 : ℝ), ∃ cutoff : ℝ, ∀ point ∈ graph.carrier, cutoff ≤ |point.1| → |graph.distance point| ≤ error) :
    bindingDecay graph := by
  intro error errorPos
  let eps := error/8
  have epsPos : 0 < eps := div_pos errorPos (by norm_num)
  let param := parameter dim
  have largeReal : 8 ≤ (dim : ℝ) := by exact_mod_cast large
  have positive : 0 < param := div_pos (by norm_num) (by linarith : 0 < (dim:ℝ)-1)
  have smallParam : param ≤ 1 := (div_le_one (by linarith : 0 < (dim:ℝ)-1)).mpr (by linarith)
  let axis : Vec dim := EuclideanSpace.single ⟨0,by omega⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis]
  obtain ⟨extension,smooth,flat,agrees⟩ := BindingSolutionScalarExtension.solution_extension large solution unit
  have physicalSmall := BindingSolutionScalarExtension.tangent_small smooth flat agrees epsPos
  obtain ⟨ballSize,ballPos,ballBound⟩ := Metric.mem_nhds_iff.mp physicalSmall
  obtain ⟨width,wpos,small⟩ := BindingLevelPolarRayLimits.signed_control positive tube regular buffer polar epsPos
  obtain ⟨heightCut,heightBound⟩ := heights (min eps (width/2)) (lt_min epsPos (half_pos wpos))
  obtain ⟨start,radii⟩ := BindingDecayPolarEstimates.radius_tail positive (lt_min wpos (half_pos ballPos))
  let startLog := max 0 start
  refine ⟨max 1 (max heightCut (stripTime param (Real.exp startLog))),?_⟩
  intro point member tail
  have away : point.1 ≠ 0 := by
    intro zero
    have impossible := (le_max_left (1:ℝ) (max heightCut (stripTime param (Real.exp startLog)))).trans tail
    norm_num [zero] at impossible
  have cuts := max_le_iff.mp (max_le_iff.mp tail).2
  have heightSmall := heightBound point member cuts.1
  obtain ⟨logq,label,amp,rotation,valid,band,timeEq,rayEq⟩ := pres.covers point member.1 member.2.1 away
  have beyond : startLog ≤ logq := (strip_order positive).le_iff_le.mp (cuts.2.trans_eq timeEq)
  have nonnegLog : 0 ≤ logq := (le_max_left ..).trans beyond
  have rad := lt_min_iff.mp (radii logq ((le_max_right ..).trans beyond))
  have data := pres.on_ray logq label valid amp band rotation point.1 timeEq
  rw [← rayEq,Prod.mk.eta] at data
  have ampSmall : |amp| < width := by
    rw [← data.2.2.1]
    exact (heightSmall.trans (min_le_right ..)).trans_lt (half_lt_self wpos)
  have rateLe : timeRate param logq ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).mpr
    have den : 1 ≤ Real.exp (2*logq) := Real.one_le_exp (by linarith)
    linarith only [(div_le_self positive.le den).trans smallParam]
  have unitTurn := FoldedEndpointAngularFrame.parallel_unit tube regular buffer logq valid (amp+Real.pi/2)
  have estimate := slope_at_ray positive pres member epsPos valid band timeEq rotation rayEq unitTurn rateLe
    (small logq label amp valid rad.1 ampSmall)
  have near : Cylinder.location |point.1| point.2 axis ∈ Metric.ball (pole axis) ballSize := by
    apply Metric.mem_ball.mpr
    have chord := pole_chord unit member.2.1 (abs_nonneg point.1)
    rw [show Cylinder.warp |point.1| = radiusAt param logq by rw [timeEq,warp_time positive]] at chord
    linarith only [chord,rad.2]
  have slope : graph.slope point ≤ 5*eps := by
    apply estimate
    intro curve vel base der onCurve tangent
    apply curve_vertical unit member.2.1 away tangent base der
    intro path speed pathEq speedDer
    apply ballBound near path speed
    · simp [pathEq,base]
    · exact speedDer
    · have awayAlong : ∀ᶠ step in 𝓝 0, (curve step).1 ≠ 0 := der.continuousAt.fst.eventually_ne (by simpa only [base] using away)
      filter_upwards [onCurve,awayAlong] with step inside nonzero
      rw [pathEq]
      exact location_in_image solution positive tube buffer pres unit inside nonzero
  dsimp only [eps] at slope heightSmall ⊢
  linarith only [heightSmall.trans (min_le_left ..),slope,errorPos]

theorem folded_sharp_level_binding_decay : Cartan.Spec.folded_sharp_level_binding_decay := by
  intro moving dim large param tube _cylinder
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  have buffers : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows) ∧
      Nonempty (PolarFrame param (roundSection moving rows))) := by
    obtain ⟨cutoff,pos,fine⟩ := cartan_folded_smoothed_slice_buffer moving dim large tube
    refine ⟨cutoff,pos,?_⟩
    intro rows force ready
    have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
    have buffer := fine rows caps (fun band => (ready.1 band).2.2)
    exact ⟨buffer,cartan_folded_binding_polar_meridian moving param positive tube rows caps buffer⟩
  obtain ⟨cutoff,pos,fine⟩ := buffers.and (distance_on_closed_gate moving dim large tube)
  refine ⟨cutoff,pos,?_⟩
  intro rows force ready
  dsimp only
  intro time inTime map height solution gate graph pres
  obtain ⟨⟨buffer,⟨polar⟩⟩,heights⟩ := fine rows force ready
  exact decay_on_carrier large tube (fun band => (ready.1 band).1) buffer polar solution pres
    (heights time inTime map height solution gate graph pres)

end Cartan.Proof
