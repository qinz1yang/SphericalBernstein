import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.FoldedOrbitSymmetries
import Cartan.Spec.round_graph_trace_jacobi_at_zero

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedMeridianResidualMotion

open Folded SharpContinuation FoldedCenterPreparation FoldedGateSpeedTransfer FoldedEndpointGraphChart

set_option maxHeartbeats 1200000

attribute [local irreducible] roundSection sectionSlice

def angularFamily (param : ℝ) (sectionMap : Field (Vec 4)) (height angular : Field ℝ)
    (arg : ℝ × (ℝ × ℝ)) : Vec 4 :=
  physicalAngularGraph param sectionMap (height + arg.1 • angular) arg.2.1 arg.2.2

theorem family_smooth {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {height angular : Field ℝ}
    (smoothHeight : ChamberSmooth height) (smoothAngular : ChamberSmooth angular)
    {site : ℝ × ℝ} (inside : interior site.1 site.2) (amp : ℝ) :
    ContDiffAt ℝ ∞ (angularFamily param (roundSection moving rows) height angular) (amp, site) := by
  let sectionMap := roundSection moving rows
  let coord := FoldedEndpointGraphChart.coordinates sectionMap
  let base := (amp, site)
  let angle (arg : ℝ × (ℝ × ℝ)) := uncurry height (coord arg.2) + arg.1 * uncurry angular (coord arg.2)
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  obtain ⟨coordReg, chartReg⟩ := chart_smooth (site := site) positive tube regular buffer inside.1 valid (angle base)
  have coords : ContDiffAt ℝ ∞ (fun arg : ℝ × (ℝ × ℝ) => coord arg.2) base := coordReg.comp base contDiffAt_snd
  have hood : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 (coord site) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, inside.2⟩
  have hr : ContDiffAt ℝ ∞ (uncurry height) (coord site) := smoothHeight.contDiffAt hood
  have zr : ContDiffAt ℝ ∞ (uncurry angular) (coord site) := smoothAngular.contDiffAt hood
  have angleReg : ContDiffAt ℝ ∞ angle base := (hr.comp (g := uncurry height) base coords).add
    (contDiffAt_fst.mul (zr.comp (g := uncurry angular) base coords))
  apply (chartReg.comp base (contDiffAt_snd.prodMk angleReg)).congr_of_eventuallyEq
  have near : Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  filter_upwards [(continuous_snd.continuousAt (x := base)).preimage_mem_nhds near] with arg member
  have valid' : arg.2.2 ∈ labels := ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
  obtain ⟨unit, bounds, _⟩ := sample_data tube regular buffer arg.2 member.1 valid'
  exact graph_sample sectionMap (height + arg.1 • angular) arg.2 positive unit bounds

theorem represented_velocity {moving : MovingData} {dim : ℕ} (positive : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows} (buffer : SectionBuffer (roundSection moving rows))
    {height angular : Field ℝ} {speed : Vec (dim + 6) → ℝ} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (represented : Represents dim (roundSection moving rows) height normal speed angular)
    {site : ℝ × ℝ} (radial : site.1 ∈ Ioo (0 : ℝ) (Real.pi / 2)) (valid : site.2 ∈ labels)
    (axis : Vec dim) (unit : ‖axis‖ = 1) :
    let family := angularFamily (parameter dim) (roundSection moving rows) height angular
    let point := meridianPoint axis (physicalAngularGraph (parameter dim) (roundSection moving rows) height site.1 site.2)
    ∃ velocity : Vec 4, HasDerivAt (fun amp : ℝ => family (amp, site)) velocity 0 ∧
      ⟪meridianPoint axis velocity, normal point⟫_ℝ = speed point := by
  intro family point
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let clock := FoldedEndpointRadialWeights.logRadius (sectionMap site.1 site.2 2)
  let ray := fun angle : ℝ => FoldedLogMeridianModel.model param sectionMap (fun _ _ => angle) clock site.2
  let place := PhysicalGraphPlacement.meridian axis unit
  let value := height clock site.2
  let rate := angular clock site.2
  have raySmooth : ContDiff ℝ ∞ ray := by
    dsimp only [ray, FoldedLogMeridianModel.model, FoldedLogMeridianModel.lift, FoldedLogMeridianModel.ray, parallelSlice]
    apply FoldedLogMeridianModel.insert.contDiff.comp
    fun_prop
  have rayRate := (raySmooth.differentiable (by simp) value).hasDerivAt
  have location : point = place (ray value) := congrArg place (FoldedLogMeridianModel.sample_eq positive tube buffer height radial valid)
  have sample (amp : ℝ) : family (amp, site) = ray (value + amp * rate) :=
    FoldedLogMeridianModel.sample_eq positive tube buffer (height + amp • angular) radial valid
  have pathRate : HasDerivAt (fun amp : ℝ => value + amp * rate) rate 0 :=
    (hasDerivAt_mul_const rate).const_add value
  refine ⟨rate • deriv ray value, ?_, ?_⟩
  · exact (rayRate.scomp_of_eq 0 pathRate (by simp)).congr_of_eventuallyEq (Eventually.of_forall sample)
  · have repr := represented clock site.2 valid axis unit
    change speed (place (ray value)) = rate * ⟪deriv (place ∘ ray) value, normal (place (ray value))⟫_ℝ at repr
    have dr : deriv (place ∘ ray) value = place (deriv ray value) :=
      (place.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt value rayRate).deriv
    rw [dr] at repr
    change ⟪place (rate • deriv ray value), normal point⟫_ℝ = speed point
    rw [location, map_smul, real_inner_smul_left]
    exact repr.symm

theorem meridian_mem {moving : MovingData} {dim : ℕ} (positive : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {force time map height}
    (solution : Solution dim (roundSection moving rows) force time map height)
    {beta label : ℝ} (radial : beta ∈ Ioo (0 : ℝ) (Real.pi / 2)) (valid : label ∈ labels)
    (axis : Vec dim) (unit : ‖axis‖ = 1) :
    meridianPoint axis (physicalAngularGraph (parameter dim) (roundSection moving rows) height beta label) ∈
      Round.inSpace (range map) := by
  let graph := physicalAngularGraph (parameter dim) (roundSection moving rows) height
  let place := PhysicalGraphPlacement.meridian axis unit
  have normOne : ‖place (graph beta label)‖ = 1 := (place.norm_map _).trans
    (unit_sample positive tube regular buffer height radial valid)
  let point : Sphere (dim + 5) := ⟨place (graph beta label), mem_sphere_zero_iff_norm.mpr normOne⟩
  refine ⟨point, ?_, rfl⟩
  rw [solution.image]
  exact subset_closure ⟨beta, radial, label, valid, axis, unit, 1, (FoldedOrbitSymmetries.act_identity _).symm⟩

end Cartan.FoldedMeridianResidualMotion
