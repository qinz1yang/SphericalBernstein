import Cartan.Lib.PhysicalChordGauge
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold Cartan.PhysicalChordGauge

namespace Cartan.ClosedChartProjectionExtension

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

abbrev Endomorphism (amb : ℕ) := Vec amb →L[ℝ] Vec amb

variable {amb dim half : ℕ} {surface : Set (Vec amb)}
  {source : Set (Vec dim)} {target : Set (Vec amb)} {chart : Vec dim → Vec amb}

theorem local_projection (data : IsLocalParametrization 2 surface source target chart)
    {base : Vec dim} (member : base ∈ source) : ∃ proj : Vec amb → Endomorphism amb,
    ContDiffAt ℝ 1 proj (chart base) ∧ proj =ᶠ[𝓝[surface] chart base] tangentProjectionT surface := by
  let jac := fderiv ℝ chart
  let read := (jac base).toLinearMap.leftInverse.toContinuousLinearMap
  let coord := read ∘ chart
  have chartReg : ContDiffAt ℝ 2 chart base := data.contDiffOn.contDiffAt (data.isOpen_source.mem_nhds member)
  have coordReg : ContDiffAt ℝ 2 coord base := read.contDiff.contDiffAt.comp _ chartReg
  have coordJet : HasFDerivAt coord (ContinuousLinearEquiv.refl ℝ (Vec dim) : _ →L[ℝ] _) base := by
    convert read.hasFDerivAt.comp base (chartReg.differentiableAt (by decide)).hasFDerivAt using 1
    ext vector : 1
    exact ((jac base).toLinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (data.injective_fderiv member)) vector).symm
  let inverse := coordReg.localInverse coordJet (by decide)
  let recover := inverse ∘ read
  have baseEq : recover (chart base) = base := coordReg.localInverse_apply_image coordJet (by decide)
  have recoverReg : ContDiffAt ℝ 2 recover (chart base) :=
    ContDiffAt.comp (f := read) (g := inverse) _ (coordReg.to_localInverse coordJet (by decide)) read.contDiff.contDiffAt
  let trans := fun param => (jac param).adjoint
  let gram := fun param => trans param ∘L jac param
  let make := fun param => jac param ∘L Ring.inverse (gram param) ∘L trans param
  have jacReg : ContDiffAt ℝ 1 jac base := chartReg.fderiv_right (by decide)
  have transReg : ContDiffAt ℝ 1 trans base := (ContinuousLinearMap.adjoint :
    (Vec dim →L[ℝ] Vec amb) ≃ₗᵢ[ℝ] (Vec amb →L[ℝ] Vec dim)).contDiff.contDiffAt.comp base jacReg
  have gramReg : ContDiffAt ℝ 1 gram base := transReg.clm_comp jacReg
  have formula (param) (inside : param ∈ source) := gram_inverse_range_starProjection dim amb
    (tangentSpaceT surface (chart param)) (jac param) (data.injective_fderiv inside)
    (tangent_basics.1 _ _ _ _ _ _ _ (by decide) data _ inside)
  have unit : IsUnit (gram base) := (formula base member).1
  have invAt : ContDiffAt ℝ 1 Ring.inverse (gram base) := contDiffAt_ringInverse ℝ unit.unit
  have invReg : ContDiffAt ℝ 1 (fun param => Ring.inverse (gram param)) base := invAt.comp base gramReg
  have makeReg : ContDiffAt ℝ 1 make base := jacReg.clm_comp (invReg.clm_comp transReg)
  refine ⟨make ∘ recover, (baseEq.symm ▸ makeReg).comp _ (recoverReg.of_le (by decide)), ?_⟩
  let invChart := invFunOn chart source
  have inTarget : chart base ∈ target ∩ surface := data.image_eq ▸ mem_image_of_mem _ member
  have invEq : invChart (chart base) = base := data.injOn.leftInvOn_invFunOn member
  have invLim : Tendsto invChart (𝓝[surface] chart base) (𝓝 base) := by
    have lim := data.invFunOn_continuousOn (chart base) inTarget
    change Tendsto invChart (𝓝[target ∩ surface] chart base) (𝓝 (invChart (chart base))) at lim
    rwa [invEq, inter_comm, ← nhdsWithin_restrict surface inTarget.1 data.isOpen_target] at lim
  let localEquiv := coordReg.toOpenPartialHomeomorph coord coordJet (by decide)
  have near := invLim (localEquiv.open_source.mem_nhds (coordReg.mem_toOpenPartialHomeomorph_source coordJet (by decide)))
  filter_upwards [near, self_mem_nhdsWithin, nhdsWithin_le_nhds (data.isOpen_target.mem_nhds inTarget.1)] with point good onSurface inTarget'
  have inImage : point ∈ chart '' source := data.image_eq.symm ▸ ⟨inTarget', onSurface⟩
  have chartEq : chart (invChart point) = point := invFunOn_eq inImage
  have recovered : recover point = invChart point :=
    (congrArg recover chartEq).symm.trans (localEquiv.left_inv good)
  change make (recover point) = _
  rw [recovered]
  exact (formula _ (invFunOn_mem inImage)).2.2.symm.trans (congrArg (tangentProjectionT surface) chartEq)

theorem exists_projection (charts : ClosedCharts half surface) :
    ∃ proj : Vec amb → Endomorphism amb, ContDiff ℝ 1 proj ∧ EqOn proj (tangentProjectionT surface) surface := by
  let allowed := fun point : Vec amb => {value : Endomorphism amb | point ∈ surface → value = tangentProjectionT surface point}
  have convex (point) : Convex ℝ (allowed point) := by
    intro left hleft right hright first last _ _ sum mem
    rw [hleft mem, hright mem]
    exact (add_smul first last (tangentProjectionT surface point)).symm.trans (by rw [sum, one_smul])
  obtain ⟨proj, agrees⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Vec amb) convex (n := 1) (by
    intro point
    by_cases mem : point ∈ surface
    · obtain ⟨source, target, chart, ht, data⟩ := charts.2.2 point mem
      obtain ⟨base, hb, rfl⟩ := data.image_eq.symm ▸ (show point ∈ target ∩ surface from ⟨ht, mem⟩)
      obtain ⟨field, reg, eqn⟩ := local_projection data hb
      have near := eventually_nhdsWithin_iff.mp eqn
      refine ⟨{p | ContDiffAt ℝ 1 field p} ∩ {p | p ∈ surface → field p = tangentProjectionT surface p},
        inter_mem (reg.eventually (by decide)) near, field, ?_, fun _ hp => hp.2⟩
      exact fun p hp => (show ContDiffAt ℝ 1 field p from hp.1).contMDiffAt.contMDiffWithinAt
    · exact ⟨surfaceᶜ, charts.1.isClosed.isOpen_compl.mem_nhds mem, fun _ => 0,
        contMDiffOn_const, fun _ outside inside => (outside inside).elim⟩)
  exact ⟨proj, contMDiff_iff_contDiff.mp proj.contMDiff, fun _ mem => agrees _ mem⟩

end Cartan.ClosedChartProjectionExtension
