import Cartan.Lib.ClosedChartProjectionExtension
import Cartan.Lib.ClosedChartGreenFormula

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ClosedChartGreenFormula
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ClosedGaugeProjectionJets

variable {amb half : ℕ} {surface : Set (Vec amb)} {point : Vec amb}

structure Extension (surface : Set (Vec amb)) where
  proj : Vec amb → Vec amb →L[ℝ] Vec amb
  regular : ContDiff ℝ 1 proj
  agrees : EqOn proj (tangentProjectionT surface) surface

theorem tangent_mem_cone (charts : ClosedCharts half surface) (mem : point ∈ surface) {vec : Vec amb}
    (tangent : vec ∈ tangentSpaceT surface point) : vec ∈ tangentConeAt ℝ surface point := by
  obtain ⟨source, target, chart, ht, data⟩ := charts.2.2 point mem
  obtain ⟨base, hb, rfl⟩ := data.image_eq.symm ▸ (show point ∈ target ∩ surface from ⟨ht, mem⟩)
  rw [tangent_basics.1 _ _ _ _ _ _ _ (by decide) data base hb] at tangent
  obtain ⟨dir, rfl⟩ := tangent
  have near := data.isOpen_source.mem_nhds hb
  have reg := (data.contDiffOn.contDiffAt near).differentiableAt (by decide)
  apply tangentConeAt_mono (data.image_eq ▸ inter_subset_right)
  apply reg.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
  rw [tangentConeAt_of_mem_nhds near]
  exact mem_univ dir

theorem derivative_eq {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {first last : Vec amb → Target} (charts : ClosedCharts half surface) (mem : point ∈ surface)
    {dir : Vec amb} (tangent : dir ∈ tangentSpaceT surface point) (agrees : EqOn first last surface)
    (regFirst : DifferentiableAt ℝ first point) (regLast : DifferentiableAt ℝ last point) :
    fderiv ℝ first point dir = fderiv ℝ last point dir :=
  regFirst.hasFDerivAt.hasFDerivWithinAt.unique_on
    (regLast.hasFDerivAt.hasFDerivWithinAt.congr agrees (agrees mem)) (tangent_mem_cone charts mem tangent)

variable (extn : Extension surface)

def Extension.slope (distance : Vec amb → ℝ) (point : Vec amb) := extn.proj point (gradient distance point)

theorem Extension.slope_eq (distance : Vec amb → ℝ) (mem : point ∈ surface) :
    extn.slope distance point = tangentialGradient surface distance point := by rw [Extension.slope, extn.agrees mem]; rfl

theorem Extension.slope_mem (distance : Vec amb → ℝ) (mem : point ∈ surface) : extn.slope distance point ∈ tangentSpaceT surface point := by
  rw [extn.slope_eq distance mem]; exact Submodule.starProjection_apply_mem ..

theorem Extension.slope_regular {distance : Vec amb → ℝ} (reg : ContDiff ℝ 2 distance) :
    ContDiff ℝ 1 (extn.slope distance) := extn.regular.clm_apply (gradient_contDiff_one reg)

theorem Extension.column_jet (vec dir point : Vec amb) :
    fderiv ℝ (fun p => extn.proj p vec) point dir = fderiv ℝ extn.proj point dir vec := by
  rw [fderiv_clm_apply (extn.regular.differentiable (by decide) _) (differentiableAt_const vec)]
  simp

theorem Extension.proj_mem (vec : Vec amb) (mem : point ∈ surface) : extn.proj point vec ∈ tangentSpaceT surface point := by
  rw [extn.agrees mem]; exact Submodule.starProjection_apply_mem ..

theorem Extension.fixed (mem : point ∈ surface) {vec : Vec amb} (tangent : vec ∈ tangentSpaceT surface point) :
    extn.proj point vec = vec := by rw [extn.agrees mem]; exact Submodule.starProjection_eq_self_iff.mpr tangent

theorem Extension.symmetric (mem : point ∈ surface) (first last : Vec amb) :
    ⟪extn.proj point first, last⟫_ℝ = ⟪first, extn.proj point last⟫_ℝ := by
  rw [extn.agrees mem]; exact Submodule.inner_starProjection_left_eq_right ..

theorem Extension.jet_symmetric (charts : ClosedCharts half surface) (mem : point ∈ surface)
    {dir : Vec amb} (tangent : dir ∈ tangentSpaceT surface point) (first last : Vec amb) :
    ⟪fderiv ℝ extn.proj point dir first, last⟫_ℝ = ⟪first, fderiv ℝ extn.proj point dir last⟫_ℝ := by
  let pair := fun vec : Vec amb => toDual ℝ (Vec amb) vec
  have reg (vec : Vec amb) : DifferentiableAt ℝ (fun base => extn.proj base vec) point :=
    (extn.regular.differentiable (by decide) _).clm_apply (differentiableAt_const vec)
  have eqn : EqOn ((pair last) ∘ (fun p => extn.proj p first)) ((pair first) ∘ (fun p => extn.proj p last)) surface := by
    intro p hp
    exact (real_inner_comm ..).trans (extn.symmetric hp first last)
  have jets := derivative_eq charts mem tangent eqn ((pair last).differentiableAt.comp _ (reg first))
    ((pair first).differentiableAt.comp _ (reg last))
  rw [fderiv_comp _ (pair last).differentiableAt (reg first), fderiv_comp _ (pair first).differentiableAt (reg last)] at jets
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, extn.column_jet] at jets
  exact (real_inner_comm ..).trans jets

theorem Extension.jet_idem (charts : ClosedCharts half surface) (mem : point ∈ surface)
    {dir : Vec amb} (tangent : dir ∈ tangentSpaceT surface point) (vec : Vec amb) :
    fderiv ℝ extn.proj point dir vec = extn.proj point (fderiv ℝ extn.proj point dir vec) +
      fderiv ℝ extn.proj point dir (extn.proj point vec) := by
  have projReg := extn.regular.differentiable (by decide) point
  have colReg : DifferentiableAt ℝ (fun p => extn.proj p vec) point := projReg.clm_apply (differentiableAt_const vec)
  have eqn : EqOn (fun p => extn.proj p vec) (fun p => extn.proj p (extn.proj p vec)) surface :=
    fun _ hp => (extn.fixed hp (extn.proj_mem vec hp)).symm
  have jets := derivative_eq charts mem tangent eqn colReg (projReg.clm_apply colReg)
  rwa [fderiv_clm_apply projReg colReg, extn.column_jet, add_apply, ContinuousLinearMap.comp_apply,
    extn.column_jet, ContinuousLinearMap.flip_apply] at jets

theorem Extension.jet_second (charts : ClosedCharts half surface) (mem : point ∈ surface)
    {dir : Vec amb} (tangent : dir ∈ tangentSpaceT surface point) (vec : Vec amb) :
    fderiv ℝ extn.proj point dir vec = secondFundamentalFormT surface point dir vec := by
  have projJet := ((extn.regular.differentiable (by decide) point).hasFDerivAt.hasFDerivWithinAt (s := surface)).congr
    extn.agrees.symm (extn.agrees mem).symm
  exact congrArg (fun op : Vec amb →L[ℝ] Vec amb => op vec)
    (projJet.unique_on projJet.differentiableWithinAt.hasFDerivWithinAt (tangent_mem_cone charts mem tangent))

variable {distance : Vec amb → ℝ}

theorem Extension.slope_jet_normal (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) {dir : Vec amb} (tangent : dir ∈ tangentSpaceT surface point) :
    fderiv ℝ (extn.slope distance) point dir = extn.proj point (fderiv ℝ (extn.slope distance) point dir) +
      secondFundamentalFormT surface point dir (extn.slope distance point) := by
  have slopeReg := (extn.slope_regular reg).differentiable (by decide) point
  have projReg := extn.regular.differentiable (by decide) point
  have eqn : EqOn (extn.slope distance) (fun p => extn.proj p (extn.slope distance p)) surface :=
    fun _ hp => (extn.fixed hp (extn.slope_mem distance hp)).symm
  have jet := derivative_eq charts mem tangent eqn slopeReg (projReg.clm_apply slopeReg)
  rwa [fderiv_clm_apply projReg slopeReg, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    extn.jet_second charts mem tangent] at jet

theorem Extension.slope_hessian (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) {first last : Vec amb} (firstTan : first ∈ tangentSpaceT surface point)
    (lastTan : last ∈ tangentSpaceT surface point) :
    ⟪fderiv ℝ (extn.slope distance) point first, last⟫_ℝ =
      fderiv ℝ (fderiv ℝ distance) point first last + fderiv ℝ distance point (secondFundamentalFormT surface point first last) := by
  unfold Extension.slope
  rw [fderiv_clm_apply (extn.regular.differentiable (by decide) _) ((gradient_contDiff_one reg).differentiable (by decide) _),
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, inner_add_left, extn.symmetric mem,
    extn.fixed mem lastTan, FrozenGradientSystem.inner_fderiv_gradient reg.contDiffAt,
    extn.jet_symmetric charts mem firstTan, extn.jet_second charts mem firstTan, inner_gradient_left]

theorem Extension.slope_symmetric (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) {first last : Vec amb} (firstTan : first ∈ tangentSpaceT surface point)
    (lastTan : last ∈ tangentSpaceT surface point) :
    ⟪fderiv ℝ (extn.slope distance) point first, last⟫_ℝ = ⟪fderiv ℝ (extn.slope distance) point last, first⟫_ℝ := by
  rw [extn.slope_hessian charts mem reg firstTan lastTan, extn.slope_hessian charts mem reg lastTan firstTan,
    (reg.contDiffAt.isSymmSndFDerivAt (by simp)).eq first last,
    ((second_fundamental_form_coreT _ _ _ charts.2).1 _ mem _ firstTan _ lastTan).1]

theorem Extension.div_slope (charts : ClosedCharts half surface) (mem : point ∈ surface) (reg : ContDiff ℝ 2 distance) :
    tangentialDivergenceT surface (extn.slope distance) point = testLaplacian surface distance point := by
  simp only [tangentialDivergenceT, testLaplacian, meanCurvatureT, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro index _
  rw [real_inner_comm]
  exact extn.slope_hessian charts mem reg (Subtype.coe_prop _) (Subtype.coe_prop _)

theorem Extension.div_column (charts : ClosedCharts half surface) (mem : point ∈ surface) (vec : Vec amb) :
    tangentialDivergenceT surface (fun p => extn.proj p vec) point = ⟪meanCurvatureT surface point, vec⟫_ℝ := by
  simp only [tangentialDivergenceT, meanCurvatureT, sum_inner]
  apply Finset.sum_congr rfl
  intro index _
  have tangent : tangentFrameT surface point index ∈ tangentSpaceT surface point := Subtype.coe_prop _
  rw [extn.column_jet, ← extn.jet_symmetric charts mem tangent, extn.jet_second charts mem tangent]

end Cartan.ClosedGaugeProjectionJets
