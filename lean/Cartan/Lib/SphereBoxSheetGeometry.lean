import Cartan.Lib.SphereBoxCoefficientRegularity
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.RoundPrescribedPatchTrace

noncomputable section

open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.SphereBoxAreaJets

open OffBindingGraphBoxes DivergenceJets

variable {dim : ℕ} {box : SphereBox dim} {surface : FoldedGateImages.Surface dim}
  {height : Base dim → ℝ} {slopeBound : ℝ} {base : Base dim}

def foot (height : Base dim → ℝ) (base : Base dim) : Site dim := (base, height base)

theorem foot_inside (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    inside (foot height base) := by
  obtain ⟨lo, hi⟩ := abs_le.mp (graph.value base mem)
  exact ⟨ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) mem, by change (-2 : ℝ) < height base; linarith,
    by change height base < 2; linarith⟩

theorem foot_smooth (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    ContDiffAt ℝ ∞ (foot height) base :=
  contDiffAt_id.prodMk (graph.smooth.contDiffAt (isOpen_ball.mem_nhds mem))

theorem first_pullback {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Site dim → Target} (reg : DifferentiableAt ℝ field (foot height base))
    (diff : DifferentiableAt ℝ height base) (index : Fin (dim + 4)) :
    Round.first (field ∘ foot height) base index = fderiv ℝ field (foot height base) (lift (firstJet height base) index) := by
  have chain := reg.hasFDerivAt.comp base ((hasFDerivAt_id base).prodMk diff.hasFDerivAt)
  change fderiv ℝ (field ∘ foot height) base (Round.axis index) = _
  rw [chain.fderiv]
  have coord : gradient height base index = fderiv ℝ height base (Round.axis index) := by
    rw [← inner_gradient_left (f := height), Round.axis, EuclideanSpace.inner_single_right]
    simp
  change fderiv ℝ field _ (Round.axis index, fderiv ℝ height base (Round.axis index)) =
    fderiv ℝ field _ (Round.axis index, gradient height base index)
  rw [coord]

theorem first_sheet (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) (index : Fin (dim + 4)) :
    Round.first (box.sheet height) base index = tangent box (firstJet height base) index :=
  first_pullback ((place_smooth box (foot_inside graph mem)).differentiableAt (by simp))
    ((graph.smooth.contDiffAt (isOpen_ball.mem_nhds mem)).differentiableAt (by simp)) index

theorem sheet_metric (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    Round.metric (box.sheet height) base = gram box (firstJet height base) := by
  ext row col
  simp only [Round.metric, first_sheet graph mem, gram, Matrix.gram_apply]

theorem sheet_along (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    Round.tangentCoeffs (box.sheet height) base (vertical box (foot height base)) = along box (firstJet height base) := by
  simp only [Round.tangentCoeffs, sheet_metric graph mem, first_sheet graph mem, along, firstJet, site, foot]

theorem sheet_residual (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    GaussianSection.normalPart (box.sheet height) base (vertical box (foot height base)) = residual box (firstJet height base) := by
  simp only [GaussianSection.normalPart, Round.tangentPart, sheet_along graph mem, first_sheet graph mem, residual]
  rfl

theorem place_perp {pos : Site dim} (mem : inside pos) (direction : Site dim) :
    ⟪fderiv ℝ box.place pos direction, box.place pos⟫_ℝ = 0 := by
  have same : (fun arg => ‖box.place arg‖ ^ 2) =ᶠ[𝓝 pos] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds mem] with arg insideBox
    simp [box.unit arg insideBox]
  have differential := ((place_smooth box mem).differentiableAt (by simp)).hasFDerivAt.norm_sq
  have vanishes := congrArg (fun op : Site dim →L[ℝ] ℝ => op direction) (differential.fderiv.symm.trans same.fderiv_eq)
  simp only [fderiv_const_apply, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, two_smul] at vanishes
  rw [real_inner_comm]
  linarith

theorem sheet_patch (graph : box.GraphOn surface height slopeBound) (mem : base ∈ ball 0 3) :
    (⟨box.sheet height, base⟩ : Round.Patch _ _).At (Round.inSpace (surface : Set _)) (box.sheet height base) :=
  ⟨rfl, _, mem, graph.patch⟩

variable {normal : Ambient dim → Ambient dim}

def normalSpeed (box : SphereBox dim) (height : Base dim → ℝ) (normal : Ambient dim → Ambient dim) (base : Base dim) :=
  ⟪vertical box (foot height base), normal (box.sheet height base)⟫_ℝ

theorem residual_normal (graph : box.GraphOn surface height slopeBound)
    (unit : Round.UnitNormal (dim + 4) (Round.inSpace (surface : Set _)) normal) (mem : base ∈ ball 0 3) :
    residual box (firstJet height base) = normalSpeed box height normal base • normal (box.sheet height base) := by
  let chart := box.sheet height
  let radial := chart base
  let signed := normal radial
  let speed := vertical box (foot height base)
  have atNormal := unit.2 _ _ (sheet_patch graph mem)
  have radialUnit : ‖radial‖ = 1 := box.unit _ (foot_inside graph mem)
  have signedUnit : ‖signed‖ = 1 := atNormal.1
  have indep : LinearIndependent ℝ (Round.first chart base) := by
    change LinearIndependent ℝ ((fderiv ℝ chart base).toLinearMap ∘ Round.axis)
    exact EuclideanSpace.orthonormal_single.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (graph.patch.2.2.1 _ mem))
  have tr (index : Fin (dim+4)) : ⟪Round.first chart base index, radial⟫_ℝ = 0 := by
    rw [show Round.first chart base index = _ from first_sheet graph mem index]
    exact place_perp (foot_inside graph mem) _
  have proj := FrameTangentProjection.tangentPart_eq radial signed speed indep
    (by rw [real_inner_self_eq_norm_sq, radialUnit]; norm_num) (by rw [real_inner_self_eq_norm_sq, signedUnit]; norm_num)
    atNormal.2.1 tr atNormal.2.2
  have vr : ⟪speed, radial⟫_ℝ = 0 := place_perp (foot_inside graph mem) _
  rw [← sheet_residual graph mem]
  change speed - Round.tangentPart chart base speed = ⟪speed, signed⟫_ℝ • signed
  rw [proj, FrameTangentProjection.project, vr, zero_smul, sub_zero, sub_sub_cancel]

theorem speed_orientation (graph : box.GraphOn surface height slopeBound)
    (unit : Round.UnitNormal (dim + 4) (Round.inSpace (surface : Set _)) normal) :
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ base ∈ ball 0 3,
      normalSpeed box height normal base = sign * ‖residual box (firstJet height base)‖ := by
  let speed := normalSpeed box height normal
  have reg : ContinuousOn speed (ball 0 3) := by
    intro point mem
    exact (((vertical_smooth box (foot_inside graph mem)).comp point (foot_smooth graph mem)).continuousAt.inner
      (unit.1 _ _ (sheet_patch graph mem)).continuousAt).continuousWithinAt
  have mag (point) (mem : point ∈ ball 0 3) : ‖residual box (firstJet height point)‖ = |speed point| := by
    rw [residual_normal graph unit mem, norm_smul, (unit.2 _ _ (sheet_patch graph mem)).1, mul_one, Real.norm_eq_abs]
  have nonzero (point) (mem : point ∈ ball 0 3) : speed point ≠ 0 := by
    intro zero
    have pos := norm_pos_iff.mpr (residual_ne box (jet := firstJet height point) (foot_inside graph mem))
    rw [mag point mem, zero, abs_zero] at pos
    exact lt_irrefl _ pos
  have noCross (left right : Base dim) (hleft : left ∈ ball 0 3) (hright : right ∈ ball 0 3)
      (neg : speed left ≤ 0) (pos : 0 ≤ speed right) : False := by
    obtain ⟨point, mem, zero⟩ := isPreconnected_ball.intermediate_value₂ hleft hright reg
      (g := fun _ => (0 : ℝ)) continuousOn_const neg pos
    exact nonzero point mem zero
  have center : (0 : Base dim) ∈ ball 0 3 := by simp
  by_cases positive : 0 ≤ speed 0
  · refine ⟨1, by norm_num, fun point mem => ?_⟩
    have pos := lt_of_not_ge (fun neg => noCross point 0 mem center neg positive)
    simp only [mag point mem, one_mul, abs_of_pos pos, speed]
  · refine ⟨-1, by norm_num, fun point mem => ?_⟩
    have neg := lt_of_not_ge (fun pos => noCross 0 point center mem (le_of_not_ge positive) pos)
    simp only [mag point mem, neg_one_mul, abs_of_neg neg, neg_neg, speed]

end Cartan.SphereBoxAreaJets
