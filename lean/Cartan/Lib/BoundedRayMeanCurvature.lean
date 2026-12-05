import Cartan.Lib.PhysicalDistanceBochnerForms
import Cartan.Lib.PhysicalSlabGaugeSamples
import Cartan.Lib.ChordHeatNormalSquare
import Cartan.Lib.RoundCodimensionTwoFrame
import Cartan.Lib.TransverseRayEstimates

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.BoundedRayMeanCurvature

open PhysicalChordGauge ChordHeatAreaCalculus PhysicalDistanceHomotopy
open PhysicalDistanceBochnerForms PhysicalSlabGaugeSamples

variable {amb half : ℕ} {surface : Set (Vec amb)}

theorem tangent_radial (unit : ∀ point ∈ surface, ‖point‖ = 1) {point direction : Vec amb}
    (member : direction ∈ tangentSpaceT surface point) : ⟪direction, point⟫_ℝ = 0 := by
  change direction ∈ Submodule.span ℝ _ at member
  refine Submodule.span_induction (p := fun vec _ => ⟪vec, point⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ left right => by simp [inner_add_left, left, right])
    (fun scalar _ _ equal => by simp [real_inner_smul_left, equal]) member
  rintro vel ⟨curve, _, maps, origin, derivative⟩
  have equal : (fun time => ⟪curve time, curve time⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time inside
    rw [real_inner_self_eq_norm_sq, unit _ (maps inside), one_pow]
  have zero := ((derivative.inner ℝ derivative).congr_of_eventuallyEq equal.symm).unique (hasDerivAt_const (0 : ℝ) 1)
  rw [origin, real_inner_comm point vel] at zero
  linarith [real_inner_comm vel point]

theorem mean_radial (charts : ClosedCharts half surface) (unit : ∀ point ∈ surface, ‖point‖ = 1)
    {point : Vec amb} (member : point ∈ surface) :
    ⟪point, meanCurvatureT surface point⟫_ℝ = -((2 * half : ℕ) : ℝ) := by
  have normal : ∀ pos ∈ surface, ∀ vec ∈ tangentSpaceT surface pos, ⟪pos, vec⟫_ℝ = 0 :=
    fun _ _ _ inside => (real_inner_comm _ _).trans (tangent_radial unit inside)
  have diagonal (index) : ⟪point, secondFundamentalFormT surface point (tangentFrameT surface point index)
      (tangentFrameT surface point index)⟫_ℝ = -1 := by
    have mem : tangentFrameT surface point index ∈ tangentSpaceT surface point := Subtype.coe_prop _
    have law := (second_fundamental_form_coreT _ _ _ charts.2).2.2 id point member differentiableAt_id
      normal _ mem _ mem
    change _ = -⟪point, secondFundamentalFormT surface point _ _⟫_ℝ at law
    simp [real_inner_self_eq_norm_sq, (ChordHeatNormalSquare.frame_orthonormal surface point).norm_eq_one] at law
    linarith
  simp only [meanCurvatureT, inner_sum, diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    tangent_rank charts member, nsmul_eq_mul, mul_neg, mul_one]

theorem spherical_norm_mul_ray_normal (charts : ClosedCharts half surface) (codim : 2 * half + 2 = amb)
    (unit : ∀ point ∈ surface, ‖point‖ = 1) {point ray : Vec amb} (member : point ∈ surface)
    (perpendicular : ⟪point, ray⟫_ℝ = 0) (transverse : normalPartT surface point ray ≠ 0) :
    ‖meanCurvatureT surface point + ((2 * half : ℕ) : ℝ) • point‖ * ‖normalPartT surface point ray‖ =
      |⟪meanCurvatureT surface point, ray⟫_ℝ| := by
  let projected := tangentProjectionT surface point ray
  let remainder := normalPartT surface point ray
  let spherical := meanCurvatureT surface point + ((2 * half : ℕ) : ℝ) • point
  have projectedMem : projected ∈ tangentSpaceT surface point := Submodule.starProjection_apply_mem _ _
  have remainderOrth (vec) (inside : vec ∈ tangentSpaceT surface point) : ⟪remainder, vec⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ inside
  have radialOrth : ⟪point, remainder⟫_ℝ = 0 := by
    change ⟪point, ray - projected⟫_ℝ = 0
    rw [inner_sub_right, perpendicular, real_inner_comm projected point, tangent_radial unit projectedMem, sub_self]
  have radialSphere : ⟪point, spherical⟫_ℝ = 0 := by
    simp [spherical, inner_add_right, real_inner_smul_right, mean_radial charts unit member,
      unit point member]
  have orthSphere (vec) (inside : vec ∈ tangentSpaceT surface point) : ⟪vec, spherical⟫_ℝ = 0 := by
    simp [spherical, inner_add_right, real_inner_smul_right, tangent_radial unit inside,
      (real_inner_comm (meanCurvatureT surface point) vec).trans (mean_normal charts member vec inside)]
  obtain ⟨coef, equal⟩ := Round.normal_multiple_of_frame (frame := tangentFrameT surface point)
    (by simpa [tangent_rank charts member] using codim) (ChordHeatNormalSquare.frame_orthonormal surface point)
    (show point ≠ 0 by intro eqn; simpa [eqn] using unit point member) transverse
    (fun index => tangent_radial unit (Subtype.coe_prop _))
    (fun index => (real_inner_comm _ _).trans (remainderOrth _ (Subtype.coe_prop _)))
    (fun index => orthSphere _ (Subtype.coe_prop _)) radialOrth radialSphere
  have split : remainder + projected = ray := sub_add_cancel ..
  have pairing : ⟪meanCurvatureT surface point, ray⟫_ℝ = ⟪spherical, remainder⟫_ℝ := by
    have paired : ⟪spherical, ray⟫_ℝ = ⟪meanCurvatureT surface point, ray⟫_ℝ := by
      simp [spherical, inner_add_left, real_inner_smul_left, perpendicular]
    rw [← paired, ← split, inner_add_right, real_inner_comm projected spherical, orthSphere _ projectedMem, add_zero]
  change ‖spherical‖ * ‖remainder‖ = _
  change coef • remainder = spherical at equal
  rw [pairing, ← equal, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_mul,
    abs_of_nonneg (sq_nonneg ‖remainder‖), Real.norm_eq_abs, pow_two, mul_assoc]

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}

theorem graph_bounds_of_ray_factor (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (gated : Gate dim center height (1 / 2000)) (facts : GraphFacts dim center normal height)
    (centerCap : ∀ base ∈ baseSet dim center, |centerTrace dim center normal base| ≤ traceCap dim)
    (factor : ∀ base ∈ baseSet dim center, ∃ coef ∈ Icc (0 : ℝ) (3 / 2),
      ⟪meanCurvatureT (graphSet dim center normal height) (plot normal height base), velocity normal height base⟫_ℝ =
        coef * centerTrace dim center normal base) : GraphTraceBounds dim center normal height := by
  let graph := graphSet dim center normal height
  have dims : 2 * halfDim dim = dim + 4 := by rcases small with rfl | rfl <;> decide
  have capSmall : 2 * traceCap dim ≤ 1 := by rcases small with rfl | rfl <;> norm_num [traceCap]
  have unit (point) (member : point ∈ graph) : ‖point‖ = 1 := by
    obtain ⟨target, _, rfl⟩ := member
    exact norm_eq_of_mem_sphere target
  have slab (base) (mem : base ∈ baseSet dim center) : |height base| < 1 / 1024 := by linarith [gated.1 base mem]
  have estimates (base) (mem : base ∈ baseSet dim center) :
      ‖meanCurvatureT graph (plot normal height base) + ((dim + 4 : ℕ) : ℝ) • plot normal height base‖ ≤ 2 * traceCap dim ∧
      |⟪meanCurvatureT graph (plot normal height base), velocity normal height base⟫_ℝ - centerTrace dim center normal base| ≤ traceCap dim := by
    let point := plot normal height base
    let ray := velocity normal height base
    have belongs : point ∈ graph := plot_mem tube mem
    obtain ⟨unitN, ortho⟩ := tube.unit base mem
    have unitBase : ‖base‖ = 1 := by obtain ⟨basePt, _, rfl⟩ := mem; exact norm_eq_of_mem_sphere basePt
    have frame := TransverseRayEstimates.frame_inner unitBase unitN ortho (height base)
    have smallSlope := (facts.gateIff (1 / 2000) (by norm_num)).mp gated point belongs
    rw [energy_plot tube slab mem] at smallSlope
    have slopeBound : ‖tangentProjectionT graph point ray‖ ≤ 1 / 2000 := by
      change ‖tangentProjectionT graph point ray‖ ^ 2 + (160 * height base) ^ 2 ≤ _ at smallSlope
      nlinarith [sq_nonneg (160 * height base), norm_nonneg (tangentProjectionT graph point ray)]
    have triangle := norm_sub_norm_le ray (tangentProjectionT graph point ray)
    have lower : 3 / 4 ≤ ‖normalPartT graph point ray‖ := by
      change _ ≤ ‖ray - tangentProjectionT graph point ray‖
      have unitRay : ‖ray‖ = 1 := frame.1
      linarith
    have law := spherical_norm_mul_ray_normal facts.charts (by omega) unit belongs frame.2
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) lower))
    rw [dims] at law
    obtain ⟨coef, hc, prescribed⟩ := factor base mem
    let scalar := centerTrace dim center normal base
    have hcapped : |scalar| ≤ traceCap dim := centerCap base mem
    change ⟪meanCurvatureT graph point, ray⟫_ℝ = coef * scalar at prescribed
    rw [prescribed, abs_mul, abs_of_nonneg hc.1] at law
    constructor
    · nlinarith only [law, mul_le_mul_of_nonneg_right hc.2 (abs_nonneg scalar), hcapped,
        mul_le_mul_of_nonneg_left lower (norm_nonneg (meanCurvatureT graph point + ((dim + 4 : ℕ) : ℝ) • point))]
    · change |⟪meanCurvatureT graph point, ray⟫_ℝ - scalar| ≤ _
      rw [prescribed, ← sub_one_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)).trans hcapped
  have sphereBound (point) (mem : point ∈ graph) : ‖meanCurvatureT graph point + ((dim + 4 : ℕ) : ℝ) • point‖ ≤ 2 * traceCap dim := by
    rw [show graph = _ from PhysicalShortGraphSymmetry.graph_vectors tube height] at mem
    obtain ⟨base, hb, rfl⟩ := mem
    exact (estimates base hb).1
  refine ⟨?_, sphereBound, fun base mem => (estimates base mem).2⟩
  intro point mem
  have radial := mean_radial facts.charts unit mem
  rw [dims] at radial
  have sqBound := pow_le_pow_left₀ (norm_nonneg _) ((sphereBound point mem).trans capSmall) 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), unit point mem,
    mul_one, real_inner_smul_right, real_inner_comm point (meanCurvatureT graph point), radial] at sqBound
  change ‖meanCurvatureT graph point‖ ^ 2 ≤ ((dim + 4 : ℕ) : ℝ) ^ 2 + 1
  linarith

end Cartan.BoundedRayMeanCurvature
