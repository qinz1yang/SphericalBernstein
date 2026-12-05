import Cartan.Lib.SignedFocalAreaModel
import Cartan.Lib.FoldedContactWallParity

noncomputable section

open Function
open scoped ContDiff InnerProductSpace

namespace Cartan.SignedFocalAreaParity

open AxialFocalWeightedEuler SignedFocalAreaModel SignedFocalAreaRadial Folded
open FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedParallelWallReflection FoldedSlopeGramConvex

private theorem deriv_even_zero {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {curve : ℝ → Target} (parity : ∀ arg, curve (-arg) = curve arg) : deriv curve 0 = 0 := by
  have eqn := congrArg (fun fn : ℝ → Target => deriv fn 0) (funext parity)
  change deriv (fun arg => curve (-arg)) 0 = deriv curve 0 at eqn
  rw [deriv_comp_neg, neg_zero] at eqn
  have twice : (2 : ℝ) • deriv curve 0 = 0 := by
    simpa [two_smul] using congrArg (fun vec => vec + deriv curve 0) eqn.symm
  exact (smul_eq_zero.mp twice).resolve_left (by norm_num)

theorem axial (data : MovingData) (rows : BandRows) (param : ℝ) (order : ℕ) (point : Plane)
    (face : point.1 = 0) (height angular : ℝ) :
    (momentum (density data rows param order) point height (0, angular)).1 = 0 := by
  have zero : axisTangent (signedAngular data rows) (input point height) = 0 := by
    unfold axisTangent input
    simp only [face, compactRadius, zero_div]
    apply deriv_even_zero
    intro axis
    simp only [parallel_at_square, neg_sq]
  apply deriv_even_zero
  intro radial
  simp [density, gram, slopeArea, zero, neg_smul, smul_neg, inner_neg_left]

private theorem reflected (data : MovingData) (rows : BandRows) :
    FoldedContactWallParity.Reflects (signedAngular data rows) := by
  intro axis label
  apply FoldedSectionWallReflection.square_reflect
  apply FoldedSectionWallReflection.round_reflect
  rw [show 3 * FoldedContactWallParity.wall = Real.pi / 2 by unfold FoldedContactWallParity.wall; ring,
    Real.cos_pi_div_two]

private theorem fixed_deriv {curve : ℝ → Vec 3} {value : ℝ}
    (fixed : ∀ arg, mirror wall (curve arg) = curve arg) (smooth : DifferentiableAt ℝ curve value) :
    mirror wall (deriv curve value) = deriv curve value := by
  calc
    _ = deriv (fun arg => mirror wall (curve arg)) value :=
      ((mirror wall).hasFDerivAt.comp_hasDerivAt value smooth.hasDerivAt).deriv.symm
    _ = _ := by simp only [fixed]

private theorem wall_tangents {points : Field (Vec 3)} (reflects : FoldedContactWallParity.Reflects points)
    {axis height : ℝ} (regular : ContDiffAt ℝ ∞ (chart points) (axis, wall, height)) :
    let pos : Parameter := (axis, wall, height)
    mirror wall (axisTangent points pos) = axisTangent points pos ∧
    mirror wall (labelTangent points pos) = -labelTangent points pos ∧
    mirror wall (heightTangent points pos) = heightTangent points pos := by
  intro pos
  have reflect (amount coord label : ℝ) : parallelSlice points coord (2*wall-label) amount =
      mirror wall (parallelSlice points coord label amount) := FoldedContactWallParity.parallel_reflects reflects amount coord label
  have fixed (coord amount : ℝ) : mirror wall (parallelSlice points coord wall amount) = parallelSlice points coord wall amount := by
    have identity := (reflect amount coord wall).symm
    change mirror wall (parallelSlice points coord wall amount) = parallelSlice points coord (2*wall-wall) amount at identity
    rwa [show 2*wall-wall = wall by ring] at identity
  have surface : DifferentiableAt ℝ (fun arg : Parameter => parallelSlice points arg.1 arg.2.1 arg.2.2) pos :=
    regular.snd.differentiableAt (by simp)
  refine ⟨fixed_deriv (fun coord => fixed coord height) (surface.comp (f := fun coord : ℝ => (coord,wall,height)) axis (by fun_prop)), ?_,
    fixed_deriv (fixed axis) (surface.comp (f := fun amount : ℝ => (axis,wall,amount)) height (by fun_prop))⟩
  let curve := fun label => parallelSlice points axis label height
  have smooth : DifferentiableAt ℝ curve wall := surface.comp (f := fun label : ℝ => (axis,label,height)) wall (by fun_prop)
  have same : (fun label => curve (2*wall-label)) = (fun label => mirror wall (curve label)) :=
    funext (reflect height axis)
  have rate := ((mirror wall).hasFDerivAt.comp_hasDerivAt wall smooth.hasDerivAt).deriv
  change deriv (fun label => mirror wall (curve label)) wall = mirror wall (deriv curve wall) at rate
  rw [← same, deriv_comp_const_sub, show 2*wall-wall = wall by ring] at rate
  exact rate.symm

private theorem slope_focal {radial angular ray : Vec 3} (rate first second : ℝ)
    (fixedRadial : mirror wall radial = radial) (flipped : mirror wall angular = -angular)
    (fixedRay : mirror wall ray = ray) :
    slopeArea radial angular ray rate (first, -second) = slopeArea radial angular ray rate (first, second) := by
  let velocity := rate • (radial + first • ray)
  let tangent := angular + second • ray
  have fixed : mirror wall velocity = velocity := by simp [velocity, map_add, map_smul, fixedRadial, fixedRay]
  have flip : angular + (-second) • ray = -(mirror wall tangent) := by simp [tangent, flipped, fixedRay, neg_smul, add_comm]
  have ip := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (mirror wall)).mp (mirror_norm wall) velocity tangent
  rw [fixed] at ip
  change √((1 + ‖velocity‖ ^ 2) * ‖angular + (-second) • ray‖ ^ 2 - ⟪velocity, angular + (-second) • ray⟫_ℝ ^ 2) =
    √((1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2)
  rw [flip, norm_neg, mirror_norm, inner_neg_right, ip, neg_sq]

theorem focal {data : MovingData} {rows : BandRows} (param : ℝ) (order : ℕ) {point : Plane}
    (face : point.2 = 0) {height : ℝ} (good : Good data rows (input point height)) (radial : ℝ) :
    (momentum (density data rows param order) point height (radial, 0)).2 = 0 := by
  have pos : input point height = (compactRadius point.1, wall, height) := by simp [input, face]
  rw [pos] at good
  obtain ⟨fixed, flipped, ray⟩ := wall_tangents (reflected data rows) good.smooth
  apply deriv_even_zero
  intro angular
  apply congrArg (fun value => multiplier data rows param order point height * value)
  unfold gram
  rw [pos]
  exact slope_focal _ _ _ (by rw [map_smul, fixed]) (by rw [map_neg, flipped]) ray

end Cartan.SignedFocalAreaParity
