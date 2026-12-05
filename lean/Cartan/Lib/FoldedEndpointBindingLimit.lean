import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.FoldedOrbitChordTransfer
import Cartan.Lib.FoldedGraphTargets

noncomputable section

open Set Metric Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedEndpointBindingLimit

open Folded SharpContinuation FoldedReflectionBinding

theorem seam_section (data : MovingData) (rows : BandRows) (beta : ℝ) :
    roundSection data rows beta 0 = !₂[Real.sin beta, 0, Real.cos beta, 0] := by
  have chebZero (band : ℕ) : cheb (2 * band + 1) 0 = 0 := by
    have parity := FoldedLabelReflection.odd_cheb band 0
    rw [neg_zero] at parity
    linarith
  have legZero (band : ℕ) : legendre (2 * band + 1) 0 = 0 := by
    have parity := FoldedLabelReflection.odd_legendre band 0
    rw [neg_zero] at parity
    linarith
  have unit : ‖(!₂[Real.sin beta, 0, Real.cos beta, 0] : Vec 4)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  ext index
  fin_cases index <;> simp [roundSection, seedAngle, foldedFrame, rotateSection, chebZero, legZero, unit]

theorem seam_slice (data : MovingData) (rows : BandRows) (time : ℝ) :
    sectionSlice (roundSection data rows) time 0 = !₂[1,0,0] := by
  let power := Real.exp (2*time)
  let level := power / (1+power)
  have hp : 0 < power := Real.exp_pos _
  have hl : 0 < level := div_pos hp (by positivity)
  have hu : level < 1 := (div_lt_one (by positivity : 0 < 1+power)).2 (by linarith)
  have radial (arg : ℝ) (hr : arg ∈ Icc (0 : ℝ) 1) :
      (roundSection data rows (Real.arcsin (√arg)) 0 2)^2 = 1-arg := by
    rw [seam_section]
    change Real.cos (Real.arcsin (√arg)) ^ 2 = 1 - arg
    rw [Real.cos_arcsin, Real.sq_sqrt hr.1, Real.sq_sqrt (sub_nonneg.mpr hr.2)]
  have site : 1-level ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have onlyRoot : {arg ∈ Icc (0 : ℝ) 1 | (roundSection data rows (Real.arcsin (√arg)) 0 2)^2 = level} =
      {1-level} := by
    ext arg
    constructor
    · rintro ⟨hr, he⟩
      change arg = 1-level
      rw [radial arg hr] at he
      linarith
    · rintro rfl
      exact ⟨site, (radial _ site).trans (by ring)⟩
  have selected : sectionBeta (roundSection data rows) time 0 = Real.arcsin (√(1-level)) := by
    change Real.arcsin (√(sInf {arg ∈ Icc (0 : ℝ) 1 | (roundSection data rows (Real.arcsin (√arg)) 0 2)^2 = level})) = _
    rw [onlyRoot, csInf_singleton]
  have hsin : Real.sin (Real.arcsin (√(1-level))) = √(1-level) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1-level)]) (Real.sqrt_le_one.mpr site.2)
  have pos : 0 < √(1-level) := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  ext index
  fin_cases index <;> simp [sectionSlice, selected, seam_section, hsin, direction, EuclideanSpace.norm_eq,
    Fin.sum_univ_three, Real.norm_eq_abs, Real.sqrt_sq pos.le, pos.ne']

private def scaledSeam (param beta : ℝ) : Vec 4 := !₂[Real.sin beta, 0, Real.cos beta / √param, 0]

private def seamSample (param beta : ℝ) : Vec 4 :=
  let axial := direction (scaledSeam param beta) 2
  !₂[√(1 - axial^2), 0, axial, 0]

private theorem graph_seam (data : MovingData) (rows : BandRows) (param : ℝ) {height : Field ℝ}
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label) (beta : ℝ) :
    physicalAngularGraph param (roundSection data rows) height beta 0 = seamSample param beta := by
  have zeroHeight (time : ℝ) : height time 0 = 0 := by
    have h := odd time 0 ⟨by linarith [Real.pi_pos], by positivity⟩
    rw [neg_zero] at h
    linarith
  simp [physicalAngularGraph, parallelSlice, zeroHeight, seam_slice, dilatedSection, seam_section, seamSample, scaledSeam]

private theorem seam_continuous {param : ℝ} (hp : 0 < param) : ContinuousAt (seamSample param) 0 := by
  have hc : Continuous (scaledSeam param) := by unfold scaledSeam; fun_prop
  have nz : scaledSeam param 0 ≠ 0 := fun eq => by
    have bad := congrArg (fun point : Vec 4 => point 2) eq
    simp [scaledSeam, (Real.sqrt_pos.mpr hp).ne'] at bad
  have directionCont : ContinuousAt (fun beta => direction (scaledSeam param beta)) 0 :=
    (hc.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul hc.continuousAt
  have axialCont : ContinuousAt (fun beta => direction (scaledSeam param beta) 2) 0 :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.comp directionCont
  unfold seamSample
  fun_prop

private theorem seam_binding {param : ℝ} (hp : 0 < param) : seamSample param 0 = axialSample := by
  ext index
  fin_cases index <;> simp [seamSample, scaledSeam, direction, axialSample, EuclideanSpace.norm_eq,
    Fin.sum_univ_four, (Real.sqrt_pos.mpr hp).ne', hp.le]

private theorem seam_unit (param beta : ℝ) : ‖seamSample param beta‖ = 1 := by
  let point := direction (scaledSeam param beta)
  have total : ‖point‖ ≤ 1 := by
    unfold point direction
    by_cases hz : scaledSeam param beta = 0
    · simp [hz]
    · simp [norm_smul, hz]
  have bound := (PiLp.norm_apply_le (p := 2) point 2).trans total
  rw [Real.norm_eq_abs, abs_le] at bound
  have rad : 0 ≤ 1 - point 2 ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr bound.2) (by linarith [bound.1] : 0 ≤ 1+point 2)]
  change ‖(!₂[√(1 - point 2 ^ 2), 0, point 2, 0] : Vec 4)‖ = 1
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Real.sq_sqrt rad]

private theorem zero_of_fixed {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {vector : space} (fixed : -vector = vector) : vector = 0 := by
  have doubled : (2 : ℝ) • vector = 0 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, add_smul, one_smul]
    simpa only [fixed] using neg_add_cancel vector
  exact (smul_eq_zero.mp doubled).resolve_left (by norm_num)

theorem fixed_in_graph {dim : ℕ} (data : MovingData) (rows : BandRows) (hp : 0 < parameter dim)
    {height : Field ℝ} (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (point : Sphere (dim+5)) (fixed : sigma point = point) : point ∈ graphRange dim (roundSection data rows) height := by
  have eq := congrArg (fun other : Sphere (dim+5) => (coordinates dim other.val).snd) fixed
  change (coordinates dim (reflection dim point.val)).snd = _ at eq
  rw [Polar.coordinates_reflection] at eq
  let axis := (coordinates dim point.val).fst
  let back := (coordinates dim point.val).snd
  change -back = back at eq
  have hz : back = 0 := zero_of_fixed eq
  have sq := WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point.val)
  rw [(coordinates dim).norm_map, mem_sphere_zero_iff_norm.mp point.property] at sq
  change 1 ^ 2 = ‖axis‖ ^ 2 + ‖back‖ ^ 2 at sq
  rw [hz, norm_zero] at sq
  have unit : ‖axis‖ = 1 := by nlinarith [norm_nonneg axis]
  let place := fun sample : Vec 4 => act 1 1 (meridianPoint axis sample)
  have atZero : place axialSample = point.val := by
    rw [show place axialSample = meridianPoint axis axialSample from FoldedOrbitSymmetries.act_identity _]
    apply (coordinates dim).injective
    rw [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (1 : ℝ) • axis = axis
      rw [one_smul]
    · change WithLp.toLp 2 (frame !₂[0,0,0,0,0], (0:ℝ)) = back
      rw [hz, show (!₂[0,0,0,0,0] : Vec 5) = 0 by ext index; fin_cases index <;> rfl, map_zero]
      rfl
  have isom : Isometry place := Isometry.of_dist_eq fun first second =>
    FoldedOrbitChordTransfer.same_frame_placed 1 unit first second
  let curve := place ∘ seamSample (parameter dim)
  have here : curve 0 = point.val := by rw [show curve 0 = place (seamSample _ 0) from rfl, seam_binding hp, atZero]
  apply closure_subtype.mpr
  rw [← here]
  have hc : ContinuousAt curve 0 := isom.continuous.continuousAt.comp (seam_continuous hp)
  have base : (0 : ℝ) ∈ closure (Ioo 0 (Real.pi/2)) := by
    rw [closure_Ioo (by positivity : 0 < Real.pi/2).ne]
    exact ⟨le_rfl, by positivity⟩
  refine closure_mono ?_ (mem_closure_image hc base)
  rintro _ ⟨beta, inside, rfl⟩
  have onSphere : curve beta ∈ sphere (0 : Vec (dim+6)) 1 := mem_sphere_zero_iff_norm.mpr
    ((FoldedGraphTargets.target_norm 1 axis unit _).trans (seam_unit _ _))
  refine ⟨⟨curve beta,onSphere⟩, ⟨beta, inside, 0, ⟨by linarith [Real.pi_pos], by positivity⟩, axis, unit, 1, ?_⟩, rfl⟩
  rw [graph_seam data rows _ odd]
  rfl

end Cartan.FoldedEndpointBindingLimit
