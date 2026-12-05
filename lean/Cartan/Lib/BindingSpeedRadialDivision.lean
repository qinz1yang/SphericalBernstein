import Cartan.Lib.SmoothIntegralWallDivision
import Cartan.Lib.BindingSolutionNormalSecants
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.RoundExtension

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.BindingSpeedRadialDivision

open Folded SharpContinuation Round FoldedGateNormalChart BindingSolutionNormalSecants

theorem radial_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {field : E → ℝ}
    (smooth : ContDiff ℝ 2 field) (base : E) :
    ∃ quotient : ℝ × E → ℝ, ContDiff ℝ 1 quotient ∧ ∀ radius vector,
      field (base + radius • vector) - field base = radius * quotient (radius,vector) := by
  let path := fun (arg : ℝ × E) (time : ℝ) => base + (time * arg.1) • arg.2
  let integrand := fun arg : (ℝ × E) × ℝ => fderiv ℝ field (path arg.1 arg.2) arg.1.2
  have pathReg : ContDiff ℝ 1 (fun arg : (ℝ × E) × ℝ => path arg.1 arg.2) := by dsimp [path]; fun_prop
  have intReg : ContDiff ℝ 1 integrand :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).comp pathReg).clm_apply (contDiff_snd.comp contDiff_fst)
  refine ⟨fun arg => ∫ time in Icc (0:ℝ) 1, integrand (arg,time), ?_, ?_⟩
  · rw [← contDiffOn_univ]
    exact Polar.contDiffOn_integral_of_isCompact (1 : ℕ∞) isCompact_Icc volume isOpen_univ isOpen_univ
      (subset_univ _) intReg.contDiffOn
  · intro radius vector
    let arg := (radius,vector)
    have line (time : ℝ) : HasDerivAt (path arg) (radius • vector) time := by
      simpa only [path, arg, id_eq, one_mul] using (((hasDerivAt_id time).mul_const radius).smul_const vector).const_add base
    have derivation (time : ℝ) : HasDerivAt (fun time => field (path arg time)) (radius * integrand (arg,time)) time := by
      simpa [integrand, comp_def, arg] using! ((smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt time (line time))
    have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun time _ => derivation time)
      ((continuous_const.mul (intReg.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_const_mul] at integral
    simpa [path, arg] using integral.symm

theorem pole_facts {dim : ℕ} {data : MovingData} {rows : BandRows} {force time map height}
    (hp : 0 < parameter dim) (sol : Solution dim (roundSection data rows) force time map height)
    {axis : Vec dim} (unit : ‖axis‖ = 1) :
    pole axis ∈ inSpace (range map) ∧ reflection dim (pole axis) = pole axis := by
  have normPole : ‖pole axis‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← (coordinates dim).norm_map, pole_blocks, WithLp.prod_norm_sq_eq_of_L2]
    change ‖axis‖ ^ 2 + ‖(0 : WithLp 2 (traceFree × ℝ))‖ ^ 2 = 1 ^ 2
    simp [unit]
  have fixed : reflection dim (pole axis) = pole axis := by
    apply (coordinates dim).injective
    rw [Polar.coordinates_reflection,pole_blocks]; simp
  let point : Sphere (dim+5) := ⟨pole axis, mem_sphere_zero_iff_norm.mpr normPole⟩
  have fixedPoint : sigma point = point := Subtype.ext fixed
  exact ⟨⟨point, sol.image ▸ FoldedEndpointBindingLimit.fixed_in_graph data rows hp sol.odd point fixedPoint, rfl⟩,fixed⟩

theorem pole_pairing {dim : ℕ} {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    (signed : SignedHypersurface dim surface normal) {axis : Vec dim} (member : pole axis ∈ inSpace surface)
    (fixed : reflection dim (pole axis) = pole axis) :
    ∃ coefficient : ℝ, coefficient ≠ 0 ∧ ∀ vector, ⟪vector,normal (pole axis)⟫_ℝ = scalar dim vector * coefficient := by
  let value := normal (pole axis)
  have reflected := signed.reflected _ member
  rw [fixed] at reflected
  have front : (coordinates dim value).fst = 0 := by
    have eqn := congrArg (fun vec : Vec (dim+6) => (coordinates dim vec).fst) reflected
    rw [map_neg,Polar.coordinates_reflection] at eqn
    change (coordinates dim value).fst = -(coordinates dim value).fst at eqn
    ext idx
    have entry := congrArg (fun vec : Vec dim => vec idx) eqn
    change (coordinates dim value).fst idx = -(coordinates dim value).fst idx at entry
    change (coordinates dim value).fst idx = 0
    linarith only [entry]
  have middle : (coordinates dim value).snd.fst = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    have eqn := signed.rotated rotation 1 _ member
    rw [pole_rotate] at eqn
    left
    have result := congrArg (fun vec : Vec (dim+6) => (coordinates dim vec).snd.fst.val) eqn.symm
    change ((coordinates dim (act rotation 1 value)).snd.fst).val = _ at result
    rw [Polar.coordinates_act] at result
    exact result
  have read (vec : Vec (dim+6)) : ⟪vec,value⟫_ℝ = scalar dim vec * scalar dim value :=
    (real_inner_comm ..).trans (Proof.NormalEquator.inner_scalar value vec front middle)
  refine ⟨scalar dim value, ?_, read⟩
  intro vanish
  obtain ⟨patch,valid⟩ := signed.closed.2.2 _ member
  have eqn := read value
  rw [real_inner_self_eq_norm_sq,show ‖value‖ = 1 from (signed.unit.2 _ _ valid).1,vanish] at eqn
  norm_num at eqn

theorem speed_factor {dim : ℕ} {surface : Set (Sphere (dim+5))} (closed : ClosedSurface (dim+4) surface)
    {axis : Vec dim} (member : pole axis ∈ inSpace surface) (fixed : reflection dim (pole axis) = pole axis)
    {speed : Vec (dim+6) → ℝ} (regular : SmoothAlong (dim+4) (inSpace surface) speed)
    (signed : SignedOn dim surface speed) :
    ∃ quotient : ℝ × Vec (dim+6) → ℝ, ContDiff ℝ 1 quotient ∧ ∀ radius vector,
      pole axis + radius • vector ∈ inSpace surface → speed (pole axis + radius • vector) = radius * quotient (radius,vector) := by
  obtain ⟨extend,smooth,_,agrees⟩ := RoundVar.exists_global_extension (closed.2.1.image continuous_subtype_val)
    closed.2.2 (k := 2) (by decide) regular
  obtain ⟨quotient,reg,eqn⟩ := radial_factor (by exact_mod_cast smooth) (pole axis)
  have zero := signed.2 _ member
  rw [fixed] at zero
  have vanish : extend (pole axis) = 0 := (agrees _ member).trans (by linarith only [zero])
  refine ⟨quotient,reg,fun radius vector hit => ?_⟩
  simpa only [agrees _ hit,vanish,sub_zero] using eqn radius vector

end Cartan.BindingSpeedRadialDivision
