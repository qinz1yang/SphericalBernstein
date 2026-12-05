import Cartan.Spec.cartan_binding_signed_disk_parametrization
import Cartan.Lib.FoldedBindingSection
import Cartan.Lib.PolarSectionReordering
import Cartan.Lib.FoldedBindingBaseRegularity

noncomputable section

open Set (Ioo)
open Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open BindingDiagonalTrace Folded FoldedBindingFrame

private def radial (point : Vec 2) : ℝ := point 0 ^ 2 + point 1 ^ 2

private def cubic (point : Vec 2) : ℝ := 3 * point 0 ^ 2 * point 1 - point 1 ^ 3

private def quadratic (point : Vec 2) : Vec 2 :=
  !₂[2 * point 0 * point 1, point 0 ^ 2 - point 1 ^ 2]

private def invariants (point : Vec 2) : ℝ × ℝ := (radial point, cubic point)

private def assemble (point : Vec 2) (coeff : Vec 4) : Vec 4 :=
  let matrix := coeff 0 • point + coeff 1 • quadratic point
  !₂[matrix 0, matrix 1, √(1 - radial point) * coeff 2, coeff 3]

private theorem radial_norm (point : Vec 2) : radial point = ‖point‖ ^ 2 := by
  simp [radial, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem cubic_bound (point : Vec 2) : cubic point ^ 2 ≤ radial point ^ 3 := by
  have hn := sq_nonneg (point 0 ^ 3 - 3 * point 0 * point 1 ^ 2)
  unfold cubic radial
  nlinarith only [hn]

private theorem invariants_source (beta label : ℝ) :
    invariants (sourcePair beta label) = parameters beta label := by
  apply Prod.ext
  · simp [invariants, sourcePair, parameters, radial]
    linear_combination Real.sin beta ^ 2 * Real.sin_sq_add_cos_sq label
  · simp [invariants, sourcePair, parameters, cubic, Real.sin_three_mul]
    linear_combination 3 * Real.sin beta ^ 3 * Real.sin label * Real.sin_sq_add_cos_sq label

private theorem assemble_source (beta label : ℝ) (coeff : Vec 4) (axial : 0 ≤ Real.cos beta) :
    assemble (sourcePair beta label) coeff = meridian beta label coeff := by
  have hs := congrArg Prod.fst (invariants_source beta label)
  change radial (sourcePair beta label) = Real.sin beta ^ 2 at hs
  have hax : √(1 - Real.sin beta ^ 2) = Real.cos beta := by
    rw [show 1 - Real.sin beta ^ 2 = Real.cos beta ^ 2 by linarith [Real.sin_sq_add_cos_sq beta],
      Real.sqrt_sq axial]
  have hfirst : Real.cos label * Real.sin (3 * label) - Real.sin label * Real.cos (3 * label) =
      2 * Real.cos label * Real.sin label := by
    have hh := Real.sin_sub (3 * label) label
    rw [show 3 * label - label = 2 * label by ring, Real.sin_two_mul] at hh
    linarith only [hh]
  have hsecond : Real.sin label * Real.sin (3 * label) + Real.cos label * Real.cos (3 * label) =
      Real.cos label ^ 2 - Real.sin label ^ 2 := by
    have hh := Real.cos_sub (3 * label) label
    rw [show 3 * label - label = 2 * label by ring, Real.cos_two_mul] at hh
    nlinarith only [hh, Real.sin_sq_add_cos_sq label]
  ext index
  fin_cases index
  · simp [assemble, quadratic, sourcePair, meridian, rotateSection]
    linear_combination -(Real.sin beta ^ 2 * coeff 1) * hfirst
  · simp [assemble, quadratic, sourcePair, meridian, rotateSection]
    linear_combination -(Real.sin beta ^ 2 * coeff 1) * hsecond
  · change √(1 - radial (sourcePair beta label)) * coeff 2 = Real.cos beta * coeff 2
    rw [hs, hax]
  · rfl

private theorem assemble_norm (point : Vec 2) (coeff : Vec 4) (inside : radial point ≤ 1) :
    ‖assemble point coeff‖ ^ 2 = normSq (invariants point) coeff := by
  rw [FoldedSlice.norm4_sq]
  simp [assemble, normSq, invariants, cubic, quadratic]
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr inside)]
  unfold radial
  ring

private def eigen (point : Vec 2) : Fin 3 → ℝ := Polar.eigenvalues !₂[point 0, point 1, 0, 0]

private theorem eigen_permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) :
    eigen (permute perm point) = eigen point ∘ perm := by
  simpa only [eigen, permute, planePart, Polar.eigenvalues, Matrix.cons_val, WithLp.ofLp_toLp] using
    Polar.eigenvalues_reorder (!₂[point 0, point 1, 0, 0] : Vec 4) perm 1

private theorem eigen_injective : Function.Injective eigen := by
  intro left right equal
  have first := congrFun equal 0
  have second := congrFun equal 1
  simp [eigen, Polar.eigenvalues] at first second
  have hx : left 0 / √2 = right 0 / √2 := by linarith
  have hy : left 1 / √6 = right 1 / √6 := by linarith
  ext index
  fin_cases index
  · exact (div_left_inj' (by positivity : (√2 : ℝ) ≠ 0)).mp hx
  · exact (div_left_inj' (by positivity : (√6 : ℝ) ≠ 0)).mp hy

private theorem eigen_radial (point : Vec 2) : ∑ index, eigen point index ^ 2 = radial point := by
  simp [eigen, Polar.eigenvalues, Fin.sum_univ_three, radial]
  field_simp
  ring_nf
  norm_num
  ring

private theorem eigen_cubic (point : Vec 2) : 3 * √6 * (∏ index, eigen point index) = cubic point := by
  simp [eigen, Polar.eigenvalues, Fin.prod_univ_three, cubic]
  field_simp
  ring_nf
  norm_num
  ring

private theorem invariants_permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) :
    invariants (permute perm point) = invariants point := by
  apply Prod.ext
  · change radial (permute perm point) = radial point
    rw [← eigen_radial, ← eigen_radial, eigen_permute]
    exact Equiv.sum_comp perm (fun index => eigen point index ^ 2)
  · change cubic (permute perm point) = cubic point
    rw [← eigen_cubic, ← eigen_cubic, eigen_permute]
    congr 1
    exact Equiv.prod_comp perm (eigen point)

private theorem eigen_quadratic (point : Vec 2) (index : Fin 3) :
    eigen (quadratic point) index = √6 * (eigen point index ^ 2 - radial point / 3) := by
  fin_cases index <;> simp [eigen, Polar.eigenvalues, quadratic, radial] <;> field_simp <;>
    ring_nf <;> norm_num <;> ring

private theorem eigen_matrix (point : Vec 2) (coeff : Vec 4) (index : Fin 3) :
    eigen (coeff 0 • point + coeff 1 • quadratic point) index =
      coeff 0 * eigen point index + coeff 1 * eigen (quadratic point) index := by
  fin_cases index <;> simp [eigen, Polar.eigenvalues] <;> ring

private theorem assemble_permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) (coeff : Vec 4) :
    assemble (permute perm point) coeff = Polar.reorder (assemble point coeff) perm 1 := by
  have hr := congrArg Prod.fst (invariants_permute perm point)
  change radial (permute perm point) = radial point at hr
  have hm : coeff 0 • permute perm point + coeff 1 • quadratic (permute perm point) =
      permute perm (coeff 0 • point + coeff 1 • quadratic point) := by
    apply eigen_injective
    funext index
    rw [eigen_matrix, eigen_quadratic, eigen_permute perm point,
      eigen_permute perm (coeff 0 • point + coeff 1 • quadratic point)]
    simp only [Function.comp_apply, eigen_matrix, eigen_quadratic, hr]
  ext index
  fin_cases index
  · exact congrArg (fun pair : Vec 2 => pair 0) hm
  · exact congrArg (fun pair : Vec 2 => pair 1) hm
  · change √(1 - radial (permute perm point)) * coeff 2 = 1 * (√(1 - radial point) * coeff 2)
    rw [hr, one_mul]
  · rfl

private theorem invariants_smooth : ContDiff ℝ ∞ invariants := by
  unfold invariants radial cubic
  fun_prop

private theorem quadratic_smooth : ContDiff ℝ ∞ quadratic := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index <;> simp [quadratic] <;> fun_prop

private theorem invariants_zero : invariants 0 = (0, 0) := by simp [invariants, radial, cubic]

private theorem assemble_unit (point : Vec 2) (coeff : Vec 4) (inside : radial point ≤ 1) :
    assemble point (unit (invariants point) coeff) = direction (assemble point coeff) := by
  rw [direction, ← Real.sqrt_sq (norm_nonneg (assemble point coeff)), assemble_norm _ _ inside]
  ext index
  fin_cases index <;> simp [assemble, unit] <;> ring

private theorem normSq_regular {field : Vec 2 → Vec 4} {point : Vec 2}
    (smooth : ContDiffAt ℝ ∞ field point) :
    ContDiffAt ℝ ∞ (fun pos => normSq (invariants pos) (field pos)) point := by
  have coords := (contDiffAt_piLp 2).mp smooth
  unfold normSq invariants radial cubic
  fun_prop

private theorem unit_regular {field : Vec 2 → Vec 4} {point : Vec 2}
    (smooth : ContDiffAt ℝ ∞ field point) (positive : 0 < normSq (invariants point) (field point)) :
    ContDiffAt ℝ ∞ (fun pos => unit (invariants pos) (field pos)) point := by
  have square := normSq_regular smooth
  unfold unit
  exact ((square.sqrt positive.ne').inv (Real.sqrt_pos.mpr positive).ne').smul smooth

open FoldedBindingTurn FoldedSlice in
private theorem frame_regular (base : FoldedBase) (point : Vec 2) :
    ContDiffAt ℝ ∞ (ray base ∘ invariants) point ∧ ContDiffAt ℝ ∞ (normal base ∘ invariants) point := by
  let pos := invariants point
  have nonneg : 0 ≤ pos.1 := by dsimp [pos, invariants, radial]; positivity
  have bound : pos.2 ^ 2 ≤ pos.1 ^ 3 := cubic_bound point
  have nonnegSq : 0 ≤ (squarePos pos).1 := nonneg
  have smoothSq : ContDiff ℝ ∞ squarePos := by unfold squarePos; fun_prop
  have fac := factor_smooth base (squarePos pos) nonnegSq
  have derivative := fac.fderiv_right (m := ∞) (by simp)
  have partR : ContDiffAt ℝ ∞ (partialR base) (squarePos pos) := derivative.clm_apply contDiffAt_const
  have partQ : ContDiffAt ℝ ∞ (partialQ base) (squarePos pos) := derivative.clm_apply contDiffAt_const
  have height : ContDiffAt ℝ ∞ (heightAt base) pos.1 :=
    FoldedBindingBaseRegularity.row_at base.height contDiffAt_id nonneg
  have heightDeriv : ContDiffAt ℝ ∞ (deriv (heightAt base)) pos.1 :=
    (height.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have gainPos : 0 < 1 + (squarePos pos).2 * ((squarePos pos).1 ^ 3 - (squarePos pos).2) *
      factor base (squarePos pos) ^ 2 := by
    have hs : 0 ≤ (squarePos pos).2 := sq_nonneg _
    have hd : 0 ≤ (squarePos pos).1 ^ 3 - (squarePos pos).2 := sub_nonneg.mpr bound
    positivity
  have gain : ContDiffAt ℝ ∞ (gainExt base) (squarePos pos) := by
    unfold gainExt
    fun_prop (disch := exact gainPos.ne')
  have tangent : ContDiffAt ℝ ∞ (tangentExt base) (squarePos pos) := by
    unfold tangentExt
    fun_prop
  have corr : ContDiffAt ℝ ∞ (slopeFactor base) (squarePos pos) := by
    have coord : (squarePos pos).1 = pos.1 := rfl
    rw [← coord] at height heightDeriv
    unfold slopeFactor
    fun_prop
  have amp : ContDiffAt ℝ ∞ (cosTurn base) pos := by
    have num : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ =>
        1 + arg.2 ^ 2 * (arg.1 ^ 3 - arg.2 ^ 2) * factor base (squarePos arg) ^ 2) pos := by
      fun_prop
    exact (num.sqrt gainPos.ne').inv (Real.sqrt_pos.mpr gainPos).ne'
  have rayReg : ContDiffAt ℝ ∞ (ray base) pos := by
    unfold ray
    apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  have normalReg : ContDiffAt ℝ ∞ (normal base) pos := by
    unfold normal
    apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  exact ⟨rayReg.comp point invariants_smooth.contDiffAt, normalReg.comp point invariants_smooth.contDiffAt⟩

private theorem frame_origin (base : FoldedBase) :
    ray base (0, 0) = !₂[1, 0, 1, 0] ∧
      normal base (0, 0) = !₂[0, -3 * FoldedSlice.heightAt base 0, 0, 1] := by
  simp [ray, normal, cosTurn, FoldedBindingTurn.tangentExt, squarePos]

private def raw (base : FoldedBase) (param : ℝ) (angle : Vec 2 → ℝ) (point : Vec 2) : Vec 4 :=
  FoldedBindingSection.dilate param
    (Real.cos (angle point) • unit (invariants point) (ray base (invariants point)) +
      Real.sin (angle point) • unit (invariants point) (normal base (invariants point)))

private theorem raw_origin (base : FoldedBase) (param : ℝ) {angle : Vec 2 → ℝ} (zero : angle 0 = 0) :
    raw base param angle 0 = !₂[1, 0, (√param)⁻¹, 0] := by
  simp [raw, FoldedBindingSection.dilate, zero, invariants_zero, (frame_origin base).1, unit, normSq]

private theorem raw_regular (base : FoldedBase) (param : ℝ) {angle : Vec 2 → ℝ} {point : Vec 2}
    (smooth : ContDiffAt ℝ ∞ angle point)
    (rayPos : 0 < normSq (invariants point) (ray base (invariants point)))
    (normalPos : 0 < normSq (invariants point) (normal base (invariants point))) :
    ContDiffAt ℝ ∞ (raw base param angle) point := by
  have rayReg := unit_regular (frame_regular base point).1 rayPos
  have normalReg := unit_regular (frame_regular base point).2 normalPos
  have combined := (smooth.cos.smul rayReg).add (smooth.sin.smul normalReg)
  have coords := (contDiffAt_piLp 2).mp combined
  unfold raw FoldedBindingSection.dilate
  apply MovingFoldedFrameSmooth.vec4 <;> fun_prop

private def coefficients (base : FoldedBase) (param : ℝ) (angle : Vec 2 → ℝ) (point : Vec 2) : Vec 4 :=
  unit (invariants point) (raw base param angle point)

private theorem coefficients_origin (base : FoldedBase) {param : ℝ} (positive : 0 < param)
    {angle : Vec 2 → ℝ} (zero : angle 0 = 0) : coefficients base param angle 0 = !₂[√param, 0, 1, 0] := by
  have hs := Real.sqrt_pos.mpr positive
  ext index
  fin_cases index <;>
    simp [coefficients, raw_origin _ _ zero, invariants_zero, unit, normSq, hs.ne']

private theorem chart_derivative {coeff : Vec 2 → Vec 4} (regular : ContDiffAt ℝ ∞ coeff 0)
    {scale : ℝ} (center : coeff 0 = !₂[scale, 0, 1, 0]) :
    fderiv ℝ (planePart ∘ fun point => assemble point (coeff point)) 0 =
      scale • ContinuousLinearMap.id ℝ (Vec 2) := by
  have coordinates := (contDiffAt_piLp 2).mp regular
  have first := ((coordinates 0).differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id (0 : Vec 2))
  have second := ((coordinates 1).differentiableAt (by simp)).hasFDerivAt.smul
    ((quadratic_smooth.differentiable (by simp) (0 : Vec 2)).hasFDerivAt)
  have frame : (planePart ∘ fun point => assemble point (coeff point)) =
      fun point => (coeff point) 0 • point + (coeff point) 1 • quadratic point := by
    funext point
    ext index
    fin_cases index <;> rfl
  rw [frame]
  change fderiv ℝ (((fun point => (coeff point) 0) • id) + ((fun point => (coeff point) 1) • quadratic)) 0 = _
  rw [(first.add second).fderiv]
  ext point index
  fin_cases index <;> simp [center, quadratic]

private def flipCoeff (sign : ℝ) (coeff : Vec 4) : Vec 4 :=
  !₂[sign * coeff 0, -sign * coeff 1, sign * coeff 2, -sign * coeff 3]

private theorem invariants_neg (point : Vec 2) :
    invariants (-point) = ((invariants point).1, -(invariants point).2) := by
  apply Prod.ext
  · simp [invariants, radial]
  · simp [invariants, cubic]; ring

private theorem frame_flip (base : FoldedBase) (pos : ℝ × ℝ) :
    ray base (pos.1, -pos.2) = flipCoeff 1 (ray base pos) ∧
    normal base (pos.1, -pos.2) = flipCoeff (-1) (normal base pos) := by
  constructor <;> ext index <;> fin_cases index <;>
    simp [flipCoeff, ray, normal, cosTurn, squarePos]

private theorem unit_flip (pos : ℝ × ℝ) (coeff : Vec 4) (sign : ℝ) (signSq : sign ^ 2 = 1) :
    unit (pos.1, -pos.2) (flipCoeff sign coeff) = flipCoeff sign (unit pos coeff) := by
  have hs : normSq (pos.1, -pos.2) (flipCoeff sign coeff) = normSq pos coeff := by
    simp only [normSq, flipCoeff, Matrix.cons_val, WithLp.ofLp_toLp]
    linear_combination (pos.1 * coeff 0 ^ 2 + 2 * pos.2 * coeff 0 * coeff 1 + pos.1 ^ 2 * coeff 1 ^ 2 +
      (1 - pos.1) * coeff 2 ^ 2 + coeff 3 ^ 2) * signSq
  unfold unit
  rw [hs]
  ext index
  fin_cases index <;> simp [flipCoeff] <;> ring

private theorem raw_flip (base : FoldedBase) (param : ℝ) {angle : Vec 2 → ℝ} {point : Vec 2}
    (odd : angle (-point) = -angle point) : raw base param angle (-point) = flipCoeff 1 (raw base param angle point) := by
  simp only [raw, invariants_neg, odd, Real.cos_neg, Real.sin_neg, (frame_flip base _).1, (frame_flip base _).2,
    unit_flip _ _ _ (by norm_num : (1 : ℝ) ^ 2 = 1), unit_flip _ _ _ (by norm_num : (-1 : ℝ) ^ 2 = 1)]
  ext index
  fin_cases index <;> simp [FoldedBindingSection.dilate, flipCoeff] <;> ring

private theorem chart_flip (point : Vec 2) (coeff : Vec 4) :
    assemble (-point) (flipCoeff 1 coeff) =
      !₂[-(assemble point coeff) 0, -(assemble point coeff) 1, (assemble point coeff) 2, -(assemble point coeff) 3] := by
  have hr := congrArg Prod.fst (invariants_neg point)
  change radial (-point) = radial point at hr
  ext index
  fin_cases index
  · simp [assemble, flipCoeff, quadratic]; ring
  · simp [assemble, flipCoeff, quadratic]; ring
  · change √(1 - radial (-point)) * (1 * coeff 2) = √(1 - radial point) * coeff 2
    rw [hr, one_mul]
  · simp [assemble, flipCoeff]

private theorem meridian_dilate (beta label param : ℝ) (coeff : Vec 4) :
    meridian beta label (FoldedBindingSection.dilate param coeff) =
    FoldedBindingSection.dilate param (meridian beta label coeff) := by
  ext index
  fin_cases index
  · rfl
  · rfl
  · simp [meridian, FoldedBindingSection.dilate, rotateSection]; ring
  · rfl

private theorem chart_sample (data : MovingData) (rows : BandRows) (param : ℝ) (angle : Vec 2 → ℝ)
    (beta label : ℝ) (axial : 0 ≤ Real.cos beta)
    (agrees : rowAngle data rows beta label = angle (sourcePair beta label)) :
    assemble (sourcePair beta label) (coefficients data.base param angle (sourcePair beta label)) =
      dilatedSection param (roundSection data rows) beta label := by
  have rotateUnit (turn : ℝ) (vector : Vec 4) :
      direction (rotateSection turn vector) = rotateSection turn (direction vector) := by
    rw [direction, FoldedSlice.rotate_norm, direction, rotate_smul]
  rw [assemble_source _ _ _ axial, coefficients, invariants_source, meridian_unit, raw, invariants_source,
    meridian_dilate, meridian_add, meridian_smul, meridian_smul, meridian_unit, meridian_unit, ray_eq,
    normal_eq, rotateUnit, rotateUnit, ← agrees]
  simp only [dilatedSection, FoldedBindingSection.dilate, roundSection, FoldedSlice.frame_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem cartan_binding_signed_disk_parametrization : Cartan.Spec.cartan_binding_signed_disk_parametrization := by
  intro data rows param positive radius radiusPos angle signed _ angleAgrees
  let coeff := coefficients data.base param angle
  let chart := fun point => assemble point (coeff point)
  have centerMem : (0 : Vec 2) ∈ Metric.ball 0 radius := Metric.mem_ball_self radiusPos
  have odd := (signed.2 0 (by simpa using radiusPos)).2
  have angleZero : angle 0 = 0 := by
    have eqn : angle 0 = -angle 0 := by simpa using odd
    linarith only [eqn]
  have angleRegular {point : Vec 2} (inside : point ∈ Metric.ball 0 radius) : ContDiffAt ℝ ∞ angle point :=
    signed.1.contDiffAt (Metric.isOpen_ball.mem_nhds inside)
  have origin := coefficients_origin data.base positive angleZero
  have rayZero : 0 < normSq (invariants (0 : Vec 2)) (ray data.base (invariants 0)) := by
    norm_num [invariants_zero, (frame_origin data.base).1, normSq]
  have normalZero : 0 < normSq (invariants (0 : Vec 2)) (normal data.base (invariants 0)) := by
    norm_num [invariants_zero, (frame_origin data.base).2, normSq]
  have rawZero : 0 < normSq (invariants (0 : Vec 2)) (raw data.base param angle 0) := by
    simp [invariants_zero, raw_origin _ _ angleZero, normSq]
    positivity
  have rayNear := continuousAt_const.eventually_lt (normSq_regular (frame_regular data.base 0).1).continuousAt rayZero
  have normalNear := continuousAt_const.eventually_lt (normSq_regular (frame_regular data.base 0).2).continuousAt normalZero
  have rawNear := continuousAt_const.eventually_lt
    (normSq_regular (raw_regular data.base param (angleRegular centerMem) rayZero normalZero)).continuousAt rawZero
  have radialSmooth : ContDiff ℝ ∞ radial := by unfold radial; fun_prop
  have radialNear : ∀ᶠ point : Vec 2 in 𝓝 0, radial point < 1 :=
    radialSmooth.continuous.continuousAt.eventually_lt continuousAt_const (by simp [radial])
  have near : ∀ᶠ point : Vec 2 in 𝓝 0, point ∈ Metric.ball 0 radius ∧ radial point < 1 ∧
      0 < normSq (invariants point) (ray data.base (invariants point)) ∧
      0 < normSq (invariants point) (normal data.base (invariants point)) ∧
      0 < normSq (invariants point) (raw data.base param angle point) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds centerMem, radialNear, rayNear, normalNear, rawNear] with point
      angleInside radialInside rayPos normalPos rawPos
    exact ⟨angleInside, radialInside, rayPos, normalPos, rawPos⟩
  obtain ⟨diskRadius, diskPos, diskInside⟩ := Metric.eventually_nhds_iff_ball.mp near
  refine ⟨chart, ?_, chart_derivative (unit_regular
    (raw_regular data.base param (angleRegular centerMem) rayZero normalZero) rawZero) origin,
    ⟨diskRadius, diskPos, ?_, ?_⟩, ?_⟩
  · simp [chart, coeff, origin, assemble, quadratic, radial]
  · intro point inside
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨angleInside, radialInside, rayPos, normalPos, rawPos⟩ := diskInside point inside
    have regular : ContDiffAt ℝ ∞ coeff point :=
      unit_regular (raw_regular data.base param (angleRegular angleInside) rayPos normalPos) rawPos
    have coords := (contDiffAt_piLp 2).mp regular
    have axial := (contDiffAt_const.sub (radialSmooth.contDiffAt (x := point))).sqrt (sub_pos.mpr radialInside).ne'
    unfold chart assemble
    apply MovingFoldedFrameSmooth.vec4
    · exact ((coords 0).mul (by fun_prop)).add ((coords 1).mul ((contDiffAt_piLp 2).mp quadratic_smooth.contDiffAt 0))
    · exact ((coords 0).mul (by fun_prop)).add ((coords 1).mul ((contDiffAt_piLp 2).mp quadratic_smooth.contDiffAt 1))
    · exact axial.mul (coords 2)
    · exact coords 3
  · intro point inside
    obtain ⟨angleInside, radialInside, _, _, rawPos⟩ := diskInside point (by simpa [Metric.mem_ball, dist_zero_right] using inside)
    have sym := signed.2 point (by simpa [Metric.mem_ball, dist_zero_right] using angleInside)
    refine ⟨?_, ?_, ?_⟩
    · change ‖assemble point (unit (invariants point) (raw data.base param angle point))‖ = 1
      rw [assemble_unit _ _ radialInside.le, direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀]
      intro zeroNorm
      have h := assemble_norm point (raw data.base param angle point) radialInside.le
      rw [zeroNorm, zero_pow (by decide : 2 ≠ 0)] at h
      exact rawPos.ne' h.symm
    · intro perm
      have coeffEq : coeff (permute perm point) = coeff point := by
        simp only [coeff, coefficients, raw, invariants_permute, sym.1 perm]
      change assemble (permute perm point) (coeff (permute perm point)) = Polar.reorder (assemble point (coeff point)) perm 1
      rw [coeffEq, assemble_permute]
    · have coeffEq : coeff (-point) = flipCoeff 1 (coeff point) := by
        change unit (invariants (-point)) (raw data.base param angle (-point)) = _
        rw [raw_flip _ _ sym.2, invariants_neg, unit_flip _ _ _ (by norm_num)]
        rfl
      change assemble (-point) (coeff (-point)) = _
      rw [coeffEq]
      exact chart_flip point (coeff point)
  · obtain ⟨cap, capPos, capAgrees⟩ := angleAgrees
    refine ⟨min cap (Real.pi / 2), lt_min capPos (by positivity), ?_⟩
    intro beta betaInside label labelInside
    have betaSmall := lt_of_lt_of_le betaInside.2 (min_le_right cap (Real.pi / 2))
    have betaCap : beta ∈ Ioo 0 cap := ⟨betaInside.1, lt_of_lt_of_le betaInside.2 (min_le_left _ _)⟩
    have axial := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, betaInside.1], betaSmall.le⟩
    exact (chart_sample data rows param angle beta label axial (capAgrees beta betaCap label labelInside)).symm

end Cartan.Proof
