import Cartan.Lib.PhysicalFoldedCoefficients

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalFoldedSectionJets

open PhysicalFoldedCoefficients
open FoldedSlice (rayVec normalVec inner4 norm4_sq rotate_inner rotate_norm)

def sectionRay (center : PhysicalCenter) (beta label : ℝ) :=
  rotateSection (rotAngle center beta label) (baseRay center beta label)

def sectionNormal (center : PhysicalCenter) (beta label : ℝ) :=
  rotateSection (rotAngle center beta label) (baseNormal center beta label)

theorem frame_pair (center : PhysicalCenter) (beta label : ℝ) : physicalFrame center beta label =
    (direction (sectionRay center beta label), direction (sectionNormal center beta label)) := by
  change (rotateSection (rotAngle center beta label) (direction (baseRay center beta label)),
    rotateSection (rotAngle center beta label) (direction (baseNormal center beta label))) = _
  simp only [sectionRay, sectionNormal, direction, rotate_norm, FoldedBindingFrame.rotate_smul]

theorem section_inner (center : PhysicalCenter) (beta label : ℝ) :
    ⟪sectionNormal center beta label, sectionRay center beta label⟫_ℝ = 0 := by
  rw [sectionNormal, sectionRay, rotate_inner]
  simp only [inner4, baseRay, baseNormal, rayVec, normalVec, Matrix.cons_val, WithLp.ofLp_toLp]
  linear_combination (Real.sin beta ^ 3 * Real.sin (3*label) *
    (-(heightAt center (Real.sin beta ^ 2)) * tangentAt center (Real.sin beta ^ 2) (Real.sin (3*label)^2) -
      slopeAt center (Real.sin beta ^ 2) (Real.sin (3*label)^2))) * Real.sin_sq_add_cos_sq beta

theorem ray_square (center : PhysicalCenter) (beta label : ℝ) :
    ‖sectionRay center beta label‖^2 = 1 + (Real.sin beta^3 * Real.sin (3*label) * heightAt center (Real.sin beta^2))^2 := by
  rw [sectionRay, rotate_norm, norm4_sq]
  simp [baseRay, rayVec, Real.sin_sq_add_cos_sq]

theorem normal_square (center : PhysicalCenter) (beta label : ℝ) :
    ‖sectionNormal center beta label‖^2 = (baseFactors center.baseStretch center.turnStretch center.base
      (Real.sin beta ^ 2) (Real.sin (3*label)^2)).2.1 := by
  rw [sectionNormal, rotate_norm]
  let radial := Real.sin beta^2
  let sine := Real.sin (3*label)
  let height := heightAt center radial
  let tangent := tangentAt center radial (sine^2)
  let slope := slopeAt center radial (sine^2)
  change ‖normalVec (Real.sin beta) (Real.cos beta) sine (Real.cos (3*label)) height tangent slope‖^2 =
    (1+radial^3*sine^2*height^2)*tangent^2 + radial^2*((1-radial)*sine^2*slope^2 + 9*(1-sine^2)*height^2)
  have cosine (arg : ℝ) : Real.cos arg ^ 2 = 1 - Real.sin arg ^ 2 := by linarith [Real.sin_sq_add_cos_sq arg]
  simp [norm4_sq, normalVec, mul_pow, cosine, radial, sine]
  ring

theorem turn_chain {center : PhysicalCenter} {rad ang : ℝ → ℝ} {radVel angVel time : ℝ}
    (valid : Valid center (rad time)) (dr : HasDerivAt rad radVel time) (da : HasDerivAt ang angVel time) :
    HasDerivAt (fun val => turning center (rad val) (ang val))
      (radVel * deriv (fun val => turning center val (ang time)) (rad time) +
        angVel * deriv (turning center (rad time)) (ang time)) time := by
  let field := Function.uncurry (turning center)
  let pos := (rad time, ang time)
  let grad := fderiv ℝ field pos
  have sm : ContDiffAt ℝ ∞ field pos := by
    have hn : ContDiffAt ℝ ∞ (native center.turnStretch) pos.1 :=
      contDiffAt_id.div (by unfold stretch; fun_prop) valid.2
    have hr (band : Fin 16) := row_smooth valid.1 (center.base.turn band)
    have hc := MovingSplineSpans.cheb_smooth
    unfold field Function.uncurry turning turnField
    fun_prop
  have hf : HasFDerivAt field grad pos := (sm.differentiableAt (by simp)).hasFDerivAt
  have left := hf.comp_hasDerivAt (f := fun val => (val, ang time)) (rad time)
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have right := hf.comp_hasDerivAt (f := fun val => (rad time, val)) (ang time)
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  change HasDerivAt (fun val => turning center val (ang time)) (grad (1,0)) _ at left
  change HasDerivAt (turning center (rad time)) (grad (0,1)) _ at right
  rw [left.deriv, right.deriv, ← smul_eq_mul, ← smul_eq_mul angVel,
    ← map_smul, ← map_smul, ← map_add]
  have eq : radVel • ((1:ℝ),(0:ℝ)) + angVel • ((0:ℝ),(1:ℝ)) = (radVel,angVel) := by simp
  rw [eq]
  exact hf.comp_hasDerivAt time (dr.prodMk da)

theorem angle_velocity {center : PhysicalCenter} {beta label : ℝ → ℝ} {bv lv time : ℝ}
    (valid : Valid center (Real.sin (beta time)^2)) (db : HasDerivAt beta bv time) (dl : HasDerivAt label lv time) :
    let radius := Real.sin (beta time)
    let axial := Real.cos (beta time)
    let sine := Real.sin (3*label time)
    let cosine := Real.cos (3*label time)
    let radial := radius^2
    let square := sine^2
    HasDerivAt (fun val => rotAngle center (beta val) (label val))
      (tangentAt center radial square * lv + 2*radius*axial*sine*cosine *
        deriv (fun val => turning center val square) radial * gain center radial square * bv) time := by
  dsimp only
  have ds := (dl.const_mul 3).sin
  have dc := (dl.const_mul 3).cos
  have dg := turn_chain (rad := fun val => Real.sin (beta val)^2) (ang := fun val => Real.sin (3*label val)^2)
    valid (db.sin.pow 2) (ds.pow 2)
  have derivative := dl.add (((ds.mul dc).mul dg).arctan)
  apply derivative.congr_deriv
  have trig : Real.cos (3*label time)^2 = 1 - Real.sin (3*label time)^2 := by linarith [Real.sin_sq_add_cos_sq (3*label time)]
  simp only [rotAngle, tangentAt, gain, Pi.mul_apply, Pi.pow_apply, one_div, mul_pow, trig, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  generalize Real.sin (3*label time) = sine at trig ⊢
  generalize Real.cos (3*label time) = cosine at trig ⊢
  ring_nf
  rw [trig]
  ring

theorem ray_velocity {center : PhysicalCenter} {beta label : ℝ → ℝ} {bv lv time : ℝ}
    (valid : Valid center (Real.sin (beta time)^2)) (db : HasDerivAt beta bv time) (dl : HasDerivAt label lv time) :
    ∃ velocity, HasDerivAt (fun val => sectionRay center (beta val) (label val)) velocity time ∧
      ⟪sectionNormal center (beta time) (label time), velocity⟫_ℝ = 0 := by
  let radius := Real.sin (beta time)
  let axial := Real.cos (beta time)
  let sine := Real.sin (3 * label time)
  let cosine := Real.cos (3 * label time)
  let height := heightAt center (radius^2)
  let tangent := tangentAt center (radius^2) (sine^2)
  let gainVal := gain center (radius^2) (sine^2)
  let heightPrime := deriv (heightAt center) (radius^2)
  let turnPrime := deriv (fun val => turning center val (sine^2)) (radius^2)
  let angle := rotAngle center (beta time) (label time)
  let av := tangent * lv + 2 * radius * axial * sine * cosine * turnPrime * gainVal * bv
  let hv := axial*radius^2*sine*(3*height+2*radius^2*heightPrime)*bv + 3*radius^3*cosine*height*lv
  let localVel : Vec 4 := !₂[axial*bv,radius*av,-radius*bv,hv]
  refine ⟨rotateSection angle localVel, ?_, ?_⟩
  · have da : HasDerivAt (fun val => rotAngle center (beta val) (label val)) av time := angle_velocity valid db dl
    have dh := ((row_smooth valid.1 center.base.height).differentiableAt (by simp)).hasDerivAt.comp time (db.sin.pow 2)
    have dheight := (((db.sin.pow 3).mul (dl.const_mul 3).sin).mul dh)
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt time
      (f := fun val => (sectionRay center (beta val) (label val)).ofLp)
    apply hasDerivAt_pi.mpr
    intro index
    fin_cases index
    · convert da.cos.mul db.sin using 1 <;> simp [sectionRay, rotateSection, baseRay, rayVec, localVel, radius, axial, angle, Pi.mul_def] <;> ring
    · convert da.sin.mul db.sin using 1 <;> simp [sectionRay, rotateSection, baseRay, rayVec, localVel, radius, axial, angle, Pi.mul_def] <;> ring
    · exact db.cos
    · convert dheight using 1 <;> simp [sectionRay, rotateSection, baseRay, rayVec, localVel, hv, heightPrime,
        height, radius, axial, sine, cosine, heightAt, Pi.mul_def, Pi.pow_def, Function.comp_def] <;> ring
  · change ⟪rotateSection angle _, rotateSection angle _⟫_ℝ = 0
    rw [rotate_inner]
    let slope := -(3*height+2*radius^2*heightPrime)*tangent + 6*radius^2*(1-sine^2)*turnPrime*height*gainVal
    change ⟪normalVec radius axial sine cosine height tangent slope, localVel⟫_ℝ = 0
    simp [inner4, normalVec, localVel, av, hv, slope]
    have hc : cosine^2 = 1-sine^2 := by dsimp [sine, cosine]; linarith [Real.sin_sq_add_cos_sq (3*label time)]
    ring_nf
    rw [hc]
    ring

end Cartan.PhysicalFoldedSectionJets
