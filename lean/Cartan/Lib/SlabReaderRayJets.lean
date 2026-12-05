import Cartan.Lib.SlabReaderPrincipalFrame

noncomputable section

open Set Filter Topology Real
open scoped InnerProductSpace

namespace Cartan.SlabReaderRayJets

open AngularCylinder PresentedSlabRayFrame CoreSlabOrbitCoordinates CoreSlabMeridianRates
open SlabPrincipalOrbitRates SlabPresentedOrbitEntries FoldedChamberHessianFiber FoldedSlabDistanceFrame
open SlabReaderPrincipalFrame

abbrev bend (points : Field (Vec 3)) (param time label angle : ℝ) (index : Fin 4) :=
  -(sin angle + (measureSlice points param time label).curv index * cos angle) /
    stretchAt points param time label angle index

abbrev mixed (points : Field (Vec 3)) (param time label angle : ℝ) :=
  -(dataAt points param time label).gradient / stretchAt points param time label angle 0

abbrev clockEntry (points : Field (Vec 3)) (param time label angle : ℝ) :=
  timeEntry points param time label - sin angle / stretchAt points param time label angle 0 *
    (dataAt points param time label).gradient ^ 2

theorem gradient_jet {field : Point 6 → ℝ} {pos velocity : Point 6} {curve : ℝ → Point 6}
    {speed : ℝ → ℝ} {normal : ℝ → Vec 6} {normalVelocity : Vec 6} {start : ℝ}
    (smooth : ContDiffAt ℝ 2 field pos) (jet : HasDerivAt curve velocity start) (base : curve start = pos)
    (germ : (fun arg => grad field (curve arg)) =ᶠ[𝓝 start] fun arg => (-speed arg,normal arg))
    (normalJet : HasDerivAt normal normalVelocity start) :
    fderiv ℝ (grad field) pos velocity = (-deriv speed start,normalVelocity) := by
  have path := (gradDifferentiableAt_of_contDiffTwo smooth).hasFDerivAt.comp_hasDerivAt_of_eq start jet base.symm
  have fstJet := (ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt start path
  have sndJet := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt start path
  have first : (fun arg => (grad field (curve arg)).1) =ᶠ[𝓝 start] -speed := germ.mono fun arg eqn => congrArg Prod.fst eqn
  have second : (fun arg => (grad field (curve arg)).2) =ᶠ[𝓝 start] normal := germ.mono fun arg eqn => congrArg Prod.snd eqn
  apply Prod.ext
  · exact fstJet.deriv.symm.trans (first.deriv_eq.trans (deriv.neg ..))
  · exact sndJet.unique (normalJet.congr_of_eventuallyEq second)

theorem normal_shift (points : Field (Vec 3)) (time label angle : ℝ) :
    FoldedContactGram.ray points time label angle = parallelSlice points time label (angle + π/2) := by
  simp only [FoldedContactGram.ray,parallelSlice,cos_add_pi_div_two,sin_add_pi_div_two]

theorem shifted_ray (points : Field (Vec 3)) (time label angle : ℝ) :
    FoldedContactGram.ray points time label (angle + π/2) = -parallelSlice points time label angle := by
  simp only [FoldedContactGram.ray,parallelSlice,cos_add_pi_div_two,sin_add_pi_div_two,neg_smul,neg_add]

theorem normal_angle_jet (points : Field (Vec 3)) (param time label angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => unitRay points time label arg rot) (-(site points param time label angle rot).2) angle := by
  have source := (((hasDerivAt_sin angle).neg.smul_const (points time label)).add
    ((hasDerivAt_cos angle).smul_const (sliceNormal points time label)))
  have mapped := (place rot).hasFDerivAt.comp_hasDerivAt angle source
  apply mapped.congr_deriv
  change (place rot) ((-cos angle) • _ + (-sin angle) • _) = -(place rot) (_ + _)
  rw [neg_smul,neg_smul,← neg_add,map_neg]

theorem normal_label_jet {points : Field (Vec 3)} {param time label : ℝ} (frame : FoldedContactGram.Frame points param time label)
    (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => unitRay points time arg angle rot)
      ((-(sin angle + (measureSlice points param time label).curv 0 * cos angle) *
        (measureSlice points param time label).length) • along points time label rot) label := by
  have jet := (place rot).hasFDerivAt.comp_hasDerivAt label (angular_derivative frame (angle + π/2))
  rw [map_smul] at jet
  simp only [unitRay,normal_shift points time _ angle]
  apply jet.congr_deriv
  congr 1
  simp only [stretchAt,cos_add_pi_div_two,sin_add_pi_div_two]; ring

variable {param : ℝ} {sectionMap : Field (Vec 4)} {distance : Point 6 → ℝ} {time label angle : ℝ}

theorem normal_column (reader : ReadsPositive param sectionMap distance) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (π/6)) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation) :
    let points := Folded.sectionSlice sectionMap
    let pos := site points param time label angle rot
    fderiv ℝ (grad distance) pos (0,unitRay points time label angle rot) = (0,-pos.2) := by
  let points := Folded.sectionSlice sectionMap
  have near := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have jet := gradient_jet (reader time radial label valid angle small rot).1 (angle_jet points param time label angle rot)
    rfl (near.mono fun arg ha => reader_gradient reader positive regular radial valid ha rot)
    (normal_angle_jet points param time label angle rot)
  simp only [deriv_const,neg_zero] at jet
  exact jet

theorem meridian_column (reader : ReadsPositive param sectionMap distance) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (π/6)) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (st : stretchAt (Folded.sectionSlice sectionMap) param time label angle 0 ≠ 0) :
    let points := Folded.sectionSlice sectionMap
    let pos := site points param time label angle rot
    let axis := along points time label rot
    fderiv ℝ (grad distance) pos (0,axis) = (mixed points param time label angle,bend points param time label angle 0 • axis) := by
  let points := Folded.sectionSlice sectionMap
  let frame := regular_frame regular param time valid
  let pos := site points param time label angle rot
  let axis := along points time label rot
  let width := (measureSlice points param time label).length
  let stretch := stretchAt points param time label angle 0
  let numerator := sin angle + (measureSlice points param time label).curv 0 * cos angle
  let speed := fun arg => (measureSlice points param time arg).speed
  have near : ∀ᶠ arg in 𝓝 label, arg ∈ Ioo (0:ℝ) (π/6) := isOpen_Ioo.mem_nhds valid
  have jet := gradient_jet (reader time radial label valid angle small rot).1 (label_jet frame angle rot) rfl
    (near.mono fun arg hz => reader_gradient reader positive regular radial hz small rot) (normal_label_jet frame angle rot)
  change fderiv ℝ (grad distance) pos ((width * stretch) • ((0,axis) : Point 6)) =
    (-deriv speed label,(-numerator * width) • axis) at jet
  rw [map_smul] at jet
  apply smul_right_injective (M := Point 6) (show width * stretch ≠ 0 from mul_ne_zero frame.positive.ne' st)
  change (width * stretch) • (fderiv ℝ (grad distance) pos (0,axis)) = (width * stretch) • (_, _ • axis)
  rw [jet]
  apply Prod.ext
  · change -(deriv speed label) = width * stretch * (-(deriv speed label / width) / stretch)
    have hw : width ≠ 0 := frame.positive.ne'
    have hs : stretch ≠ 0 := st
    field_simp [hw,hs]
  · change (-numerator * width) • axis = (width * stretch) • ((-numerator / stretch) • axis)
    rw [smul_smul]; congr 1; field_simp [show stretch ≠ 0 from st]

theorem orbit_column (reader : ReadsPositive param sectionMap distance) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (π/6)) (small : |angle| ≤ 1/2^23) (rot : FoldedBindingDisk.Rotation)
    (budget : (dataAt (Folded.sectionSlice sectionMap) param time label).WithinBudget) (pole : Fin 3) :
    let points := Folded.sectionSlice sectionMap
    let pos := site points param time label angle rot
    let axis := rotate rot (off pole)
    fderiv ℝ (grad distance) pos (0,axis) = (0,bend points param time label angle pole.succ • axis) := by
  let points := Folded.sectionSlice sectionMap
  let pos := site points param time label angle rot
  let axis := rotate rot (off pole)
  let scale := orbitScale pole (parallelSlice points time label angle)
  let nscale := orbitScale pole (FoldedContactGram.ray points time label angle)
  let turn := fun arg => rot * FoldedEndpointRotationArcs.rotation pole arg
  have inside : |angle| < 1/2^22 := small.trans_lt (by norm_num)
  have hn := placed_orbit_derivative rot pole (FoldedContactGram.ray points time label angle)
  have jet := gradient_jet (reader time radial label valid angle inside rot).1 (orbit_jet points param time label angle rot pole)
    (by rw [rotation_start]; rfl) (Eventually.of_forall fun arg => reader_gradient reader positive regular radial valid inside (turn arg)) hn
  change fderiv ℝ (grad distance) pos (scale • ((0,axis) : Point 6)) = (-deriv (fun _ => _) (0:ℝ), nscale • axis) at jet
  rw [deriv_const,neg_zero] at jet
  have gaps := (regular.2 time label valid).2.2
  have nz : scale ≠ 0 := scale_ne (distinct budget small gaps pole).ne'
  have ratio : nscale / scale = bend points param time label angle pole.succ :=
    parallel_scale_ratio pole (gaps pole).ne' (lt_of_lt_of_le (by norm_num) (half_stretch budget small pole.succ)).ne'
  rw [map_smul] at jet
  apply smul_right_injective (M := Point 6) nz
  change scale • (fderiv ℝ (grad distance) pos (0,axis)) = scale • ((0,bend points param time label angle pole.succ • axis) : Point 6)
  rw [jet,← ratio]
  simp only [Prod.smul_mk,smul_zero,smul_smul,show scale * (nscale / scale) = nscale by field_simp]

end Cartan.SlabReaderRayJets
