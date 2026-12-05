import Cartan.Lib.PhysicalChamberRayFirstVariation
import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.AngularResidualGramRate

noncomputable section

open Set Filter Matrix
open scoped Topology InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalMeridianVariationTrace

open MeridianAreaBivector PhysicalChamberRayFirstVariation

def mixed (points speed : Field (Vec 4)) (site : Plane) : SqMat 2 := Matrix.of fun row col =>
  inner ℝ (derivAxis row speed site.1 site.2) (derivAxis col points site.1 site.2)

theorem blade_rate (frame velocity : Fin 2 → Vec 4) (positive : 0 < (Matrix.gram ℝ frame).det) :
    inner ℝ (blade (frame 0) (frame 1)) (fderiv ℝ (Function.uncurry blade) (frame 0, frame 1) (velocity 0, velocity 1)) /
      ‖blade (frame 0) (frame 1)‖ = ‖blade (frame 0) (frame 1)‖ *
      ((Matrix.gram ℝ frame)⁻¹ * Matrix.of (fun row col => inner ℝ (velocity row) (frame col))).trace := by
  let path := fun step : ℝ => fun index => frame index + step • velocity index
  let matrix := fun step => Matrix.gram ℝ (path step)
  let cross := Matrix.of (fun row col => inner ℝ (velocity row) (frame col))
  have atZero : path 0 = frame := by funext index; simp [path]
  have zeroMat : matrix 0 = Matrix.gram ℝ frame := congrArg (Matrix.gram ℝ) atZero
  have pathDer (index) : HasDerivAt (fun step => path step index) (velocity index) 0 := by
    simpa [path] using ((hasDerivAt_id' (0 : ℝ)).smul_const (velocity index)).const_add (frame index)
  have entries (row col) : HasDerivAt (fun step => matrix step row col) ((crossᵀ + cross) row col) 0 := by
    simpa only [matrix, Matrix.gram_apply, atZero, cross, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      real_inner_comm (frame row), add_comm] using (pathDer row).inner ℝ (pathDer col)
  have detDer := AngularResidualGramRate.hasDerivAt_det entries (isUnit_iff_ne_zero.mpr (zeroMat ▸ positive.ne'))
  rw [zeroMat] at detDer
  have symmetry : (Matrix.gram ℝ frame)ᵀ = Matrix.gram ℝ frame := by
    ext row col
    change inner ℝ (frame col) (frame row) = inner ℝ (frame row) (frame col)
    exact real_inner_comm ..
  have traces : ((Matrix.gram ℝ frame)⁻¹ * crossᵀ).trace = ((Matrix.gram ℝ frame)⁻¹ * cross).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, symmetry,
      Matrix.trace_mul_comm]
  have bladeDer := (blade_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ((pathDer 0).prodMk (pathDer 1))
  have sqDer := bladeDer.norm_sq
  rw [atZero] at sqDer
  have compare := sqDer.unique (detDer.congr_of_eventuallyEq (Eventually.of_forall (fun step =>
    PhysicalChamberAreaBlade.minors_norm_sq (path step))))
  simp only [Matrix.mul_add, Matrix.trace_add, traces, Function.comp_apply, Function.uncurry_apply_pair, atZero] at compare
  have sq := PhysicalChamberAreaBlade.minors_norm_sq frame
  have nonzero : ‖blade (frame 0) (frame 1)‖ ≠ 0 := by
    intro eqn
    change ‖blade (frame 0) (frame 1)‖ ^ 2 = _ at sq
    rw [eqn, zero_pow (by decide : 2 ≠ 0)] at sq
    exact positive.ne' sq.symm
  apply (div_eq_iff nonzero).2
  rw [← sq] at compare
  change 2 * inner ℝ (blade (frame 0) (frame 1)) _ = ‖blade (frame 0) (frame 1)‖ ^ 2 * _ at compare
  dsimp only [cross] at compare
  linarith

theorem variation_trace (dim : ℕ) (points speed : Field (Vec 4)) (site : Plane)
    (positive : 0 < (physicalGeometry dim points site.1 site.2).metric.det) :
    variation dim points speed site =
      fderiv ℝ (orbitWeight dim) (points site.1 site.2) (speed site.1 site.2) *
        √(physicalGeometry dim points site.1 site.2).metric.det +
      (physicalGeometry dim points site.1 site.2).density *
        ((physicalGeometry dim points site.1 site.2).metric⁻¹ * mixed points speed site).trace := by
  let frame := fun index => derivAxis index points site.1 site.2
  let velocity := fun index => derivAxis index speed site.1 site.2
  change _ = _ * √(Matrix.gram ℝ frame).det + _
  rw [PhysicalChamberAreaBlade.gram_sqrt, physical_density]
  let baseTerm := fderiv ℝ (orbitWeight dim) (points site.1 site.2) (speed site.1 site.2) * ‖blade (frame 0) (frame 1)‖
  let weight := orbitWeight dim (points site.1 site.2)
  let cross := Matrix.of fun row col => inner ℝ (velocity row) (frame col)
  change baseTerm + weight * (inner ℝ (blade (frame 0) (frame 1))
    (fderiv ℝ (Function.uncurry blade) (frame 0, frame 1) (velocity 0, velocity 1)) / ‖blade (frame 0) (frame 1)‖) =
    baseTerm + (‖blade (frame 0) (frame 1)‖ * weight) * ((Matrix.gram ℝ frame)⁻¹ * cross).trace
  rw [blade_rate frame velocity positive]
  dsimp only [cross]
  ring

theorem orbitWeight_rate (dim : ℕ) (point normal : Vec 4) (axial : point 2 ≠ 0)
    (gaps : ∀ index, gap point.ofLp index ≠ 0) :
    fderiv ℝ (orbitWeight dim) point normal = orbitWeight dim point *
      ((∑ index, gap normal.ofLp index / gap point.ofLp index) + (dim - 1 : ℕ) * (normal 2 / point 2)) := by
  let path := fun step : ℝ => point + step • normal
  have pathDer : HasDerivAt path normal 0 := by simpa [path] using ((hasDerivAt_id' (0 : ℝ)).smul_const normal).const_add point
  have component (index : Fin 4) : HasDerivAt (fun step => path step index) (normal index) 0 :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt 0 pathDer
  have gapDer (index : Fin 3) : HasDerivAt (fun step => gap (path step).ofLp index) (gap normal.ofLp index) 0 := by
    fin_cases index
    · exact component 0
    · exact (component 0).add ((component 1).const_mul (Real.sqrt 3))
    · exact (component 0).sub ((component 1).const_mul (Real.sqrt 3))
  have weights := (((gapDer 0).mul (gapDer 1)).mul (gapDer 2)).mul ((component 2).pow (dim - 1))
  have composed := ((orbitWeight_smooth dim).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 pathDer
  have atZero : path 0 = point := by simp [path]
  rw [atZero] at composed weights
  have same := composed.unique (weights.congr_of_eventuallyEq (Eventually.of_forall (fun step => by
    simp [orbitWeight, PhysicalAreaJetDensity.orbitWeight, Fin.prod_univ_three, Pi.mul_apply])))
  rw [same]
  simp only [orbitWeight, PhysicalAreaJetDensity.orbitWeight, Fin.sum_univ_three, Fin.prod_univ_three, Pi.mul_apply,
    Pi.pow_apply, atZero, mul_assoc]
  cases power : dim - 1 with
  | zero => simp; field_simp [gaps]
  | succ count => push_cast; simp only [pow_succ]; field_simp [gaps, axial]

theorem normal_variation (dim : ℕ) (points speed : Field (Vec 4)) (site : Plane) (amount : ℝ)
    (positive : 0 < (physicalGeometry dim points site.1 site.2).metric.det)
    (axial : points site.1 site.2 2 ≠ 0) (gaps : ∀ index, gap (points site.1 site.2).ofLp index ≠ 0)
    (value : speed site.1 site.2 = amount • compactNormal points site.1 site.2)
    (weingarten : mixed points speed site = (-amount) • (physicalGeometry dim points site.1 site.2).secondForm) :
    variation dim points speed site = -amount * (physicalGeometry dim points site.1 site.2).density *
      (physicalGeometry dim points site.1 site.2).trace := by
  rw [variation_trace dim points speed site positive, value, map_smul, smul_eq_mul, orbitWeight_rate dim _ _ axial gaps,
    weingarten, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  let geom := physicalGeometry dim points site.1 site.2
  let point := points site.1 site.2
  let normal := compactNormal points site.1 site.2
  change amount * (orbitWeight dim point * _) * √geom.metric.det + geom.density * (-amount * _) =
    -amount * geom.density * (((geom.metric⁻¹ * geom.secondForm).trace + ∑ index, -(gap normal.ofLp index / gap point.ofLp index)) +
      (dim - 1 : ℕ) * (-(normal 2) / point 2))
  rw [Finset.sum_neg_distrib, neg_div]
  change _ + (√geom.metric.det * _ * _) * _ = -amount * (√geom.metric.det * _ * _) * _
  unfold orbitWeight PhysicalAreaJetDensity.orbitWeight
  ring

theorem normal_mixed (dim : ℕ) {points speed : Field (Vec 4)} {site : Plane} {amount : Plane → ℝ}
    (positionReg : ContDiffAt ℝ 2 (Function.uncurry points) site)
    (speedReg : DifferentiableAt ℝ (Function.uncurry speed) site)
    (normalSpeed : ∀ᶠ loc in 𝓝 site, speed loc.1 loc.2 = amount loc • compactNormal points loc.1 loc.2) :
    mixed points speed site = (-amount site) • (physicalGeometry dim points site.1 site.2).secondForm := by
  ext row col
  let tangent := Function.uncurry (derivAxis col points)
  have tangentReg : DifferentiableAt ℝ tangent site :=
    (((positionReg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (PhysicalChamberJets.axis_germ positionReg (by decide) col)
  have perpendicular : (fun loc => inner ℝ (Function.uncurry speed loc) (tangent loc)) =ᶠ[𝓝 site] fun _ => 0 := by
    filter_upwards [normalSpeed] with loc eqn
    change inner ℝ (speed loc.1 loc.2) (derivAxis col points loc.1 loc.2) = 0
    rw [eqn, real_inner_smul_left, real_inner_comm, (PhysicalSectionRayDifferential.compact_perp ..).2 col, mul_zero]
  have atSite := normalSpeed.self_of_nhds
  have identity := congrArg (fun linear : Plane →L[ℝ] ℝ => linear (PhysicalChamberJets.axis row)) perpendicular.fderiv_eq
  rw [fderiv_inner_apply ℝ speedReg tangentReg, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) site).fderiv, _root_.zero_apply] at identity
  change inner ℝ (derivAxis row speed site.1 site.2) (derivAxis col points site.1 site.2) =
    (-amount site) * inner ℝ (derivAxis row (derivAxis col points) site.1 site.2) (compactNormal points site.1 site.2)
  change inner ℝ (speed site.1 site.2) (fderiv ℝ tangent site (PhysicalChamberJets.axis row)) +
    inner ℝ (fderiv ℝ (Function.uncurry speed) site (PhysicalChamberJets.axis row)) (tangent site) = 0 at identity
  rw [atSite, real_inner_smul_left, real_inner_comm _ (compactNormal points site.1 site.2)] at identity
  rw [PhysicalChamberJets.axis_eq_fderiv speedReg row, PhysicalChamberJets.axis_eq_fderiv tangentReg row]
  change inner ℝ _ (tangent site) = (-amount site) * inner ℝ (fderiv ℝ tangent site (PhysicalChamberJets.axis row)) _
  linarith

theorem normal_speed_trace (dim : ℕ) {points speed : Field (Vec 4)} {site : Plane} {amount : Plane → ℝ}
    (positionReg : ContDiffAt ℝ 2 (Function.uncurry points) site)
    (speedReg : DifferentiableAt ℝ (Function.uncurry speed) site)
    (normalSpeed : ∀ᶠ loc in 𝓝 site, speed loc.1 loc.2 = amount loc • compactNormal points loc.1 loc.2)
    (positive : 0 < (physicalGeometry dim points site.1 site.2).metric.det)
    (axial : points site.1 site.2 2 ≠ 0) (gaps : ∀ index, gap (points site.1 site.2).ofLp index ≠ 0) :
    variation dim points speed site = -amount site * (physicalGeometry dim points site.1 site.2).density *
      (physicalGeometry dim points site.1 site.2).trace :=
  normal_variation dim points speed site (amount site) positive axial gaps normalSpeed.self_of_nhds
    (normal_mixed dim positionReg speedReg normalSpeed)

end Cartan.PhysicalMeridianVariationTrace
