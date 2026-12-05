import Cartan.Spec.folded_sharp_regular_tube_level_extension
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Lib.SharpLevelAtlasCenter
import Cartan.Lib.SharpLevelPreparedRayGeometry
import Cartan.Lib.SharpLevelCoefficientReadout

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation SharpContinuation SharpLevelMixedContraction
open SharpLevelPreparedRayGeometry SharpLevelAtlasCenter

private theorem time_sign (param logq time : ℝ) (clock : |time| = FoldedCoreSlab.timeAt param logq) :
    ∃ sign : ℝ, |sign| = 1 ∧ sign * FoldedCoreSlab.timeAt param logq = time := by
  by_cases pos : 0 ≤ time
  · exact ⟨1,abs_one,by simpa only [one_mul,abs_of_nonneg pos] using clock.symm⟩
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_neg (lt_of_not_ge pos)] at clock
    linarith only [clock]

set_option maxHeartbeats 1200000 in
private theorem of_coordinates {sectionMap : Field (Vec 4)} {param : ℝ} {ray : FoldedDoubledRayAtlas.RayMap}
    (positive : 0 < param) (geometry : SharpLevelSignedRayJets.Geometry (sectionSlice sectionMap) param)
    (forward : FoldedDoubledRayAtlas.Forward param sectionMap ray) (chart : FoldedDoubledRayAtlas.Coordinates ray)
    {height : Field ℝ} {graph : LevelGraph 6} (pres : FoldedSharpLevelCoordinates.Presentation param sectionMap height graph) :
    ∃ quotient, ContDiffOn ℝ 1 quotient graph.tube ∧ FoldedSharpParallelRayLaws.LevelOnRegularRays param sectionMap quotient := by
  obtain ⟨center,centerReg,centerJet⟩ := center_extension positive forward chart
  obtain ⟨weight,weightReg,weightValue⟩ := smooth_prefactor
  refine ⟨level weight graph.distance center,level_smooth weightReg centerReg graph pres.normalize,?_⟩
  intro logq label valid angle small rot time clock
  have interior : label ∈ SharpLevelSignedRayJets.chamber := abs_lt.mp valid.2
  obtain ⟨sign,absSign,atTime⟩ := time_sign param logq time clock
  have signSq : sign ^ 2 = 1 := by rw [← sq_abs,absSign,one_pow]
  have reads := presentation_reads positive absSign pres
  have reference := chart_reads forward chart (signed_clock positive absSign)
  have germ := centerJet logq label (Ioo_subset_Icc_self interior) rot _ (signed_clock positive absSign logq)
  have identity := SharpLevelCoefficientReadout.coefficient (current := graph.distance) (reference := chart.distance)
    (center := center) (logq := logq) (prefactor := weight) (weightValue angle small) reads reference
    geometry positive signSq interior small rot germ
  change level weight graph.distance center (sign * FoldedCoreSlab.timeAt param logq,
    FoldedSharpLevelCoordinates.orbitRay sectionMap rot logq label angle) = _ at identity
  rwa [atTime] at identity

set_option maxHeartbeats 1200000 in
theorem folded_sharp_regular_tube_level_extension : Cartan.Spec.folded_sharp_regular_tube_level_extension := by
  intro moving dim dimension
  let param := parameter dim
  have positive : 0 < param := by
    have bound : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube _
  obtain ⟨cutoff,hcut,prepare⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff,hcut,?_⟩
  intro rows force ready
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have buffer := prepare rows cap (fun band => (ready.1 band).2.2)
  have geometry := prepared tube cap buffer
  obtain ⟨ray,forward⟩ := folded_doubled_forward_orbit_rays moving param positive tube rows cap buffer
  obtain ⟨chart⟩ := folded_doubled_inverse_ray_coordinates moving param positive tube rows cap buffer ray forward
  intro height graph pres
  exact of_coordinates positive geometry forward chart pres

end Cartan.Proof
