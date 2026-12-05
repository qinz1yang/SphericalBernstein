import Cartan.Lib.TerminalMeridianMeanTrace
import Cartan.Lib.SphericalMinimalCurveFrame
import Cartan.Lib.PhysicalSlabPrincipalOrbitImage
import Cartan.Lib.PhysicalSourceOpenHalvesDense
import Cartan.Lib.PhysicalShortGraphSymmetry
import Cartan.Lib.FoldedEndpointDenseTrace

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace Cartan.TerminalPhysicalGraphMinimality

open PhysicalChamberForms PhysicalSignedTube PhysicalDistanceHomotopy PhysicalGraphChamberProfile
open PhysicalSourceChamberHalves SignedTubeGraphImageMass PhysicalSectionRealization SphericalMinimalCurveFrame

theorem principal_closure {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : SignedTube dim center normal) {height : Height dim} (signed : SignedC2 dim center height) :
    closure (principalSet dim (displacedSection dim center height)) = Round.inSpace (Round.graph (surface dim center) normal height) := by
  obtain ⟨base, embedded, covers, samples, normalSmooth, _⟩ := tube.parametrization
  let plot := displacement normal height ∘ base
  have continuous : Continuous plot := (plot_smooth embedded normalSmooth signed).continuous
  have all : range plot = Round.inSpace (Round.graph (surface dim center) normal height) := by
    rw [PhysicalShortGraphSymmetry.graph_vectors tube height, ← covers, Round.inSpace, ← Set.range_comp, ← Set.range_comp]; rfl
  rw [PhysicalSlabPrincipalOrbitImage.principal_image tube signed covers samples, ← all]
  change closure (plot '' _) = range plot
  apply Subset.antisymm (closure_minimal (image_subset_range ..) (isCompact_range continuous).isClosed)
  have sub := image_closure_subset_closure_image (s := half dim false ∪ half dim true) continuous
  rwa [(PhysicalSourceOpenHalvesDense.dense_halves (NeZero.pos dim)).closure_eq, image_univ] at sub

private theorem rotation_maps (dim : ℕ) (physical : Field (Vec 4)) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) : MapsTo (act rotation orthogonal) (principalSet dim physical) (principalSet dim physical) := by
  rintro _ ⟨beta, label, inside, previous, fiber, alternatives⟩
  refine ⟨beta, label, inside, rotation * previous, orthogonal * fiber, ?_⟩
  rcases alternatives with rfl | rfl
  · exact Or.inl (Polar.act_act ..)
  · exact Or.inr ((Polar.reflection_act ..).symm.trans (congrArg (reflection dim) (Polar.act_act ..)))

private theorem reflection_maps (dim : ℕ) (physical : Field (Vec 4)) : MapsTo (reflection dim) (principalSet dim physical) (principalSet dim physical) := by
  rintro _ ⟨beta, label, inside, rotation, orthogonal, alternatives⟩
  refine ⟨beta, label, inside, rotation, orthogonal, ?_⟩
  rcases alternatives with rfl | rfl
  · exact Or.inr rfl
  · left
    simp only [Polar.reflection_eq_reflectVector]
    ext index; by_cases h : index.val < dim <;> simp [Polar.reflectVector, h]

theorem frame_on_principal {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (solves : Solves dim center 1 height) (gate : Gate dim center height (1 / 2000)) :
    ∀ point ∈ principalSet dim (displacedSection dim center height), HasFrame (dim+4)
      (Round.inSpace (Round.graph (surface dim center) normal height)) point := by
  cases dim with
  | zero => omega
  | succ size =>
    let dim := size + 1
    let physical := displacedSection dim center height
    let graph := Round.graph (surface dim center) normal height
    let carrier := Round.inSpace graph
    have closureEq : closure (principalSet dim physical) = carrier := principal_closure tube solves.1
    have includes : principalSet dim physical ⊆ carrier := closureEq ▸ subset_closure
    have reg := PhysicalMeridianEulerEquation.regular_meridian small tube bounds solves.1 gate
    have contains (arg : ℝ × ℝ) (inside : interior arg.1 arg.2) : FoldedEndpointOrbitTangents.ContainsOrbit carrier (Function.uncurry physical arg) := by
      intro vector unit rotation
      obtain ⟨orthogonal, same⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) vector ((sectionAxis_unit dim).trans unit.symm)
      refine includes ⟨arg.1, arg.2, inside, rotation, orthogonal, Or.inl ?_⟩
      rw [← meridian_eq_section, FoldedOrbitSymmetries.act_meridian rotation orthogonal, same]; rfl
    rintro point ⟨beta, label, inside, rotation, orthogonal, alternatives⟩
    let site : ℝ × ℝ := (beta, label)
    have here := reg beta label inside
    have rank := (PhysicalChamberAreaBlade.det_ne_zero_iff (fderiv ℝ (Function.uncurry physical) site)).mp
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (by
        simpa only [PhysicalChamberJets.axis_eq_fderiv (here.1.differentiableAt (by decide))] using here.2.2.1))
    have unit : ∀ᶠ arg in 𝓝 site, ‖Function.uncurry physical arg‖ = 1 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside] with loc member using (reg _ _ member).2.1
    have basis := meridian_frame (site := site) size physical graph contains inside here.1 rank unit here.2.2.2.1 here.2.2.2.2
      (TerminalMeridianMeanTrace.terminal_trace_zero small tube bounds solves gate inside)
    have frame : HasFrame (dim+4) carrier (Polar.sectionPoint dim (physical beta label)) := by
      rw [← meridian_eq_section]; exact basis
    let move := Polar.actLinearIsometry rotation orthogonal
    have rotate : MapsTo move carrier carrier := closureEq ▸ (rotation_maps dim physical rotation orthogonal).closure move.continuous
    have mirror : MapsTo (reflection dim) carrier carrier := closureEq ▸ (reflection_maps dim physical).closure (reflection dim).continuous
    rcases alternatives with rfl | rfl
    · exact transport move rotate frame
    · exact transport (reflection dim).toLinearIsometry mirror (transport move rotate frame)

theorem terminal_minimal {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (solves : Solves dim center 1 height) (gate : Gate dim center height (1 / 2000)) :
    Round.Minimal (dim+4) (Round.inSpace (Round.graph (surface dim center) normal height)) := by
  let _ : NeZero dim := ⟨by omega⟩
  have eqn := principal_closure tube solves.1
  apply FoldedEndpointDenseTrace.minimal_of_dense_tests (eqn ▸ subset_closure) eqn.ge
  intro value member
  apply zero_at _ (frame_on_principal small tube bounds solves gate value member)
  rintro _ ⟨point, _, rfl⟩; exact mem_sphere_zero_iff_norm.mp point.property

end Cartan.TerminalPhysicalGraphMinimality
