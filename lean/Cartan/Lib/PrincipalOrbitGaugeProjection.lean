import Cartan.Lib.SlabGaugeTangentGeometry
import Cartan.Lib.SlabGaugeGramProjection
import Cartan.Lib.FoldedEndpointPrincipalFrame
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.PrincipalOrbitGaugeProjection

open EuclidVar.Analysis.GeometricMeasure.Submanifold FoldedEndpointOrbitTangents FoldedEndpointPrincipalFrame

theorem tangent_of_jet {dim amb : ℕ} {surface : Set (Vec amb)} {point speed bend : Vec amb}
    (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface) (jet : Round.SurfaceCurveJet surface point speed bend) :
    speed ∈ tangentSpaceT surface point := by
  obtain ⟨curve, data, inside⟩ := jet
  simpa only [data.at_zero] using SlabGaugeTangentGeometry.curve_velocity charts data.velocity inside

theorem section_projection (size : ℕ) (field : Field (Vec 4)) (surface : Set (Vec (size + 1 + 6)))
    (charts : IsEuclideanSubmanifold (E := Vec (size + 1 + 4)) 2 surface)
    (regular : FoldedEndpointOrbits.RegularMeridian field)
    (contains : ∀ beta label, interior beta label → ContainsOrbit surface (field beta label))
    {site : ℝ × ℝ} (inside : interior site.1 site.2) (ray : Vec 4) (slope : Coords 2)
    (pairing : ∀ slot, ⟪derivAxis slot field site.1 site.2, ray⟫_ℝ = slope slot) :
    let place := PhysicalGraphPlacement.meridian (PhysicalSectionRealization.sectionAxis (size + 1))
      (PhysicalSectionRealization.sectionAxis_unit (size + 1))
    ‖tangentProjectionT surface (place (field site.1 site.2)) (place ray)‖ ^ 2 =
      quadratic (physicalGeometry (size + 1) field site.1 site.2).metric⁻¹ slope := by
  obtain ⟨beta, label⟩ := site
  let site : ℝ × ℝ := (beta, label)
  let vector := Round.axis (0 : Fin (size + 1))
  have unit : ‖vector‖ = 1 := by simp [vector, Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let sample := field site.1 site.2
  let tangent := tangentSpaceT surface (place sample)
  let vel := fun slot => derivAxis slot field site.1 site.2
  let mer := fun slot => place (vel slot)
  let orbit : Fin 3 ⊕ Fin size → Vec (size + 1 + 6) := Sum.elim (rotationTangent (size + 1))
    (fun slot => axialVector (Round.axis slot.succ))
  obtain ⟨smooth, _, independent, positive, gaps⟩ := regular site.1 site.2 inside
  have onSurface (arg : ℝ × ℝ) (good : interior arg.1 arg.2) : place (uncurry field arg) ∈ surface := by
    rcases arg with ⟨argBeta, argLabel⟩
    change Folded.meridianPoint vector (field argBeta argLabel) ∈ surface
    simpa only [FoldedOrbitSymmetries.act_identity] using contains _ _ good vector unit 1
  have dimension : Module.finrank ℝ tangent = 2 + Fintype.card (Fin 3 ⊕ Fin size) := by
    calc
      _ = size + 1 + 4 := SlabGaugeTangentGeometry.tangent_finrank charts (onSurface site inside)
      _ = _ := by simp; omega
  have merTangent (slot : Fin 2) : mer slot ∈ tangent := by
    let direction := PhysicalChamberJets.axis slot
    let line := fun time : ℝ => site + time • direction
    have start : line 0 = site := by simp [line]
    have lineDeriv : HasDerivAt line direction 0 := (Round.CurveJet.line site direction).velocity
    have diff := smooth.differentiableAt (by decide)
    have differentiated := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 lineDeriv start.symm
    have actual := place.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 differentiated
    have stays : ∀ᶠ time in 𝓝 0, interior (line time).1 (line time).2 := by
      have near : (PhysicalChamberForms.chamber : Set (ℝ × ℝ)) ∈ 𝓝 (line 0) := by
        rw [start]
        exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
      exact lineDeriv.continuousAt.tendsto.eventually near
    have hmem := SlabGaugeTangentGeometry.curve_velocity charts actual (stays.mono fun _ h => onSurface _ h)
    simp only [Function.comp_apply, start] at hmem
    change place (derivAxis slot field site.1 site.2) ∈ tangent
    rw [PhysicalChamberJets.axis_eq_fderiv (pair := site) diff]
    exact hmem
  have orbitTangent (slot : Fin 3 ⊕ Fin size) : orbit slot ∈ tangent := by
    rcases slot with rot | axial
    · have distinct : FoldedEndpointRotationArcs.difference rot (Polar.eigenvalues sample) ≠ 0 := by
        intro zero
        have ratio := FoldedEndpointRotationArcs.gap_ratio rot sample sample
        rw [zero, zero_div, div_self (gaps rot).ne'] at ratio
        norm_num at ratio
      exact tangent_of_jet charts (rotation_curve vector rot distinct (contains _ _ inside) unit)
    · have unitFiber : ‖Round.axis axial.succ‖ = 1 := by simp [Round.axis]
      exact tangent_of_jet charts (axial_curve unit unitFiber (successor_orthogonal axial) positive (contains _ _ inside))
  have orbitOrth : Orthonormal ℝ orbit := sum_orthonormal (rotated_orthonormal _) (axial_orthonormal _)
    (fun rot axial => rotation_axial rot _)
  have perpendicular (slot : Fin 3 ⊕ Fin size) (test : Vec 4) : ⟪orbit slot, place test⟫_ℝ = 0 := by
    rcases slot with rot | axial
    · exact rotation_meridian vector rot test
    · exact axial_meridian vector _ (successor_orthogonal axial) test
  have gramEq : Matrix.gram ℝ mer = (physicalGeometry (size + 1) field site.1 site.2).metric := by
    ext first second
    exact place.inner_map_map _ _
  change ‖tangent.starProjection (place ray)‖ ^ 2 = _
  rw [← gramEq]
  exact SlabGaugeGramProjection.squared_projection tangent mer orbit (place ray) slope
    (independent.map' place.toLinearMap (LinearMap.ker_eq_bot.mpr place.injective)) orbitOrth.linearIndependent
    (fun first second => (real_inner_comm ..).trans (perpendicular second (vel first))) dimension merTangent orbitTangent
    (fun first => (place.inner_map_map _ _).trans (pairing first)) (fun second => perpendicular second ray)

end Cartan.PrincipalOrbitGaugeProjection
