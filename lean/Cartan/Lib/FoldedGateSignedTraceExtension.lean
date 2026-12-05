import Cartan.Lib.RoundPrescribedPatchTrace
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.FoldedGateNormalChart

noncomputable section

open Set Filter Topology Matrix

namespace Cartan.FoldedGateSignedTraceExtension

open Folded Round SharpContinuation RoundPrescribedPatchTrace FoldedGateNormalChart
open EquatorMeridianNormalCalculus (actionEquiv)

private abbrev openLabels := Ioo (0 : ℝ) (Real.pi/6) ∪ Ioo (-(Real.pi/6)) 0

private theorem open_subset : openLabels ⊆ labels := by
  rintro label (pos | neg)
  · exact ⟨by linarith [pos.1,Real.pi_pos],pos.2.le⟩
  · exact ⟨neg.1.le,by linarith [neg.2,Real.pi_pos]⟩

private theorem labels_dense : labels ⊆ closure openLabels := by
  rw [openLabels, closure_union, closure_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) ≠ Real.pi/6),
    closure_Ioo (by linarith [Real.pi_pos] : -(Real.pi/6) ≠ (0 : ℝ))]
  intro label hit
  rcases le_total 0 label with pos | neg
  · exact Or.inl ⟨pos,hit.2⟩
  · exact Or.inr ⟨hit.1,neg⟩

theorem from_positive {dim : ℕ} {physical : Field (Vec 4)} {surface : Set (Sphere (dim+5))}
    (image : surface = closure (FoldedEndpointOrbitClosure.samples dim physical))
    {normal : Vec (dim+6) → Vec (dim+6)} (signed : SignedHypersurface dim surface normal)
    (length : ∀ beta ∈ Ioo (0 : ℝ) (Real.pi/2), ∀ label ∈ labels, ‖physical beta label‖ = 1)
    (along : ∀ beta ∈ Ioo (0 : ℝ) (Real.pi/2), ContinuousOn (physical beta) labels)
    (mirror : ∀ beta label, label ∈ labels → physical beta (-label) = FoldedLabelReflection.mirror (physical beta label))
    {prescribed : Vec (dim+6) → ℝ} (forceCont : Continuous prescribed)
    (forceRot : ∀ rotation orthogonal point, prescribed (act rotation orthogonal point) = prescribed point)
    (forceRefl : ∀ point, prescribed (reflection dim point) = -prescribed point)
    (initial : Vec dim) (unitInitial : ‖initial‖ = 1)
    (tested : ∀ beta label, interior beta label → AtPoint (dim+4) (inSpace surface) normal prescribed
      (meridianPoint initial (physical beta label))) :
    ∀ point, AtPoint (dim+4) (inSpace surface) normal prescribed point := by
  let carrier := inSpace surface
  let good := {point ∈ carrier | AtPoint (dim+4) carrier normal prescribed point}
  have rawMem {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) (hl : label ∈ labels)
      (vector : Vec dim) (unit : ‖vector‖ = 1) (rotation : specialOrthogonalGroup (Fin 3) ℝ) :
      act rotation 1 (meridianPoint vector (physical beta label)) ∈ carrier := by
    have normOne := (FoldedGraphTargets.target_norm rotation vector unit (physical beta label)).trans (length _ hb _ hl)
    let placed : Sphere (dim+5) := ⟨_,mem_sphere_zero_iff_norm.mpr normOne⟩
    refine ⟨placed,?_,rfl⟩
    rw [image]
    exact subset_closure ⟨beta,hb,label,hl,vector,unit,rotation,rfl⟩
  have positive {beta label : ℝ} (inside : interior beta label) (vector : Vec dim) (unit : ‖vector‖ = 1)
      (rotation : specialOrthogonalGroup (Fin 3) ℝ) : act rotation 1 (meridianPoint vector (physical beta label)) ∈ good := by
    have hl := open_subset (show label ∈ openLabels from Or.inl inside.2)
    refine ⟨rawMem inside.1 hl vector unit rotation,?_⟩
    let origin := meridianPoint initial (physical beta label)
    have member : origin ∈ carrier := by simpa only [FoldedOrbitSymmetries.act_identity] using rawMem inside.1 hl initial unitInitial 1
    obtain ⟨orthogonal,move⟩ := Polar.exists_axial_orthogonal initial vector (unitInitial.trans unit.symm)
    have result := at_motion (tested _ _ inside) (actionEquiv rotation orthogonal) (signed.invariantImage rotation orthogonal) 1
      (by rw [one_smul]; exact signed.rotated rotation orthogonal origin member)
      (by rw [one_mul]; exact forceRot rotation orthogonal origin)
    change AtPoint _ carrier normal prescribed (act rotation orthogonal (meridianPoint initial (physical beta label))) at result
    rwa [FoldedOrbitSymmetries.act_meridian,move] at result
  have reflected : reflection dim '' carrier = carrier := by
    calc
      _ = (Subtype.val : Sphere (dim+5) → _) '' (sigma '' surface) := by
        change reflection dim '' inSpace surface = _
        rw [inSpace,image_image,image_image]; rfl
      _ = _ := by rw [signed.reflectedImage]; rfl
  have reflectGood {point} (hit : point ∈ good) : reflection dim point ∈ good := by
    refine ⟨reflected ▸ mem_image_of_mem _ hit.1,at_motion hit.2 (reflection dim) reflected (-1) ?_ ?_⟩
    · rw [neg_one_smul]; exact signed.reflected _ hit.1
    · rw [neg_one_mul]; exact forceRefl _
  have signedMember {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) (hl : label ∈ openLabels)
      (vector : Vec dim) (unit : ‖vector‖ = 1) (rotation : specialOrthogonalGroup (Fin 3) ℝ) :
      act rotation 1 (meridianPoint vector (physical beta label)) ∈ good := by
    rcases hl with pos | neg
    · exact positive ⟨hb,pos⟩ vector unit rotation
    · have pos : -label ∈ Ioo (0 : ℝ) (Real.pi/6) := ⟨by linarith [neg.2],by linarith [neg.1]⟩
      obtain ⟨reorder,eqn⟩ := FoldedReflectionBinding.reflected_meridian vector (physical beta label)
      have location : reflection dim (act rotation 1 (meridianPoint vector (physical beta label))) =
          act (rotation * reorder) 1 (meridianPoint vector (physical beta (-label))) := by
        rw [Polar.reflection_act,eqn,Polar.act_act,one_mul,mirror beta label (open_subset (Or.inr neg))]
      have test := positive (beta := beta) (label := -label) ⟨hb,pos⟩ vector unit (rotation*reorder)
      rw [← location] at test
      have twice := reflectGood test
      rwa [RoundReflectionNormalSign.vector_involutive dim] at twice
  apply of_dense signed.unit.1 forceCont (fun _ hit => (show _ ∈ good from hit).1) _ (fun _ hit => hit.2)
  rintro _ ⟨point,member,rfl⟩
  rw [image] at member
  apply closure_minimal (s := (Subtype.val : Sphere (dim+5) → _) '' FoldedEndpointOrbitClosure.samples dim physical)
    _ isClosed_closure (mem_closure_image continuous_subtype_val.continuousAt member)
  rintro _ ⟨other,⟨beta,hb,label,hl,vector,unit,rotation,same⟩,rfl⟩
  let curve := PhysicalGraphPlacement.place rotation vector unit ∘ physical beta
  have limit : ContinuousWithinAt curve openLabels label :=
    (((PhysicalGraphPlacement.place rotation vector unit).continuous.continuousAt.comp_continuousWithinAt (along beta hb label hl))).mono open_subset
  change other.val ∈ closure good
  rw [same]
  exact closure_mono (show curve '' openLabels ⊆ good by rintro _ ⟨angle,hit,rfl⟩; exact signedMember hb hit vector unit rotation)
    (limit.mem_closure_image (labels_dense hl))

end Cartan.FoldedGateSignedTraceExtension
