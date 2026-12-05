import Cartan.Spec.folded_sharp_center_chart_gradient_length
import Cartan.Lib.EqualMagnitudeDifferential
import Cartan.Lib.FoldedPrescribedChartReadout
import Cartan.Lib.SlabRaySeam

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpCenterForceCoordinates
open FoldedSharpLevelCoordinates BindingCayleyColumns CoreSlabOrbitCoordinates
open FoldedPrescribedCayleyChart FoldedPrescribedChartReadout FoldedLevelRayCalculus

set_option maxHeartbeats 1500000

attribute [local irreducible] roundSection sectionSlice

private theorem center_ray_rotations (moving : MovingData) (rows : BandRows) (param : ℝ) (reflected : Bool) :
    let sectionMap := roundSection moving rows
    ∃ turn : FoldedBindingDisk.Rotation → FoldedBindingDisk.Rotation, Function.Surjective turn ∧
      ∀ rotation logq label offset, sign reflected • rotate rotation
        (insertMeridian (parallelSlice (sectionSlice sectionMap) logq label offset)) =
        orbitRay sectionMap (turn rotation) logq (if reflected then -label else label)
          (if reflected then -offset else offset) := by
  intro sectionMap
  cases reflected with
  | false =>
    refine ⟨id, Function.surjective_id, ?_⟩
    intro rotation logq label offset
    rw [show sign false = 1 from rfl, one_smul, rotate_insert]
    rfl
  | true =>
    obtain ⟨swap, reorder⟩ := SlabRaySeam.signed_ray_reorder moving rows param
    refine ⟨(· * swap), (fun target => ⟨target * swap⁻¹, by simp⟩), ?_⟩
    intro rotation logq label offset
    rw [show sign true = -1 from rfl, neg_one_smul, rotate_insert]
    exact (congrArg Prod.snd (reorder logq label offset rotation)).symm

theorem folded_sharp_center_chart_gradient_length : Cartan.Spec.folded_sharp_center_chart_gradient_length := by
  intro moving param positive tube rows caps sectionMap buffer height graph pres profile field profileDiff fieldSmooth agrees
  intro logq label inside offset small reflected target time timeEq
  obtain ⟨turn, coversRotations, place⟩ := center_ray_rotations moving rows param reflected
  obtain ⟨rotation, rfl⟩ := coversRotations target
  obtain ⟨timeNeg, sheet⟩ : ∃ timeNeg : Bool, sign timeNeg * clock param logq = time := by
    change |time| = clock param logq at timeEq
    by_cases nonneg : 0 ≤ time
    · exact ⟨false, by simp [sign, ← timeEq, abs_of_nonneg nonneg]⟩
    · exact ⟨true, by simp [sign, ← timeEq, abs_of_neg (lt_of_not_ge nonneg)]⟩
  let points := sectionSlice sectionMap
  let site := center logq label offset
  let source := signedChart points param rotation timeNeg reflected
  let model := fun coord : Coords 6 => profile (coord 0) (coord 1)
  have signedTime (arg : ℝ) : |sign timeNeg * clock param arg| = stripTime param (Real.exp arg) := by
    change |sign timeNeg * clock param arg| = clock param arg
    cases timeNeg <;> simp [sign, abs_of_pos (clock_pos positive arg)]
  have atSite : source site = (time, orbitRay sectionMap (turn rotation) logq
      (if reflected then -label else label) (if reflected then -offset else offset)) := by
    exact Prod.ext sheet ((congrArg (fun vec : Vec 6 => sign reflected • rotate rotation vec)
      (chart_center points logq label offset)).trans (place rotation logq label offset))
  have labelValid : (if reflected then -label else label) ∈ SharpContinuation.labels := by
    cases reflected
    · exact interior_label inside
    · exact ⟨neg_le_neg inside.2.le, (neg_nonpos.mpr inside.1.le).trans (by positivity)⟩
  have offsetValid : |if reflected then -offset else offset| < 1 / 2 ^ 22 := by cases reflected <;> simpa using small
  have member := (pres.on_ray logq _ labelValid _ offsetValid (turn rotation) time timeEq).1
  have fieldDiff : DifferentiableAt ℝ field (source site) :=
    (fieldSmooth.contDiffAt (graph.tube_open.mem_nhds (atSite.symm ▸ member))).differentiableAt (by simp)
  have smoothRows := fun band => (caps band).1
  have good := interior_label inside
  have spatial := spatial_diff (points := points) (angle := offset)
    ((FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq good).1.differentiableAt (by simp))
    ((FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq good).1.differentiableAt (by simp))
  have timeDiff : DifferentiableAt ℝ (fun coord : Coords 6 => clock param (coord 0)) site :=
    (clock_rate positive logq).differentiableAt.comp (f := fun coord : Coords 6 => coord 0) site (differentiableAt_apply 0 site)
  have sourceDiff : DifferentiableAt ℝ source site := (timeDiff.const_mul (sign timeNeg)).prodMk
    (((rotate rotation).differentiableAt.comp site spatial).const_smul (sign reflected))
  have modelAt : DifferentiableAt ℝ (Function.uncurry profile) (logq, label) :=
    (profileDiff (logq, label) ⟨mem_univ _, inside⟩).differentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, inside⟩)
  have modelDiff : DifferentiableAt ℝ model site := modelAt.comp (f := fun coord : Coords 6 => (coord 0, coord 1)) site
    ((differentiableAt_apply (0 : Fin 6) site).prodMk (differentiableAt_apply (1 : Fin 6) site))
  have nearLabel : ∀ᶠ coord in 𝓝 site, coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    (continuous_apply (1 : Fin 6)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)
  have nearOffset : ∀ᶠ coord in 𝓝 site, |coord 2| < 1 / 2 ^ 22 :=
    ((continuous_apply (2 : Fin 6)).abs.continuousAt).eventually_lt continuousAt_const small
  have placed (coord : Coords 6) : source coord = (sign timeNeg * clock param (coord 0),
      orbitRay sectionMap (turn (rotation * rotationAt coord)) (coord 0)
        (if reflected then -(coord 1) else coord 1) (if reflected then -(coord 2) else coord 2)) := by
    refine Prod.ext ?_ ?_
    · rfl
    change sign reflected • rotate rotation (tubeChart points coord) = _
    rw [chart_rotated, rotate_product]
    exact place _ _ _ _
  have localFacts : ∀ᶠ coord in 𝓝 site, ‖(source coord).2‖ = 1 ∧ |field (source coord)| = |model coord| := by
    filter_upwards [nearLabel, nearOffset] with coord labelMem offsetMem
    rw [placed]
    have valid : (if reflected then -(coord 1) else coord 1) ∈ SharpContinuation.labels := by
      cases reflected
      · exact interior_label labelMem
      · exact ⟨neg_le_neg labelMem.2.le, (neg_nonpos.mpr labelMem.1.le).trans (by positivity)⟩
    have bounded : |if reflected then -(coord 2) else coord 2| < 1 / 2 ^ 22 := by cases reflected <;> simpa using offsetMem
    exact ⟨(pres.on_ray _ _ valid _ bounded _ _ (signedTime _)).2.1,
      agrees _ _ labelMem _ offsetMem reflected _ _ (signedTime _)⟩
  rw [← atSite]
  exact EqualMagnitudeDifferential.chart_readout sourceDiff (localFacts.mono fun _ facts => facts.1)
    fieldDiff modelDiff (chart_metric positive spatial rotation timeNeg reflected)
    (metric_positive positive tube caps buffer logq label offset inside (small.le.trans (by norm_num)))
    (localFacts.mono fun _ facts => facts.2)

end Cartan.Proof
