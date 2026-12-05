import Cartan.Spec.physical_schauder_patch_ray_rank
import Cartan.Lib.BoundarylessFullRankImmersion

noncomputable section

open Set Filter Function Manifold Topology
open scoped ContDiff Manifold

namespace Cartan.Proof

private theorem patch_ray_rank_of_joint {dim amb : ℕ} {chart : Vec dim → Vec amb}
    {normal : Vec amb → Vec amb} {point : Vec dim} {height : ℝ}
    {joint : Vec dim × ℝ → Vec amb}
    (regular : MDifferentiableAt (𝓘(ℝ, Vec dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec amb) joint (point, height))
    (rank : Injective (mfderiv (𝓘(ℝ, Vec dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec amb) joint (point, height)))
    (agrees : ∀ᶠ pos in 𝓝 point, ∀ angle, joint (pos, angle) =
      Round.normalPoint (chart pos) (normal (chart pos)) angle) :
    PhysicalSchauderLinearJets.rankAt chart normal point height := by
  have horizontal : (fun pos => joint (pos, height)) =ᶠ[𝓝 point]
      fun pos => Round.normalPoint (chart pos) (normal (chart pos)) height :=
    agrees.mono fun _ equal => equal height
  have vertical : HasDerivAt (fun angle => joint (point, angle))
      (Round.normalDirection (chart point) (normal (chart point)) height) height := by
    apply (((Real.hasDerivAt_cos height).smul_const (chart point)).add
      ((Real.hasDerivAt_sin height).smul_const (normal (chart point)))).congr_of_eventuallyEq
    exact Eventually.of_forall agrees.self_of_nhds
  have formula (velocity : Vec dim × ℝ) :
      mfderiv (𝓘(ℝ, Vec dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec amb) joint (point, height) velocity =
        fderiv ℝ (fun pos => Round.normalPoint (chart pos) (normal (chart pos)) height) point velocity.1 +
          velocity.2 • Round.normalDirection (chart point) (normal (chart point)) height := by
    refine (mfderiv_prod_eq_add_apply (v := velocity) regular).trans ?_
    simp only [mfderiv_eq_fderiv]
    change fderiv ℝ (fun pos => joint (pos, height)) point velocity.1 +
      fderiv ℝ (fun angle => joint (point, angle)) height velocity.2 = _
    rw [horizontal.fderiv_eq, vertical.hasFDerivAt.fderiv] <;> rfl
  intro first second same
  exact rank ((formula first).trans (same.trans (formula second).symm))

private theorem patch_source_lift {dim : ℕ} {param : Sphere (dim + 4) → Sphere (dim + 5)}
    (embedding : IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 4 param)
    {carrier : Set (Vec (dim + 6))} (image : range (fun foot => (param foot).val) = carrier)
    (patch : PhysicalSchauderAtlas.Patch (dim + 4) (dim + 6) carrier) :
    ∃ lift : Vec (dim + 4) → Sphere (dim + 4),
      ∀ point ∈ PhysicalSchauderAtlas.ball (dim + 4) 3,
        (param (lift point)).val = patch.chart point ∧
        ContMDiffAt 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4 lift point ∧
        Injective (mfderiv 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) lift point) := by
  classical
  let : Nonempty (Sphere (dim + 4)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let base : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ param
  let lift := invFun base ∘ patch.chart
  obtain ⟨region, _, chartImage⟩ := patch.image
  have reads (point) (inside : point ∈ PhysicalSchauderAtlas.ball (dim + 4) 3) :
      base (lift point) = patch.chart point := by
    apply invFun_eq
    change patch.chart point ∈ range base
    rw [show range base = carrier from image]
    exact (chartImage ▸ mem_image_of_mem patch.chart inside : patch.chart point ∈ carrier ∩ region).1
  have baseEmbedding : Topology.IsEmbedding base := IsEmbedding.subtypeVal.comp embedding.isEmbedding
  have baseReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 base :=
    (contMDiff_coe_sphere (n := dim + 5)).comp embedding.contMDiff
  let read : Sphere (dim + 4) → Vec (dim + 4) := fun foot => patch.project (base foot - patch.origin)
  have readReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 4)) 4 read :=
    patch.project.contDiff.contMDiff.comp (baseReg.sub contMDiff_const)
  refine ⟨lift, fun point inside => ?_⟩
  have nearby := Metric.isOpen_ball.mem_nhds inside
  have baseLift : ContMDiffAt 𝓘(ℝ, Vec (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 (base ∘ lift) point :=
    (patch.regular.contDiffAt nearby).contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset nearby fun pos member => reads pos member)
  have liftReg : ContMDiffAt 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4 lift point := by
    apply (ContMDiffAt.iff_comp_isImmersionAt (embedding.isImmersion.isImmersionAt _)).mpr
    refine ⟨baseEmbedding.isInducing.continuousAt_iff.mpr baseLift.continuousAt, ?_⟩
    apply (ContMDiffAt.iff_comp_isImmersionAt (BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv
      (by decide : (4 : ℕ∞ω) ≠ 0) (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))) _
      (mfderiv_coe_sphere_injective _))).mpr
    exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr baseLift.continuousAt, baseLift⟩
  refine ⟨reads point inside, liftReg, ?_⟩
  have identity : read ∘ lift =ᶠ[𝓝 point] id := by
    filter_upwards [nearby] with pos member
    change patch.project (base (lift pos) - patch.origin) = pos
    rw [reads pos member, patch.leftInverse pos member]
  have chain := mfderiv_comp point (readReg.mdifferentiableAt (by decide)) (liftReg.mdifferentiableAt (by decide))
  have derivative := identity.mfderiv_eq (I := 𝓘(ℝ, Vec (dim + 4))) (I' := 𝓘(ℝ, Vec (dim + 4)))
  rw [mfderiv_id] at derivative
  have recover (vec : Vec (dim + 4)) : mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 4)) read (lift point)
      (mfderiv 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) lift point vec) = vec :=
    DFunLike.congr_fun (chain.symm.trans derivative) vec
  intro first second same
  exact (recover first).symm.trans ((congrArg (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 4)) read (lift point)) same).trans (recover second))

theorem physical_schauder_patch_ray_rank : Cartan.Spec.physical_schauder_patch_ray_rank := by
  intro dim center normal tube patch
  obtain ⟨param, embedding, image, _, normalReg, _, tubeRank⟩ := tube.parametrization
  have ambientImage : range (fun foot => (param foot).val) = PhysicalDistanceSchauder.centerSet dim center := by
    rw [show range (fun foot => (param foot).val) = Subtype.val '' range param from range_comp .., image]
    rfl
  obtain ⟨lift, liftData⟩ := patch_source_lift embedding ambientImage patch
  constructor
  · intro point inside
    have regular := normalReg.contMDiffAt.comp point ((liftData point inside).2.1.of_le (by decide : (3 : ℕ∞ω) ≤ 4))
    apply (contMDiffAt_iff_contDiffAt.mp regular).contDiffWithinAt.congr
    · intro pos member
      exact congrArg normal (liftData pos member).1.symm
    · exact congrArg normal (liftData point inside).1.symm
  · intro point inside height small
    let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let ray := PhysicalSignedTube.rayMap param normal
    let lifted := Prod.map lift (id : ℝ → ℝ)
    have posReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 (fun foot => (param foot).val) :=
      (contMDiff_coe_sphere (n := dim + 5)).comp (embedding.contMDiff.of_le (by decide))
    have rayReg : ContMDiff ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6)) 3 ray :=
      ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (posReg.comp contMDiff_fst)).add
        ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalReg.comp contMDiff_fst))
    have firstDiff := (liftData point inside).2.1.mdifferentiableAt (by decide)
    have secondDiff := mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := height)
    have liftDiff : MDifferentiableAt (𝓘(ℝ, Vec (dim + 4)).prod 𝓘(ℝ, ℝ))
        ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) lifted (point, height) := firstDiff.prodMap secondDiff
    have rayDiff := rayReg.mdifferentiableAt (x := lifted (point, height)) (by decide)
    apply patch_ray_rank_of_joint (rayDiff.comp (point, height) liftDiff)
    · rw [mfderiv_comp (point, height) rayDiff liftDiff]
      apply (tubeRank (lift point, height) ⟨mem_univ _, small.1.le, small.2.le⟩).comp
      rw [show lifted = Prod.map lift id from rfl, mfderiv_prodMap firstDiff secondDiff, mfderiv_id]
      intro first second same
      change (mfderiv 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) lift point first.1, first.2) =
        (mfderiv 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) lift point second.1, second.2) at same
      exact Prod.ext ((liftData point inside).2.2 (Prod.mk.inj same).1) (Prod.mk.inj same).2
    · filter_upwards [Metric.isOpen_ball.mem_nhds inside] with pos member
      intro angle
      change Round.normalPoint (param (lift pos)).val (normal (param (lift pos)).val) angle = _
      rw [(liftData pos member).1]

end Cartan.Proof
