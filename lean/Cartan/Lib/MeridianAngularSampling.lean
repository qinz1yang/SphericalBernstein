import Cartan.Lib.MeridianAngularFiber
import Cartan.Lib.PhysicalBaseQuadraticRecovery
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.MeridianAngularSampling

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests MeridianAngularFiber
open PhysicalBaseQuadraticRecovery FoldedEndpointOrbits PhysicalChamberForms

def sample {dim : ℕ} (point : Vec 4) (angle : Vec (dim + 5)) : Vec (dim + 6) :=
  let blocks := sourceCoords dim angle
  (targetCoords dim).symm (point 2 • blocks.1, mix (point 0) (point 1) blocks.2, point 3)

def sweep (dim : ℕ) (field : Field (Vec 4)) (input : (ℝ × ℝ) × Vec (dim + 5)) :=
  sample (field input.1.1 input.1.2) input.2

theorem sample_smooth (dim : ℕ) : ContDiff ℝ ∞ (uncurry (sample (dim := dim))) := by
  have blocks := (sourceCoords dim).contDiff.comp (contDiff_snd (E := Vec 4) (n := ∞))
  change ContDiff ℝ ∞ ((targetCoords dim).symm ∘ fun pos : Vec 4 × Vec (dim + 5) =>
    (pos.1 2 • (sourceCoords dim pos.2).1, mix (pos.1 0) (pos.1 1) (sourceCoords dim pos.2).2, pos.1 3))
  apply (targetCoords dim).symm.contDiff.comp
  exact (((EuclideanSpace.proj (2 : Fin 4)).contDiff.comp contDiff_fst).smul blocks.fst).prodMk
    (((((EuclideanSpace.proj (0 : Fin 4)).contDiff.comp contDiff_fst).smul blocks.snd).add
      (((EuclideanSpace.proj (1 : Fin 4)).contDiff.comp contDiff_fst).smul (quadratic_smooth.comp blocks.snd))).prodMk
      ((EuclideanSpace.proj (3 : Fin 4)).contDiff.comp contDiff_fst))

theorem sweep_smooth {dim : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field)
    (site : ℝ × ℝ) (member : site ∈ chamber) (angle : Vec (dim + 5)) :
    ContDiffAt ℝ 2 (sweep dim field) (site, angle) := by
  change ContDiffAt ℝ 2 (uncurry sample ∘ fun pos : (ℝ × ℝ) × Vec (dim+5) =>
    (uncurry field pos.1, pos.2)) (site, angle)
  apply ((sample_smooth dim).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp
  have hfield : ContDiffAt ℝ 2 (uncurry field) site := (reg _ _ member).1
  exact (hfield.comp (site, angle) contDiffAt_fst).prodMk contDiffAt_snd

def angleOf {dim : ℕ} (axis : Vec dim) (rotation : Rotation) :=
  (sourceCoords dim).symm (axis, plane rotation (1, 0))

theorem angleOf_mem {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) (rotation : Rotation) :
    angleOf axis rotation ∈ angles dim := by
  change sourceCoords dim ((sourceCoords dim).symm _) ∈ _ ×ˢ flags
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨mem_sphere_zero_iff_norm.mpr unit, flag_iff.mpr ⟨rotation, rfl⟩⟩

theorem angle_rep {dim : ℕ} {angle : Vec (dim + 5)} (member : angle ∈ angles dim) :
    ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Rotation, angle = angleOf axis rotation := by
  obtain ⟨rotation, eqn⟩ := flag_iff.mp member.2
  exact ⟨_, mem_sphere_zero_iff_norm.mp member.1, rotation, (sourceCoords dim).injective
    (by rw [angleOf, ContinuousLinearEquiv.apply_symm_apply]; exact Prod.ext rfl eqn)⟩

theorem sample_angleOf {dim : ℕ} (point : Vec 4) (axis : Vec dim) (rotation : Rotation) :
    sample point (angleOf axis rotation) = placed rotation axis point := by
  apply (targetCoords dim).injective
  rw [sample, angleOf, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    placed_blocks, mix_plane]
  simp [plane]

theorem sample_norm {dim : ℕ} (point : Vec 4) {angle : Vec (dim + 5)} (member : angle ∈ angles dim) :
    ‖sample point angle‖ = ‖point‖ := by
  obtain ⟨axis, unit, rotation, rfl⟩ := angle_rep member
  rw [sample_angleOf]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using placed_inner rotation axis unit point point

theorem orbit_image {dim : ℕ} {point : Vec 4} (unit : ‖point‖ = 1) :
    sample point '' angles dim = Subtype.val '' Folded.meridianOrbit dim point := by
  ext value
  constructor
  · rintro ⟨angle, member, rfl⟩
    let spherePoint : Sphere (dim + 5) := ⟨sample point angle, mem_sphere_zero_iff_norm.mpr ((sample_norm point member).trans unit)⟩
    refine ⟨spherePoint, ?_, rfl⟩
    obtain ⟨axis, axial, rotation, eqn⟩ := angle_rep member
    exact ⟨axis, axial, rotation, (congrArg (sample point) eqn).trans (sample_angleOf point axis rotation)⟩
  · rintro ⟨spherePoint, ⟨axis, axial, rotation, eqn⟩, rfl⟩
    exact ⟨_, angleOf_mem axial rotation, (sample_angleOf point axis rotation).trans eqn.symm⟩

theorem gap_determinant (point : Vec 4) :
    determinant 1 0 (point 0) (point 1) = ∏ index, gap point.ofLp index := by
  simp [determinant, gap, Fin.prod_univ_three]
  ring_nf
  norm_num

theorem sample_injOn {dim : ℕ} {point : Vec 4} (axisPos : 0 < point 2)
    (gapPos : ∀ index, 0 < gap point.ofLp index) : InjOn (sample point) (angles dim) := by
  intro left leftMem right rightMem eqn
  obtain ⟨axis, _, rotation, rfl⟩ := angle_rep leftMem
  obtain ⟨other, _, spin, rfl⟩ := angle_rep rightMem
  let den := determinant 1 0 (point 0) (point 1)
  have nz : den ≠ 0 := by
    rw [show den = _ from gap_determinant point]
    exact (Finset.prod_pos (fun index _ => gapPos index)).ne'
  have back (rot : Rotation) := unmix_plane rot (point 0) (point 1) 1 0 1 0 den
    (by norm_num) (by norm_num) rfl nz
  have blocks := congrArg (targetCoords dim) eqn
  simp only [sample, angleOf, ContinuousLinearEquiv.apply_symm_apply] at blocks
  have ax := congrArg Prod.fst blocks
  have mat := congrArg (fun parts : Vec dim × Vec 5 × ℝ => parts.2.1) blocks
  have recovered := congrArg (unmix 1 (point 0) (point 1) den) mat
  exact congrArg (sourceCoords dim).symm (Prod.ext ((smul_right_injective _ axisPos.ne') ax)
    ((back rotation).symm.trans (recovered.trans (back spin))))

theorem sweep_image {dim : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field) :
    sweep dim field '' (chamber ×ˢ angles dim) = Round.inSpace (positiveSamples dim field) := by
  ext value
  constructor
  · rintro ⟨⟨site, angle⟩, ⟨member, inside⟩, rfl⟩
    obtain ⟨spherePoint, orbit, eqn⟩ := (orbit_image (dim := dim) (reg _ _ member).2.1) ▸
      (show sample (field site.1 site.2) angle ∈ sample (field site.1 site.2) '' angles dim from ⟨angle, inside, rfl⟩)
    exact ⟨spherePoint, ⟨site.1, site.2, member, orbit⟩, eqn⟩
  · rintro ⟨spherePoint, ⟨beta, label, member, orbit⟩, rfl⟩
    have hit : spherePoint.val ∈ Subtype.val '' Folded.meridianOrbit dim (field beta label) := ⟨_, orbit, rfl⟩
    rw [← orbit_image (reg _ _ member).2.1] at hit
    obtain ⟨angle, inside, eqn⟩ := hit
    exact ⟨((beta, label), angle), ⟨member, inside⟩, eqn⟩

theorem sweep_injOn {dim : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (field site.1 site.2))) :
    InjOn (sweep dim field) (chamber ×ˢ angles dim) := by
  rintro ⟨site, left⟩ ⟨hs, hl⟩ ⟨other, right⟩ ⟨ho, hr⟩ eqn
  change sample (field site.1 site.2) left = sample (field other.1 other.2) right at eqn
  have source : sample (field site.1 site.2) left ∈ Subtype.val '' Folded.meridianOrbit dim (field site.1 site.2) := by
    rw [← orbit_image (reg _ _ hs).2.1]; exact ⟨left, hl, rfl⟩
  have target : sample (field site.1 site.2) left ∈ Subtype.val '' Folded.meridianOrbit dim (field other.1 other.2) := by
    rw [eqn, ← orbit_image (reg _ _ ho).2.1]; exact ⟨right, hr, rfl⟩
  obtain ⟨first, orbit, valEq⟩ := source
  obtain ⟨second, next, otherEq⟩ := target
  have same : first = second := Subtype.ext (valEq.trans otherEq.symm)
  have sites : site = other := distinct.elim_set hs ho first orbit (same ▸ next)
  subst other
  exact Prod.ext rfl (sample_injOn (reg _ _ hs).2.2.2.1 (reg _ _ hs).2.2.2.2 hl hr eqn)

end Cartan.MeridianAngularSampling
