import Cartan.Lib.PhysicalChamberGramTransfer
import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalSignedChamberIndex

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalTrialQuadrature PhysicalChamberCoreDensity
open PhysicalDistanceMassForms (signedHeights)

def restriction (dim : ℕ) (center : PhysicalCenter) : signedHeights dim center →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun field := chamber.indicator (Function.uncurry (sectionHeight dim center field.val))
  map_add' := by
    intro first second
    funext point
    by_cases member : point ∈ chamber <;> simp [member, sectionHeight, Function.uncurry]
  map_smul' := by
    intro scale field
    funext point
    by_cases member : point ∈ chamber <;> simp [member, sectionHeight, Function.uncurry]

abbrev Fields (dim : ℕ) (center : PhysicalCenter) := LinearMap.range (restriction dim center)

abbrev restrict (dim : ℕ) (center : PhysicalCenter) := (restriction dim center).rangeRestrict

theorem restrict_germ {dim : ℕ} {center : PhysicalCenter} (field : signedHeights dim center)
    {point : ℝ × ℝ} (member : point ∈ chamber) : (restrict dim center field).val =ᶠ[𝓝 point]
    Function.uncurry (sectionHeight dim center field.val) := by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
  exact indicator_of_mem harg _

theorem center_zero_of_restrict_zero {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (field : signedHeights dim center) (zero : restrict dim center field = 0) :
    ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), field.val point = 0 := by
  apply PhysicalHeightSection.height_eq_zero_of_interior tube field.property
  intro beta label member
  have eqg := restrict_germ field (point := (beta, label)) member
  rw [zero] at eqg
  exact eqg.self_of_nhds.symm

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)

include tube in
theorem field_differentiable (field : Fields dim center) {point : ℝ × ℝ} (member : point ∈ chamber) :
    DifferentiableAt ℝ field.val point := by
  obtain ⟨height, equal⟩ := field.property
  have localEq : field.val =ᶠ[𝓝 point] Function.uncurry (sectionHeight dim center height.val) := by
    rw [← equal]
    exact restrict_germ _ member
  have signed : SignedC2 dim center height.val := height.property
  apply DifferentiableAt.congr_of_eventuallyEq _ localEq
  exact (signed.regular.differentiable (by decide) _).comp point (((Polar.contDiff_sectionPoint dim).differentiable
    (by decide) _).comp point ((PhysicalSectionRealization.section_contDiffAt tube member).differentiableAt (by decide)))

include tube in
theorem field_approximation (dim_ge : 2 ≤ dim) (field : Fields dim center) :
    Nonempty (Approximation dim field.val) := by
  obtain ⟨height, equal⟩ := field.property
  obtain ⟨approx⟩ := signed_density dim_ge tube height.property
  have agrees (point : ℝ × ℝ) (member : point ∈ chamber) :
      field.val =ᶠ[𝓝 point] Function.uncurry (sectionHeight dim center height.val) := by
    rw [← equal]
    exact restrict_germ _ member
  refine ⟨⟨approx.testsAt, approx.smooth, ?_, ?_, approx.majorant, approx.integrable, approx.bound⟩⟩
  · intro point member
    rw [(agrees point member).self_of_nhds]
    exact approx.values point member
  · intro point member axis
    rw [PhysicalTrialCoreFunctions.equal_jet (agrees point member)]
    exact approx.jets point member axis

def value (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (field : Fields dim center) : ℝ :=
  integral (pair dim center alpha shift field.val field.val)

include tube bounds in
theorem index_cap (dim_ge : 2 ≤ dim) (alpha shift : ℝ) {count : ℕ}
    (cap : Spectral.IndexAtMost (form dim center alpha shift) count) :
    Spectral.IndexAtMost (value dim center alpha shift) count := by
  classical
  intro bad
  obtain ⟨coords, negative⟩ := Proof.DenseFaceTrial.map_of_plane _ bad
  let basis := fun slot : Fin (count + 1) => coords (fun index => if slot = index then 1 else 0)
  let family := fun slot => (basis slot).val
  apply cap
  apply PhysicalChamberGramTransfer.plane_of_negative_gram dim_ge bounds alpha shift family
    (fun slot => (field_approximation tube dim_ge (basis slot)).some)
  intro coeff unit
  let seq := fun slot => (field_approximation tube dim_ge (basis slot)).some
  have expansion := PhysicalChamberGramTransfer.gram_expansion family coeff
    (fun point member slot => field_differentiable tube (basis slot) member)
    (fun first second => (mixed_convergence dim_ge bounds alpha shift (seq first) (seq second)).2.1)
  have linear : (∑ slot, coeff slot • family slot) = (coords coeff).val := by
    change (∑ slot, coeff slot • (basis slot).val) = _
    rw [show coords coeff = ∑ slot, coeff slot • basis slot from LinearMap.pi_apply_eq_sum_univ coords coeff]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [← expansion.2, linear]
  exact negative coeff (by rintro rfl; simp at unit)

include tube bounds in
theorem lower_plane (dim_ge : 2 ≤ dim) (alpha shift : ℝ) {count : ℕ}
    (realized : ∀ test : tests, test.val ∈ Fields dim center)
    (trial : Spectral.HasNegativePlane (form dim center alpha shift) count) :
    Spectral.HasNegativePlane (value dim center alpha shift) count := by
  let inclusion := tests.subtype.codRestrict (Fields dim center) realized
  have identical (test : tests) : value dim center alpha shift (inclusion test) = form dim center alpha shift test := by
    obtain ⟨approx⟩ := field_approximation tube dim_ge (inclusion test)
    have integrable := (mixed_convergence dim_ge bounds alpha shift approx approx).2.1
    exact (integral_eq integrable).trans (PhysicalChamberGramTransfer.form_diagonal _ _ test).symm
  obtain ⟨coords, negative⟩ := Proof.DenseFaceTrial.map_of_plane _ trial
  refine Proof.DenseFaceTrial.plane_of_map _ ?_ (inclusion.comp coords) ?_
  · rw [← inclusion.map_zero, identical]
    simp [form, quadratic, derivAxis, chamberIntegral]
  · intro coeff hne
    rw [LinearMap.comp_apply, identical]
    exact negative coeff hne

end Cartan.PhysicalSignedChamberIndex
