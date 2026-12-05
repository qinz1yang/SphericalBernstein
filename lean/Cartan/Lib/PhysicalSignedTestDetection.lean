import Cartan.Lib.InvariantAmbientCutoff
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.RoundReflectionNormalSign

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalSignedTestDetection

open PhysicalDistanceHomotopy PhysicalSignedTube InvariantAmbientCutoff

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

abbrev carrier (dim : ℕ) (center : PhysicalCenter) := Round.inSpace (surface dim center)

structure SignedContinuous (dim : ℕ) (center : PhysicalCenter) (residual : Height dim) : Prop where
  cont : ContinuousOn residual (carrier dim center)
  rotated : ∀ rotation orthogonal point, point ∈ carrier dim center → residual (act rotation orthogonal point) = residual point
  reflected : ∀ point ∈ carrier dim center, residual (reflection dim point) = -residual point

private theorem reflected_mem (tube : SignedTube dim center normal) {point} (member : point ∈ carrier dim center) :
    reflection dim point ∈ carrier dim center := by
  obtain ⟨base, atBase, rfl⟩ := member
  exact ⟨sigma base, tube.reflectedImage ▸ mem_image_of_mem _ atBase, rfl⟩

theorem positive_test (tube : SignedTube dim center normal) {residual : Height dim}
    (data : SignedContinuous dim center residual) {point : Vec (dim + 6)} (member : point ∈ carrier dim center)
    (positive : 0 < residual point) : ∃ test : Height dim, SignedC2 dim center test ∧ 0 < test point ∧
      ∀ loc ∈ carrier dim center, 0 ≤ test loc * residual loc := by
  let domain := carrier dim center
  have compact : IsCompact domain := by
    obtain ⟨parametrize, embedding, covers, _⟩ := tube.parametrization
    change IsCompact (Subtype.val '' surface dim center)
    rw [← covers]
    exact (isCompact_range embedding.isEmbedding.continuous).image continuous_subtype_val
  let topSet := domain ∩ residual ⁻¹' Ici (residual point)
  let bottomSet := domain ∩ residual ⁻¹' Iic 0
  have topCompact : IsCompact topSet := compact.of_isClosed_subset
    (data.cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_Ici) inter_subset_left
  have bottomClosed : IsClosed bottomSet := data.cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_Iic
  have apart : topSet ⊆ bottomSetᶜ := fun _ hi lo => positive.not_ge (hi.2.trans lo.2)
  obtain ⟨width, widthPos, fits⟩ := topCompact.exists_thickening_subset_open bottomClosed.isOpen_compl apart
  let radius := width / 2
  have radiusPos : 0 < radius := half_pos widthPos
  let bump := cutoff topSet radius
  let test := fun loc => bump loc - bump (reflection dim loc)
  have bumpZero (loc) (inside : loc ∈ domain) (low : residual loc ≤ 0) : bump loc = 0 := by
    apply cutoff_zero radiusPos
    rw [show 2 * radius = width by dsimp [radius]; ring]
    exact fun near => fits near ⟨inside, low⟩
  have bumpInv (rotation orthogonal) (loc : Vec (dim + 6)) : bump (act rotation orthogonal loc) = bump loc := by
    let move := (Polar.actLinearIsometry (dim := dim) rotation orthogonal).toLinearIsometryEquiv rfl
    have invariant : move '' domain = domain := tube.invariantImage rotation orthogonal
    have full : move '' topSet = topSet := by
      ext target
      constructor
      · rintro ⟨base, inside, rfl⟩
        refine ⟨invariant ▸ mem_image_of_mem _ inside.1, ?_⟩
        change residual point ≤ residual (act rotation orthogonal base)
        rw [data.rotated _ _ _ inside.1]
        exact inside.2
      · intro inside
        obtain ⟨base, atBase, eqn⟩ : target ∈ move '' domain := invariant.symm ▸ inside.1
        refine ⟨base, ⟨atBase, ?_⟩, eqn⟩
        change residual point ≤ residual base
        rw [← data.rotated rotation orthogonal base atBase, show act rotation orthogonal base = target from eqn]
        exact inside.2
    have change := cutoff_map move topSet radius loc
    rw [full] at change
    exact change
  refine ⟨test, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have reg := (cutoff_smooth topSet radiusPos).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    exact reg.sub (reg.comp (reflection dim).toContinuousLinearEquiv.contDiff)
  · intro rotation orthogonal loc _
    simp only [test, Polar.reflection_act, bumpInv]
  · intro loc _
    dsimp [test]
    rw [RoundReflectionNormalSign.vector_involutive]
    ring
  · have neg := data.reflected _ member
    dsimp [test]
    rw [bumpZero _ (reflected_mem tube member) (by linarith), sub_zero]
    exact cutoff_pos radiusPos ⟨member, le_refl (residual point)⟩
  · intro loc inside
    dsimp [test]
    by_cases pos : 0 ≤ residual loc
    · rw [bumpZero _ (reflected_mem tube inside) (by rw [data.reflected _ inside]; linarith), sub_zero]
      exact mul_nonneg (cutoff_nonneg ..) pos
    · have neg := le_of_not_ge pos
      rw [bumpZero _ inside neg, zero_sub, neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg ..) neg)

theorem detecting_test (tube : SignedTube dim center normal) {residual : Height dim}
    (data : SignedContinuous dim center residual) {point : Vec (dim + 6)} (member : point ∈ carrier dim center)
    (nonzero : residual point ≠ 0) : ∃ test : Height dim, SignedC2 dim center test ∧ 0 < test point * residual point ∧
      ∀ loc ∈ carrier dim center, 0 ≤ test loc * residual loc := by
  rcases nonzero.lt_or_gt with negative | positive
  · have reflected := reflected_mem tube member
    have pos : 0 < residual (reflection dim point) := by rw [data.reflected _ member]; linarith
    obtain ⟨test, signed, positive, sign⟩ := positive_test tube data reflected pos
    exact ⟨test, signed, mul_pos_of_neg_of_neg (by rw [signed.reflected _ member] at positive; linarith) negative, sign⟩
  · obtain ⟨test, signed, pos, sign⟩ := positive_test tube data member positive
    exact ⟨test, signed, mul_pos pos positive, sign⟩

theorem signed_tests_force_trace {Base : Type*} [TopologicalSpace Base] [MeasurableSpace Base] [BorelSpace Base]
    {measure : Measure Base} [measure.IsOpenPosMeasure] {domain : Set Base} (openDomain : IsOpen domain)
    {sample : Base → Vec (dim + 6)} (sampleCont : ContinuousOn sample domain) (maps : MapsTo sample domain (carrier dim center))
    {weight : Base → ℝ} (weightCont : ContinuousOn weight domain) (weightPos : ∀ pos ∈ domain, 0 < weight pos)
    (tube : SignedTube dim center normal) {residual : Height dim} (data : SignedContinuous dim center residual)
    (tested : ∀ test, SignedC2 dim center test → let integrand := fun pos => weight pos * (test (sample pos) * residual (sample pos))
      IntegrableOn integrand domain measure ∧ (∫ pos in domain, integrand pos ∂measure) = 0) :
    ∀ pos ∈ domain, residual (sample pos) = 0 := by
  intro pos member
  by_contra nonzero
  obtain ⟨test, signed, detects, compatible⟩ := detecting_test tube data (maps member) nonzero
  obtain ⟨integrable, zero⟩ := tested test signed
  let integrand := fun point => weight point * (test (sample point) * residual (sample point))
  have nonneg : 0 ≤ᵐ[measure.restrict domain] integrand := by
    filter_upwards [ae_restrict_mem (μ := measure) openDomain.measurableSet] with loc inside
    exact mul_nonneg (weightPos loc inside).le (compatible _ (maps inside))
  have cont : ContinuousOn integrand domain := weightCont.mul
    ((signed.regular.continuous.comp_continuousOn sampleCont).mul (data.cont.comp sampleCont maps))
  have aeZero := (integral_eq_zero_iff_of_nonneg_ae nonneg integrable).mp zero
  have everywhere := Measure.eqOn_open_of_ae_eq aeZero openDomain cont continuousOn_const
  exact (mul_pos (weightPos pos member) detects).ne' (everywhere member)

end Cartan.PhysicalSignedTestDetection
