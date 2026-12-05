import Cartan.Lib.PhysicalChordGauge
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.PhysicalShortGraphSymmetry

open Set

namespace Cartan.PhysicalGraphChamberProfile

open PhysicalChordGauge PhysicalDistanceHomotopy PhysicalSignedTube

def signedOrbit (dim : ℕ) (sample : Vec 4) : Set (Vec (dim + 6)) :=
  {point | ∃ rotation orthogonal,
    let moved := act rotation orthogonal (Polar.sectionPoint dim sample)
    point = moved ∨ point = reflection dim moved}

def principalSet (dim : ℕ) (meridian : Field (Vec 4)) : Set (Vec (dim + 6)) :=
  {point | ∃ beta label, interior beta label ∧ point ∈ signedOrbit dim (meridian beta label)}

def HasProfile (dim : ℕ) (meridian : Field (Vec 4)) (weight : Vec (dim + 6) → ℝ)
    (profile : Field ℝ) : Prop :=
  ∀ beta label, interior beta label → ∀ point ∈ signedOrbit dim (meridian beta label),
    weight point = profile beta label

theorem hasProfile_const (dim : ℕ) (meridian : Field (Vec 4)) (value : ℝ) :
    HasProfile dim meridian (fun _ => value) (fun _ _ => value) :=
  fun _ _ _ _ _ => rfl

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {height : Height dim}

theorem graph_injOn (tube : SignedTube dim center normal)
    (short : ∀ base ∈ Round.inSpace (surface dim center), |height base| < 1 / 1024) :
    InjOn (fun base => Round.normalPoint base (normal base) (height base))
      (Round.inSpace (surface dim center)) := by
  obtain ⟨parametrize, _, image, _, _, injective, _⟩ := tube.parametrization
  have inside (source : Sphere (dim + 4)) : (source, height (parametrize source).val) ∈
      (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024) := by
    have bound := abs_lt.mp (short _ ⟨parametrize source, image ▸ mem_range_self source, rfl⟩)
    exact ⟨mem_univ _, bound.1.le, bound.2.le⟩
  rintro _ ⟨left, hleft, rfl⟩ _ ⟨right, hright, rfl⟩ same
  rw [← image] at hleft hright
  obtain ⟨first, rfl⟩ := hleft
  obtain ⟨second, rfl⟩ := hright
  exact congrArg (fun pair : Sphere (dim + 4) × ℝ => (parametrize pair.1).val)
    (injective (inside first) (inside second) same)

theorem gate_iff_of_profile (tube : SignedTube dim center normal)
    (short : ∀ base ∈ Round.inSpace (surface dim center), |height base| < 1 / 1024)
    (continuous : ContinuousOn (energy dim center normal height) (graphSet dim center normal height))
    (dense : closure (principalSet dim (displacedSection dim center height)) = graphSet dim center normal height)
    (reads : HasProfile dim (displacedSection dim center height) (energy dim center normal height)
      (distanceSquare dim center height)) (radius : ℝ) (nonneg : 0 ≤ radius) :
    Gate dim center height radius ↔ ∀ point ∈ graphSet dim center normal height,
      energy dim center normal height point ≤ radius ^ 2 := by
  have subset : principalSet dim (displacedSection dim center height) ⊆ graphSet dim center normal height :=
    dense ▸ subset_closure
  constructor
  · intro gated point member
    apply ContinuousWithinAt.closure_le (dense.symm ▸ member) ((continuous point member).mono subset)
      (continuousWithinAt_const (b := radius ^ 2))
    rintro other ⟨beta, label, inside, orbit⟩
    exact (reads beta label inside other orbit).trans_le (gated.2 beta label inside)
  · intro bounded
    constructor
    · intro base member
      let plot := fun foot => Round.normalPoint foot (normal foot) (height foot)
      have onGraph : plot base ∈ graphSet dim center normal height := by
        rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
        exact ⟨base, member, rfl⟩
      have lower : (160 * height base) ^ 2 ≤ energy dim center normal height (plot base) := by
        unfold energy
        rw [(graph_injOn tube short).leftInvOn_invFunOn member]
        exact le_add_of_nonneg_left (sq_nonneg _)
      apply (sq_le_sq₀ (by positivity : 0 ≤ 160 * |height base|) nonneg).mp
      simpa only [mul_pow, sq_abs] using lower.trans (bounded _ onGraph)
    · intro beta label inside
      let sample := displacedSection dim center height beta label
      let point := Polar.sectionPoint dim sample
      have orbit : point ∈ signedOrbit dim sample :=
        ⟨1, 1, Or.inl (PhysicalSectionRealization.action_identity point).symm⟩
      exact (reads beta label inside point orbit).symm.trans_le
        (bounded point (subset ⟨beta, label, inside, orbit⟩))

end Cartan.PhysicalGraphChamberProfile
