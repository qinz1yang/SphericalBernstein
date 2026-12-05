import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.RoundConstraintJets

noncomputable section

open Filter Set
open scoped Topology ContDiff
open Cartan.Round Cartan.Axial

namespace Cartan.AxialLiftChartDensity

theorem frequently_nonzero_front {front back rank : ℕ} (hdim : back < rank)
    {chart : Space rank → Space (front + back)} {base : Space rank}
    (hdiff : DifferentiableAt ℝ chart base) (hinj : Function.Injective (fderiv ℝ chart base)) :
    ∃ᶠ coord in 𝓝 base, ∃ index : Fin front, chart coord (Fin.castAdd back index) ≠ 0 := by
  classical
  by_contra hnot
  have hzero := not_frequently.mp hnot
  let derivMap := (fderiv ℝ chart base).toLinearMap
  let restrictBack : Space rank →ₗ[ℝ] (Fin back → ℝ) := LinearMap.pi fun index =>
    (EuclideanSpace.projₗ (𝕜 := ℝ) (Fin.natAdd front index)).comp derivMap
  have hzero_front (index : Fin front) (vec : Space rank) :
      (derivMap vec) (Fin.castAdd back index) = 0 := by
    let coordMap := EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd back index)
    refine derivative_of_local_constant (value := 0) (coordMap.hasFDerivAt.comp base hdiff.hasFDerivAt) ?_ vec
    filter_upwards [hzero] with param hparam
    exact not_ne_iff.mp (fun hne => hparam ⟨index, hne⟩)
  have hinjBack : Function.Injective restrictBack := by
    apply (injective_iff_map_eq_zero _).mpr
    intro vec hvec
    apply hinj
    rw [map_zero]
    apply PiLp.ext
    intro index
    refine Fin.addCases (fun idx => ?_) (fun idx => ?_) index
    · exact hzero_front idx vec
    · exact congrFun hvec idx
  have hle := LinearMap.finrank_le_finrank_of_injective hinjBack
  simp at hle
  omega

theorem frequently_positive_source {dim : ℕ} (hdim : 4 ≤ dim) {surface : Set (Sphere 6)}
    {chart : Space (dim + 4) → Space (dim + 6)} {base : Space (dim + 4)}
    {domain : Set (Space (dim + 4))} (hb : base ∈ domain)
    (hparam : ParametrizesOn (inSpace (lift dim surface)) chart domain) :
    ∃ᶠ coord in 𝓝 base, coord ∈ domain ∧ ∃ point ∈ positivePart surface,
      ∃ direction : Space dim, ‖direction‖ = 1 ∧ chart coord = liftPoint (parameter dim) point direction := by
  obtain ⟨hopen, hsmooth, hinj, _, neighborhood, _, himage⟩ := hparam
  have hdiff := (hsmooth.contDiffAt (hopen.mem_nhds hb)).differentiableAt (by simp)
  have hfreq := frequently_nonzero_front (by omega : 6 < dim + 4) hdiff (hinj base hb)
  apply (hfreq.and_eventually (hopen.mem_nhds hb)).mono
  rintro coord ⟨⟨idx, hidx⟩, hc⟩
  have hmem : chart coord ∈ chart '' domain := ⟨coord, hc, rfl⟩
  rw [himage] at hmem
  obtain ⟨target, ⟨point, hp, hh, direction, hw, heq⟩, htarget⟩ := hmem.1
  have hchart := htarget.symm.trans heq
  refine ⟨hc, point, ⟨hp, lt_of_le_of_ne hh ?_⟩, direction, hw, hchart⟩
  intro hzero
  apply hidx
  simp [hchart, liftPoint, hzero.symm, Round.join]

end Cartan.AxialLiftChartDensity
