import Cartan.Lib.MeridianSweepDifferential
import Cartan.Lib.MeridianProductChartMass

noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace Cartan.MeridianChartColumns

open Round MeridianProductChartMass MeridianAngularSampling FoldedEndpointOrbits PhysicalChamberForms

def siteDirection (index : Fin 2) : ℝ × ℝ := if index = 0 then (1, 0) else (0, 1)

theorem site_rate {field : Field (Vec 4)} {site : ℝ × ℝ} (diff : DifferentiableAt ℝ (uncurry field) site) (index : Fin 2) :
    fderiv ℝ (uncurry field) site (siteDirection index) = derivAxis index field site.1 site.2 := by
  fin_cases index
  · have line := (hasDerivAt_id site.1).prodMk (hasDerivAt_const site.1 site.2)
    exact (diff.hasFDerivAt.comp_hasDerivAt site.1 line).deriv.symm
  · have line := (hasDerivAt_const site.2 site.1).prodMk (hasDerivAt_id site.2)
    exact (diff.hasFDerivAt.comp_hasDerivAt site.2 line).deriv.symm

theorem coordinates_left {dim : ℕ} (index : Fin dim) :
    productCoordinates dim (axis (index.castAdd 2)) = (axis index, 0) := by
  have joinEq : axis (index.castAdd 2) = join (axis index) (0 : Vec 2) := by
    ext pos
    refine Fin.addCases (fun slot => ?_) (fun slot => ?_) pos <;> simp [axis, join, PiLp.single_apply]
    intro equal
    have vals := congrArg Fin.val equal
    simp at vals; omega
  rw [joinEq]
  change ((split dim 2 (join _ _)).fst, siteCoordinates (split dim 2 (join _ _)).snd) = _
  rw [Polar.split_join_vectors]; simp

theorem coordinates_right (dim : ℕ) (index : Fin 2) :
    productCoordinates dim (axis (index.natAdd dim)) = (0, siteDirection index) := by
  have joinEq : axis (index.natAdd dim) = join (0 : Vec dim) (axis index) := by
    ext pos
    refine Fin.addCases (fun slot => ?_) (fun slot => ?_) pos <;> simp [axis, join, PiLp.single_apply]
    intro equal
    have vals := congrArg Fin.val equal
    simp at vals; omega
  rw [joinEq]
  change ((split dim 2 (join _ _)).fst, siteCoordinates (split dim 2 (join _ _)).snd) = _
  rw [Polar.split_join_vectors]
  fin_cases index <;> exact Prod.ext rfl (Prod.ext (by norm_num [siteCoordinates, axis, siteDirection, PiLp.single_apply])
    (by norm_num [siteCoordinates, axis, siteDirection, PiLp.single_apply]))

theorem joint_rate {dim dom : ℕ} {field : Field (Vec 4)} (regular : RegularMeridian field)
    {chart : Vec dom → Vec (dim+5)} {pos : Vec (dom+2)}
    (valid : (productCoordinates dom pos).2 ∈ chamber)
    (diff : DifferentiableAt ℝ chart (productCoordinates dom pos).1) (direction : Vec (dom + 2)) :
    fderiv ℝ (chartOf (sweep dim field) chart) pos direction =
      fderiv ℝ (uncurry sample) (uncurry field (productCoordinates dom pos).2, chart (productCoordinates dom pos).1)
        (fderiv ℝ (uncurry field) (productCoordinates dom pos).2 (productCoordinates dom direction).2,
        fderiv ℝ chart (productCoordinates dom pos).1 (productCoordinates dom direction).1) := by
  let coords := productCoordinates dom
  let first := (ContinuousLinearMap.fst ℝ (Vec dom) (ℝ × ℝ)).comp coords.toContinuousLinearMap
  let second := (ContinuousLinearMap.snd ℝ (Vec dom) (ℝ × ℝ)).comp coords.toContinuousLinearMap
  have meridian : DifferentiableAt ℝ (uncurry field) (second pos) := (regular _ _ valid).1.differentiableAt (by simp)
  have pair := (meridian.hasFDerivAt.comp pos second.hasFDerivAt).prodMk (diff.hasFDerivAt.comp pos first.hasFDerivAt)
  have formula := ((sample_smooth dim).differentiable (by simp) _).hasFDerivAt.comp pos pair
  exact DFunLike.congr_fun formula.fderiv direction

theorem angular_column {dim dom : ℕ} {field : Field (Vec 4)} (regular : RegularMeridian field)
    {chart : Vec dom → Vec (dim+5)} {pos : Vec (dom+2)} (valid : (productCoordinates dom pos).2 ∈ chamber)
    (diff : DifferentiableAt ℝ chart (productCoordinates dom pos).1) (index : Fin dom) :
    first (chartOf (sweep dim field) chart) pos (index.castAdd 2) =
      fderiv ℝ (uncurry sample) (uncurry field (productCoordinates dom pos).2, chart (productCoordinates dom pos).1)
        (0, first chart (productCoordinates dom pos).1 index) := by
  rw [first, joint_rate regular valid diff, coordinates_left, map_zero]; rfl

theorem site_column {dim dom : ℕ} {field : Field (Vec 4)} (regular : RegularMeridian field)
    {chart : Vec dom → Vec (dim+5)} {pos : Vec (dom+2)} (valid : (productCoordinates dom pos).2 ∈ chamber)
    (diff : DifferentiableAt ℝ chart (productCoordinates dom pos).1) (index : Fin 2) :
    let site := (productCoordinates dom pos).2
    first (chartOf (sweep dim field) chart) pos (index.natAdd dom) =
      fderiv ℝ (uncurry sample) (uncurry field site, chart (productCoordinates dom pos).1)
        (derivAxis index field site.1 site.2, 0) := by
  dsimp only
  rw [first, joint_rate regular valid diff, coordinates_right, map_zero, site_rate ((regular _ _ valid).1.differentiableAt (by simp))]

end Cartan.MeridianChartColumns
