import Cartan.Lib.PolarEvenRadialGerms
import Cartan.Proof.cartan_even_radial_extension

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.OffBindingRayRadial

variable {Aux : Type*} [NormedAddCommGroup Aux] [NormedSpace ℝ Aux] [FiniteDimensional ℝ Aux]

theorem smooth_norm {dim : ℕ} (positive : 1 ≤ dim) (field : ℝ × Aux → ℝ)
    {axis : Vec dim} {base : Aux} (smooth : ∀ᶠ pos in 𝓝 (‖axis‖, base), ContDiffAt ℝ ∞ field pos)
    (even : ∀ᶠ pos in 𝓝 (‖axis‖, base), field (-pos.1, pos.2) = field pos) :
    ContDiffAt ℝ ∞ (fun pos : Vec dim × Aux => field (‖pos.1‖, pos.2)) (axis, base) := by
  by_cases zero : axis = 0
  · subst axis
    simp only [norm_zero] at smooth even
    let rep : Aux ≃L[ℝ] Vec (Module.finrank ℝ Aux) := toEuclidean
    let pull := fun pos : ℝ × Vec (Module.finrank ℝ Aux) => (pos.1, rep.symm pos.2)
    let pair := fun pos => (field (pull pos), field (pull pos))
    have reg : ContDiff ℝ ∞ pull := contDiff_fst.prodMk (rep.symm.contDiff.comp contDiff_snd)
    have atBase : pull (0, rep base) = (0, base) := by simp [pull]
    have localReg : ∀ᶠ pos in 𝓝 (0, rep base), ContDiffAt ℝ ∞ pair pos := by
      filter_upwards [(reg.continuous.tendsto (0, rep base)).eventually (atBase ▸ smooth)] with pos hpos
      exact (hpos.comp pos reg.contDiffAt).prodMk (hpos.comp pos reg.contDiffAt)
    have equiv := (reg.continuous.tendsto (0, rep base)).eventually (atBase ▸ even)
    have reflected : ∀ᶠ pos in 𝓝 (0, rep base), pair (-pos.1, pos.2) = pair pos := by
      filter_upwards [equiv] with pos equal
      exact Prod.ext equal equal
    have result := PolarEvenRadialGerms.radialPair (Proof.cartan_even_radial_extension dim positive)
      (field := pair) localReg reflected
    have fixed := result.self_of_nhds.fst
    have changed := fixed.comp (0, base) (contDiffAt_fst.prodMk (rep.contDiff.contDiffAt.comp _ contDiffAt_snd))
    simpa [Function.comp_def, pair, pull] using changed
  · exact smooth.self_of_nhds.comp (axis, base) ((contDiffAt_fst.norm ℝ zero).prodMk contDiffAt_snd)

theorem smooth_clock {dim : ℕ} (positive : 1 ≤ dim) (field : ℝ × Aux → ℝ)
    {axis : Vec dim} {base : Aux} (smooth : ∀ᶠ pos in 𝓝 (Real.arsinh ‖axis‖, base), ContDiffAt ℝ ∞ field pos)
    (even : ∀ᶠ pos in 𝓝 (Real.arsinh ‖axis‖, base), field (-pos.1, pos.2) = field pos) :
    ContDiffAt ℝ ∞ (fun pos : Vec dim × Aux => field (Real.arsinh ‖pos.1‖, pos.2)) (axis, base) := by
  let clock := fun pos : ℝ × Aux => (Real.arsinh pos.1, pos.2)
  have reg : ContDiff ℝ ∞ clock := (Real.contDiff_arsinh.comp contDiff_fst).prodMk contDiff_snd
  apply smooth_norm positive (field ∘ clock)
  · filter_upwards [(reg.continuous.tendsto (‖axis‖, base)).eventually smooth] with pos hpos
    exact hpos.comp pos reg.contDiffAt
  · filter_upwards [(reg.continuous.tendsto (‖axis‖, base)).eventually even] with pos eqn
    simpa only [clock, Function.comp_apply, Real.arsinh_neg] using eqn

end Cartan.OffBindingRayRadial
