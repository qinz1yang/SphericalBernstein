import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.SpherePointwiseChordRank

noncomputable section

open Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace Cartan.PhysicalOffsetChordDifferential

open PhysicalTubeTransfer

theorem sphere_differential_of_chords {dim amb : ℕ} {left right : Sphere dim → Vec amb}
    {foot : Sphere dim} {bound : ℝ}
    (regLeft : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec amb) left foot)
    (regRight : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec amb) right foot)
    (compare : ∀ᶠ other in 𝓝 foot, dist (left other) (left foot) ≤ bound * dist (right other) (right foot))
    (vel : TangentSpace (𝓡 dim) foot) :
    ‖mvfderiv (𝓡 dim) left foot vel‖ ≤ bound * ‖mvfderiv (𝓡 dim) right foot vel‖ := by
  let chart := chartAt (Vec dim) foot
  let site := chart foot
  have member : site ∈ chart.target := chart.map_source (mem_chart_source ..)
  have center : chart.symm site = foot := chart.left_inv (mem_chart_source ..)
  have chartDiff := (mdifferentiable_chart (I := 𝓡 dim) foot).symm.mdifferentiableAt member
  have first : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec amb) left (chart.symm site) := center ▸ regLeft
  have second : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec amb) right (chart.symm site) := center ▸ regRight
  have near : Tendsto chart.symm (𝓝 site) (𝓝 foot) := center ▸ chartDiff.continuousAt.tendsto
  have localCompare := SpherePointwiseChordRank.differential_bound
    (first.comp site chartDiff).differentiableAt (second.comp site chartDiff).differentiableAt
    (by simpa only [Function.comp_apply, center] using near.eventually compare)
  have formula (field : Sphere dim → Vec amb)
      (smooth : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec amb) field (chart.symm site)) :
      fderiv ℝ (field ∘ chart.symm) site =
        (mvfderiv (𝓡 dim) field (chart.symm site)).comp (mfderiv (𝓡 dim) (𝓡 dim) chart.symm site) := by
    convert mvfderiv_comp site smooth chartDiff using 1
    rw [mvfderiv_eq_fderiv]; rfl
  rw [formula left first, formula right second] at localCompare
  revert vel
  rw [← center]
  intro vel
  obtain ⟨before, eqBefore⟩ := (mdifferentiable_chart (I := 𝓡 dim) foot).symm.mfderiv_surjective member vel
  have got := localCompare before
  change ‖mvfderiv (𝓡 dim) left (chart.symm site) (mfderiv (𝓡 dim) (𝓡 dim) chart.symm site before)‖ ≤
    bound * ‖mvfderiv (𝓡 dim) right (chart.symm site) (mfderiv (𝓡 dim) (𝓡 dim) chart.symm site before)‖ at got
  rwa [eqBefore] at got

set_option maxHeartbeats 1200000 in
theorem shapeBound_of_dense {dim : ℕ} {parametrize : Parametrization dim} {normal : AmbientField dim}
    (frame : NormalEmbedding 4 3 parametrize normal) {bound : ℝ} {regular : Set (Sphere (dim + 4))}
    (dense : Dense regular) (estimate : ∀ foot ∈ regular, ∀ vel,
      ‖mvfderiv (𝓡 (dim + 4)) (fun base => normal (parametrize base).val) foot vel‖ ≤
        bound * ‖mvfderiv (𝓡 (dim + 4)) (fun base => (parametrize base).val) foot vel‖) :
    ShapeBound parametrize normal bound := by
  let model := 𝓡 (dim + 4)
  let bundle := TangentBundle model (Sphere (dim + 4))
  let pos := fun base => (parametrize base).val
  let nor := normal ∘ pos
  have cont (field : Sphere (dim + 4) → Vec (dim + 6))
      (smooth : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 field) :
      Continuous (fun vec : bundle => ‖mvfderiv model field vec.1 vec.2‖) :=
    ((contMDiff_snd_tangentBundle_modelSpace (Vec (dim + 6)) 𝓘(ℝ, Vec (dim + 6)) (n := 0)).continuous.comp
      (smooth.continuous_tangentMap (by norm_num))).norm
  have smoothPos : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 pos :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp (frame.embedded.contMDiff.of_le (by norm_num))
  let good := {vec : bundle | ‖mvfderiv model nor vec.1 vec.2‖ ≤ bound * ‖mvfderiv model pos vec.1 vec.2‖}
  let baseSet := {vec : bundle | vec.1 ∈ regular}
  have closed : IsClosed good := isClosed_le (cont nor frame.smoothNormal)
    ((continuous_const (y := bound)).mul (cont pos smoothPos))
  have denseBundle : Dense baseSet := dense.preimage (FiberBundle.isOpenMap_proj (Vec (dim + 4))
    (TangentSpace model : Sphere (dim + 4) → Type))
  have subset : baseSet ⊆ good := fun vec member => estimate vec.1 member vec.2
  intro foot vel
  change (⟨foot, vel⟩ : bundle) ∈ good
  exact (closure_minimal subset closed) (a := (⟨foot, vel⟩ : bundle)) (denseBundle _)

theorem eventual_chord_of_differential {domain target : Type*}
    [NormedAddCommGroup domain] [NormedSpace ℝ domain] [FiniteDimensional ℝ domain]
    [NormedAddCommGroup target] [NormedSpace ℝ target] {left right : domain → target} {site : domain}
    (leftDiff : DifferentiableAt ℝ left site) (rightDiff : DifferentiableAt ℝ right site)
    (rank : Function.Injective (fderiv ℝ right site))
    (estimate : ∀ vel, ‖fderiv ℝ left site vel‖ ≤ (133/2) * ‖fderiv ℝ right site vel‖) :
    ∀ᶠ next in 𝓝 site, dist (left next) (left site) ≤ 67 * dist (right next) (right site) := by
  obtain ⟨constant, positive, anti⟩ := (fderiv ℝ right site).toLinearMap.injective_iff_antilipschitz.mp rank
  let eps := 1 / (200 * (constant : ℝ))
  have pos : (0 : ℝ) < constant := positive
  have epsPos : 0 < eps := by dsimp [eps]; positivity
  have scale : eps * (constant : ℝ) = 1/200 := by dsimp [eps]; field_simp
  filter_upwards [leftDiff.hasFDerivAt.isLittleO.bound epsPos, rightDiff.hasFDerivAt.isLittleO.bound epsPos]
    with next hl hr
  let vel := next - site
  let first := fderiv ℝ left site vel
  let second := fderiv ℝ right site vel
  have lower : ‖vel‖ ≤ constant * ‖second‖ := by simpa [second] using anti.le_mul_dist vel 0
  have error : eps * ‖vel‖ ≤ (1/200) * ‖second‖ := by
    simpa only [← mul_assoc, scale] using mul_le_mul_of_nonneg_left lower epsPos.le
  have hl' : ‖left next - left site - first‖ ≤ (1/200) * ‖second‖ := hl.trans error
  have hr' : ‖right next - right site - second‖ ≤ (1/200) * ‖second‖ := hr.trans error
  rw [norm_sub_rev] at hr'
  rw [dist_eq_norm, dist_eq_norm]
  have triangleL := norm_sub_le_norm_sub_add_norm_sub (left next - left site) first 0
  have triangleR := norm_sub_le_norm_sub_add_norm_sub second (right next - right site) 0
  simp only [sub_zero] at triangleL triangleR
  have linear : ‖first‖ ≤ 133/2 * ‖second‖ := estimate vel
  linarith only [triangleL, triangleR, linear, hl', hr', norm_nonneg second]

end Cartan.PhysicalOffsetChordDifferential
