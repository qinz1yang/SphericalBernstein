import Cartan.Spec.round_signed_prescribed_implicit_graph
import Cartan.Spec.round_closed_surface_cutoff_retraction
import Cartan.Spec.round_signed_third_jet_holder_lift
import Cartan.Spec.round_signed_graph_residual_derivative
import Cartan.Spec.round_signed_holder_jacobi_isomorphism
import Cartan.Spec.round_signed_holder_graph_bootstrap
import Cartan.Spec.round_holder_graph_compact_image

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Glue

theorem round_signed_prescribed_implicit_graph :
    Cartan.Spec.round_closed_surface_cutoff_retraction →
    Cartan.Spec.round_signed_third_jet_holder_lift →
    Cartan.Spec.round_signed_graph_residual_derivative →
    Cartan.Spec.round_signed_holder_jacobi_isomorphism →
    Cartan.Spec.round_signed_holder_graph_bootstrap →
    Cartan.Spec.round_holder_graph_compact_image →
    Cartan.Spec.round_signed_prescribed_implicit_graph := by
  intro retract liftTrace calculus jacobiInverse bootstrap graphImages dim surface normal force time
    signed signedForce base kernel tolerance positive
  obtain ⟨collar⟩ := retract dim _ signed.closed
  obtain ⟨residual, regular, action, zeros⟩ := calculus dim _ normal force time signed signedForce collar
  have invertible := jacobiInverse dim _ normal force time signed signedForce kernel collar _ action
  have orderNe : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let realRoot : ℝ → collar.sections 2 := regular.implicitFunction orderNe invertible
  let root : unitInterval → collar.sections 2 := fun next => realRoot (next : ℝ)
  have rootBase : root time = 0 := regular.implicitFunction_apply_self orderNe invertible
  have realCont : ContinuousAt realRoot (time : ℝ) := (regular.contDiffAt_implicitFunction orderNe invertible).continuousAt
  have castCont : ContinuousAt (fun next : unitInterval => (next : ℝ)) time := continuous_subtype_val.continuousAt
  have rootCont : ContinuousAt root time := realCont.comp castCont
  have rootLimit : Tendsto root (𝓝 time) (𝓝 0) := rootBase ▸ rootCont.tendsto
  have pairLimit : Tendsto (fun next => (next, root next)) (𝓝 time) (𝓝 (time, 0)) :=
    tendsto_id.prodMk_nhds rootLimit
  have realPair : Continuous (fun pair : unitInterval × collar.sections 2 => ((pair.1 : ℝ), pair.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have baseZero : residual ((time : ℝ), 0) = 0 :=
    (zeros.self_of_nhds 0 (fun _ _ => rfl)).2 base
  have solvesReal : ∀ᶠ next : ℝ in 𝓝 (time : ℝ), residual (next, realRoot next) = residual ((time : ℝ), 0) :=
    regular.eventually_apply_implicitFunction orderNe invertible
  have solves : ∀ᶠ next : unitInterval in 𝓝 time, residual ((next : ℝ), root next) = residual ((time : ℝ), 0) :=
    castCont.tendsto.eventually solvesReal
  have uniqueReal : ∀ᶠ pair : ℝ × collar.sections 2 in 𝓝 ((time : ℝ), 0),
      residual pair = residual ((time : ℝ), 0) ↔ realRoot pair.1 = pair.2 :=
    regular.eventually_apply_eq_iff_implicitFunction orderNe invertible
  have unique : ∀ᶠ pair : unitInterval × collar.sections 2 in 𝓝 (time, 0),
      residual ((pair.1 : ℝ), pair.2) = residual ((time : ℝ), 0) ↔ root pair.1 = pair.2 :=
    (realPair.continuousAt (x := (time, 0))).tendsto.eventually uniqueReal
  obtain ⟨smoothRadius, smoothPos, smooth⟩ := bootstrap dim _ normal force signed signedForce collar
  obtain ⟨image, imageBase, imageCont, imageGraph⟩ := graphImages dim surface normal signed.closed signed.unit 2
  refine ⟨fun next => image (root next).val, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun height : collar.sections 2 => image height.val) rootBase).trans imageBase
  · exact imageCont.continuousAt.comp (continuous_subtype_val.continuousAt.comp rootCont)
  · have small : ∀ᶠ next in 𝓝 time, root next ∈ Metric.ball 0 (min tolerance smoothRadius) :=
      rootLimit.eventually (Metric.ball_mem_nhds _ (lt_min positive smoothPos))
    filter_upwards [pairLimit.eventually zeros, solves, small] with next test solution bound
    have size : ‖root next‖ < min tolerance smoothRadius := by simpa using bound
    have equation := (test (collar.rep (root next)) (fun _ _ => rfl)).1 (solution.trans baseZero)
    exact ⟨collar.rep (root next), smooth next _ (lt_min_iff.mp size).2 equation,
      collar.smallJet_of_norm_lt _ (lt_min_iff.mp size).1, equation, imageGraph _⟩
  · have both := zeros.and unique
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at both
    obtain ⟨_, times, fields, fieldsNear, compare⟩ := both
    obtain ⟨cap, capPos, inFields⟩ := Metric.mem_nhds_iff.mp fieldsNear
    obtain ⟨radius, radiusPos, lift⟩ := liftTrace dim _ signed.invariantImage signed.reflectedImage collar cap capPos
    refine ⟨3, radius, radiusPos, ?_⟩
    filter_upwards [times] with next timeNear
    intro offset regularOffset jet equation
    obtain ⟨height, bound, agree⟩ := lift offset regularOffset equation.1 jet
    have near := compare timeNear (inFields (a := height) (by simpa using bound))
    have same : root next = height := near.2.mp (((near.1 offset agree).2 equation).trans baseZero.symm)
    rw [← same] at agree
    exact (SignedNormalHolderChart.graph_eq_of_agree normal agree).trans (imageGraph _).symm

end Cartan.Glue
