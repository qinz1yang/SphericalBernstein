import Cartan.Spec.weak_trace_ball_mollified_data
import Cartan.Spec.weak_trace_ball_coercive_collar_radius
import Cartan.Spec.weak_trace_ball_mollify_principal_preserving_ellipticity
import Cartan.Spec.weak_trace_ball_mollify_scalar_preserving_holder

namespace Cartan.Glue

theorem weak_trace_ball_mollified_data :
    Cartan.Spec.weak_trace_ball_coercive_collar_radius →
    Cartan.Spec.weak_trace_ball_mollify_principal_preserving_ellipticity →
    Cartan.Spec.weak_trace_ball_mollify_scalar_preserving_holder →
    Cartan.Spec.weak_trace_ball_mollified_data := by
  intro chooseRadius mollifyPrincipal mollifyScalar dim _ coeff load loadBound loadJet center centerMem
  obtain ⟨lower, _, lowerPos, elliptic⟩ := coeff.elliptic
  obtain ⟨coeffBound, principalJet, potentialJet, _⟩ := coeff.regular
  let bound := max 0 (max coeffBound loadBound)
  have weaken {target : Type} [NormedAddCommGroup target] [NormedSpace ℝ target]
      {order : ℕ} {inputBound : ℝ} {field : Cartan.Vec dim → target}
      (jet : Cartan.EllipticRegularity.HolderJetBound
        (Cartan.PhysicalSchauderAtlas.ball dim 2) order (1 / 8) inputBound field)
      (leBound : inputBound ≤ bound) : Cartan.EllipticRegularity.HolderJetBound
        (Cartan.PhysicalSchauderAtlas.ball dim 2) order (1 / 8) bound field := by
    refine ⟨jet.regular, fun index indexLe point pointMem =>
      (jet.bounded index indexLe point pointMem).trans leBound, ?_⟩
    intro first firstMem second secondMem
    exact (jet.holder first firstMem second secondMem).trans
      (mul_le_mul_of_nonneg_right leBound (by positivity))
  have coeffLe : coeffBound ≤ bound := le_trans (le_max_left _ _) (le_max_right _ _)
  have loadLe : loadBound ≤ bound := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨radius, radiusPos, inside, collar, absorption⟩ :=
    chooseRadius dim center lower bound centerMem lowerPos (le_max_left _ _)
  obtain ⟨principal, principalSmooth, symmetric, principalElliptic, principalControl,
    principalLimit⟩ := mollifyPrincipal dim coeff center radius lower bound radiusPos collar
      (fun point pointMem direction => (elliptic point pointMem direction).1)
      (weaken principalJet coeffLe)
  obtain ⟨potential, potentialSmooth, potentialControl, potentialLimit⟩ :=
    mollifyScalar dim coeff.potential center radius bound radiusPos collar
      (weaken potentialJet coeffLe)
  obtain ⟨loads, loadSmooth, loadControl, loadLimit⟩ :=
    mollifyScalar dim load center radius bound radiusPos collar (weaken loadJet loadLe)
  let data : ℕ → Cartan.WeakTraceBallApproximation.SmoothData dim := fun index =>
    ⟨principal index, potential index, loads index, principalSmooth index,
      potentialSmooth index, loadSmooth index⟩
  exact ⟨radius, lower, bound, data, radiusPos, lowerPos, inside, absorption,
    ⟨fun index => ⟨symmetric index, principalElliptic index, principalControl index,
      potentialControl index, loadControl index⟩, principalLimit, potentialLimit, loadLimit⟩⟩

end Cartan.Glue
