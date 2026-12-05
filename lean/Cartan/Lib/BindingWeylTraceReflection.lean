import Cartan.Lib.BindingWeylSignedJets

noncomputable section

namespace Cartan.BindingWeylTraceReflection

open BindingWeylJetAlgebra BindingWeylSignedJets

def mirror (scale : ℝ) (weight : Coeff) : Coeff := (scale * weight.1, -scale * weight.2)

theorem hess_mirror (radial cubic scale other : ℝ) (item : Jet) (weight : Coeff) :
    hessOn radial (-cubic) (reflected scale item) (mirror other weight) =
      scale * other ^ 2 * hessOn radial cubic item weight := by
  simp only [hessOn, reflected, mirror, pairing]; ring

theorem lap_mirror (radial cubic scale : ℝ) (item : Jet) : lap radial (-cubic) (reflected scale item) =
    scale * lap radial cubic item := by simp only [lap, reflected, pairing]; ring

theorem contract_mirror (radial cubic scale : ℝ) (axial height item : Jet) :
    contract radial (-cubic) (reflected 1 axial) (reflected (-1) height) (reflected scale item) =
      scale * contract radial cubic axial height item := by
  unfold contract
  change (_ * _ - hessOn _ _ _ (mirror 1 axial.grad) - hessOn _ _ _ (mirror (-1) height.grad)) = _
  rw [hess_mirror, hess_mirror, lap_mirror]
  simp [reflected, pairing]; ring

theorem trace_mirror (dim : ℕ) (radial cubic : ℝ) (axial height : Jet) :
    traceValue dim radial (-cubic) (reflected 1 axial) (reflected (-1) height) = -traceValue dim radial cubic axial height := by
  have ha : axialNormal radial (-cubic) (reflected (-1) height) = -axialNormal radial cubic height := by
    simp [axialNormal, reflected, pairing]; ring
  have hh : heightNormal radial (-cubic) (reflected 1 axial) = heightNormal radial cubic axial := by
    simp [heightNormal, reflected, pairing]
  have hp : planeNormal radial (-cubic) (reflected 1 axial) (reflected (-1) height) =
      mirror (-1) (planeNormal radial cubic axial height) := by
    unfold planeNormal; simp only [ha, hh]; simp [reflected, mirror]; ring
  have hdet : determinant radial (-cubic) (reflected 1 axial) (reflected (-1) height) = determinant radial cubic axial height := by
    simp [determinant, reflected, pairing]; ring
  have hnorm : normalSq radial (-cubic) (reflected 1 axial) (reflected (-1) height) = normalSq radial cubic axial height := by
    simp only [normalSq, hp, ha, hh, mirror, pairing]; ring
  unfold traceValue
  rw [hnorm, hdet, ha, hh, hp, contract_mirror, contract_mirror]
  simp only [mirror, reflected, div_eq_mul_inv]; ring

end Cartan.BindingWeylTraceReflection
