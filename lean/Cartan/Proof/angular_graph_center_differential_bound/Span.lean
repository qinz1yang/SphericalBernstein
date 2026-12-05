import Cartan.Lib.MovingAngularTubeJets

noncomputable section

namespace Cartan.AngularCylinder.CenterDifferential

theorem slicePreimage {dim : ℕ} (tangentMap : Vector dim →ₗ[ℝ] Vector (dim + 2))
    (center normal target : Vector (dim + 2)) (injective : Function.Injective tangentMap)
    (unitCenter : ‖center‖ = 1) (unitNormal : ‖normal‖ = 1) (orthog : inner ℝ center normal = 0)
    (perpCenter : ∀ spatial, inner ℝ (tangentMap spatial) center = 0)
    (perpNormal : ∀ spatial, inner ℝ (tangentMap spatial) normal = 0)
    (targetCenter : inner ℝ target center = 0) (targetNormal : inner ℝ target normal = 0) :
    ∃ spatial, tangentMap spatial = target := by
  let total : ℝ × (ℝ × Vector dim) →ₗ[ℝ] Vector (dim + 2) :=
    (LinearMap.toSpanSingleton ℝ _ center).coprod
      ((LinearMap.toSpanSingleton ℝ _ normal).coprod tangentMap)
  have formula (coords : ℝ × (ℝ × Vector dim)) : total coords =
      coords.1 • center + (coords.2.1 • normal + tangentMap coords.2.2) := rfl
  have centerCoord (coords) : inner ℝ (total coords) center = coords.1 := by
    rw [formula]
    have orthog' : inner ℝ normal center = 0 := (real_inner_comm center normal).trans orthog
    simp [inner_add_left, real_inner_smul_left, unitCenter, orthog', perpCenter]
  have normalCoord (coords) : inner ℝ (total coords) normal = coords.2.1 := by
    rw [formula]
    simp [inner_add_left, real_inner_smul_left, unitNormal, orthog, perpNormal]
  have totalInj : Function.Injective total := by
    rintro ⟨first, second, spatial⟩ ⟨first', second', spatial'⟩ equal
    have hfirst := congrArg (fun vel => inner ℝ vel center) equal
    have hsecond := congrArg (fun vel => inner ℝ vel normal) equal
    simp only [centerCoord] at hfirst
    simp only [normalCoord] at hsecond
    subst first'
    subst second'
    simp only [formula, add_right_inj] at equal
    rw [injective equal]
  have ranks : Module.finrank ℝ (ℝ × (ℝ × Vector dim)) =
      Module.finrank ℝ (Vector (dim + 2)) := by
    simp [Module.finrank_prod] <;> omega
  obtain ⟨coords, hcoords⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ranks).mp
    totalInj target
  have zeroFirst : coords.1 = 0 := by rw [← centerCoord, hcoords, targetCenter]
  have zeroSecond : coords.2.1 = 0 := by rw [← normalCoord, hcoords, targetNormal]
  exact ⟨coords.2.2, by simpa [formula, zeroFirst, zeroSecond] using hcoords⟩

end Cartan.AngularCylinder.CenterDifferential
