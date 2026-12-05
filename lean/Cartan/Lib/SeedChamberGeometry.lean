import Cartan.Defs

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.SeedChamberGeometry

private theorem derivative_agrees {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {first second : Field Target} (same : ∀ beta label, interior beta label → first beta label = second beta label)
    (axis : Fin 2) (beta label : ℝ) (inside : interior beta label) :
    derivAxis axis first beta label = derivAxis axis second beta label := by
  by_cases radial : axis = 0
  · simp only [derivAxis, radial, ↓reduceIte]
    exact EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem inside.1).mono
      (fun arg member => same arg label ⟨member, inside.2⟩))
  · simp only [derivAxis, radial, ↓reduceIte]
    exact EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem inside.2).mono
      (fun arg member => same beta arg ⟨inside.1, member⟩))

theorem geometry_eq {first second : Field (Vec 4)}
    (same : ∀ beta label, interior beta label → first beta label = second beta label)
    (dim : ℕ) {beta label : ℝ} (inside : interior beta label) :
    physicalGeometry dim first beta label = physicalGeometry dim second beta label := by
  have velocity (axis : Fin 2) := derivative_agrees same axis beta label inside
  have secondOrder (left right : Fin 2) := derivative_agrees (derivative_agrees same right) left beta label inside
  simp only [physicalGeometry, compactNormal, same beta label inside, velocity, secondOrder]

end Cartan.SeedChamberGeometry
