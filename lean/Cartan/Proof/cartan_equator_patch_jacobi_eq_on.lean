import Cartan.Spec.cartan_equator_patch_jacobi_eq_on
import Cartan.Lib.EquatorLatitudeCompactCharts
import Cartan.Lib.CompactRegularPatchArea
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

/-- The frozen patch Jacobi value only depends on the germ of the pulled back height at the base. -/
theorem cartan_equator_patch_jacobi_eq_on_jacobi_congr {dim amb : ℕ}
    (chart : Cartan.Round.Space dim → Cartan.Round.Space amb) (base : Cartan.Round.Space dim)
    (normal : Cartan.Round.Space amb) {height₁ height₂ : Cartan.Round.Space dim → ℝ}
    (hev : height₁ =ᶠ[𝓝 base] height₂) :
    Cartan.Round.jacobi chart base normal height₁ = Cartan.Round.jacobi chart base normal height₂ := by
  have hd : fderiv ℝ height₁ =ᶠ[𝓝 base] fderiv ℝ height₂ := hev.fderiv
  have hfirst : ∀ index, Cartan.Round.first height₁ base index =
      Cartan.Round.first height₂ base index := by
    intro index
    simp only [Cartan.Round.first, hev.fderiv_eq]
  have hsecond : ∀ row col, Cartan.Round.second height₁ base row col =
      Cartan.Round.second height₂ base row col := by
    intro row col
    have hcol : (fun point => Cartan.Round.first height₁ point col) =ᶠ[𝓝 base]
        (fun point => Cartan.Round.first height₂ point col) := by
      filter_upwards [hd] with point hpoint
      simp only [Cartan.Round.first, hpoint]
    show fderiv ℝ (fun point => Cartan.Round.first height₁ point col) base (Cartan.Round.axis row) =
      fderiv ℝ (fun point => Cartan.Round.first height₂ point col) base (Cartan.Round.axis row)
    rw [hcol.fderiv_eq]
  have hval : height₁ base = height₂ base := hev.eq_of_nhds
  simp only [Cartan.Round.jacobi, Cartan.Round.laplace, hfirst, hsecond, hval]

theorem cartan_equator_patch_jacobi_eq_on : Cartan.Spec.cartan_equator_patch_jacobi_eq_on := by
  intro k first second base hEq point hpoint
  have hat := Cartan.CompactRegularPatchArea.chosen_at
    (Cartan.EquatorLatitudeArea.regular_equator k) hpoint
  have hev : (first ∘ (Cartan.Round.patchAt (k + 4) base point).chart) =ᶠ[𝓝
      (Cartan.Round.patchAt (k + 4) base point).base]
      (second ∘ (Cartan.Round.patchAt (k + 4) base point).chart) := by
    filter_upwards [hat.locally_mem] with coord hcoord
    exact hEq hcoord
  exact cartan_equator_patch_jacobi_eq_on_jacobi_congr _ _ _ hev

end Cartan.Proof
