import Cartan.Lib.PhysicalBaseTurnScalars
import Cartan.Lib.PhysicalBaseQuadraticRecovery

noncomputable section

open Real Set
open scoped ContDiff

namespace Cartan.PhysicalBaseMatrixInverse

open FoldedBindingMatrix PhysicalBaseTurnScalars PhysicalBaseQuadraticRecovery

def recoverMatrix (center : PhysicalCenter) (data : (ℝ × ℝ) × Vec 5) : Vec 5 :=
  let radial := data.1.1
  let cubic := data.1.2
  let coeff := factor center (radial, cubic ^ 2)
  unmix radial (along cubic coeff) (across radial cubic coeff) (gapTerm radial cubic coeff)
    (√(radicand radial cubic coeff) • data.2)

theorem smooth_at_sample {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (beta label : ℝ) (matrix : Vec 5) :
    ContDiffAt ℝ ∞ (recoverMatrix center) ((sin beta ^ 2, sin beta ^ 3 * sin (3 * label)), matrix) := by
  let site : (ℝ × ℝ) × Vec 5 := ((sin beta ^ 2, sin beta ^ 3 * sin (3 * label)), matrix)
  let coeff := fun data : (ℝ × ℝ) × Vec 5 => factor center (data.1.1, data.1.2 ^ 2)
  have hs : site.1.1 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, sin_sq_le_one _⟩
  have hcoeff : ContDiffAt ℝ ∞ coeff site :=
    (factor_smooth bounds (site.1.1, site.1.2 ^ 2) hs).comp (f := fun data : (ℝ × ℝ) × Vec 5 =>
      (data.1.1, data.1.2 ^ 2)) site (by fun_prop)
  have gap : gapTerm site.1.1 site.1.2 (coeff site) ≠ 0 := (gap_positive bounds beta label).ne'
  have root : radicand site.1.1 site.1.2 (coeff site) ≠ 0 := by
    change radicand (sin beta ^ 2) (sin beta ^ 3 * sin (3 * label)) (coeff site) ≠ 0
    rw [radicand_at_angle]; positivity
  have quad := FoldedBindingMatrix.quadratic_smooth
  change ContDiffAt ℝ ∞ (fun data => unmix data.1.1 (along data.1.2 (coeff data))
    (across data.1.1 data.1.2 (coeff data)) (gapTerm data.1.1 data.1.2 (coeff data))
      (√(radicand data.1.1 data.1.2 (coeff data)) • data.2)) site
  unfold unmix
  fun_prop (disch := assumption) [along, across, gapTerm, radicand]

theorem recover_turned {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) (beta label : ℝ) :
    let radius := sin beta
    let wave := sin (3 * label)
    let angle := label + arctan (wave * cos (3 * label) *
      turnField center.baseStretch center.turnStretch center.base (radius ^ 2) (wave ^ 2))
    recoverMatrix center ((radius ^ 2, radius ^ 3 * wave),
      plane rotation (radius * cos angle, radius * sin angle)) =
      plane rotation (radius * cos label, radius * sin label) := by
  let radius := sin beta
  let wave := sin (3 * label)
  let radial := radius ^ 2
  let cubic := radius ^ 3 * wave
  let coeff := factor center (radial, cubic ^ 2)
  let twist := wave * cos (3 * label) * (radial ^ 3 * coeff)
  have gap_eq : gapTerm radial cubic coeff = determinant radial cubic (along cubic coeff) (across radial cubic coeff) := by
    unfold gapTerm determinant along across; ring
  have cancel : √(radicand radial cubic coeff) * cos (arctan twist) = 1 := by
    rw [show radicand radial cubic coeff = 1 + twist ^ 2 from radicand_at_angle radius label coeff, cos_arctan]
    have positive : 0 < √(1 + twist ^ 2) := by positivity
    field_simp
  dsimp only
  rw [factor_at_angle]
  change unmix radial (along cubic coeff) (across radial cubic coeff) (gapTerm radial cubic coeff)
    (√(radicand radial cubic coeff) • plane rotation (radius * cos (label + arctan twist),
      radius * sin (label + arctan twist))) = _
  rw [turned_plane rotation radius label coeff, smul_smul, cancel, one_smul]
  exact unmix_angle rotation _ _ radius label _ gap_eq (gap_positive bounds beta label).ne'

end Cartan.PhysicalBaseMatrixInverse
