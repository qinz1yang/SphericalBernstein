import Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane
import Cartan.Spec.cartan_cylinder_trial_mass_derivative
import Cartan.Spec.cartan_cylinder_nodal_hat_lift
import Cartan.Spec.cartan_lipschitz_window_cell_partition
import Cartan.Spec.cartan_cylinder_nodal_cell_pullback
import Cartan.Spec.cartan_cylinder_nodal_gram_assembly
import Cartan.Spec.spectral_inertia_of_diagonal_minorant
import Cartan.Proof.spectral_dense_face_and_trial_comparisons

namespace Cartan.Glue

open CylinderNodalTrial MovingWindowForms Spectral

private theorem nodal_positive_count :
    (Finset.univ.filter (fun index : Fin 14280 =>
      0 < (if index.val < 14278 then (-1 : ℝ) else 1))).card = 2 := by
  have indices : (Finset.univ.filter (fun index : Fin 14280 =>
      0 < (if index.val < 14278 then (-1 : ℝ) else 1))) = Finset.Ici (14278 : Fin 14280) := by
    ext index
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    change (0 < (if index.val < 14278 then (-1 : ℝ) else 1)) ↔ 14278 ≤ index.val
    by_cases smaller : index.val < 14278
    · simp [smaller, Nat.not_le_of_lt smaller]
    · simp [smaller, Nat.le_of_not_lt smaller]
  rw [indices, Fin.card_Ici]
  decide

theorem cartan_cylinder_nodal_lipschitz_plane :
    Cartan.Spec.cartan_cylinder_trial_mass_derivative →
    Cartan.Spec.cartan_cylinder_nodal_hat_lift →
    Cartan.Spec.cartan_lipschitz_window_cell_partition →
    Cartan.Spec.cartan_cylinder_nodal_cell_pullback →
    Cartan.Spec.cartan_cylinder_nodal_gram_assembly →
    Cartan.Spec.spectral_inertia_of_diagonal_minorant →
    Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane := by
  intro massDeriv lift partition pullback assembly inertia moving param ref upper flux hp hr control cert
  have slope := massDeriv param ref hp hr
  obtain ⟨trial, realizes⟩ := lift param ref upper hp hr slope
  let fields := cylinderCellForm moving param ref upper (1/256) flux false
  have energy (coeff : Coords 14280) : lipschitzValue moving param (1/256) (trial coeff) =
      -matrixValue (nodalTrial fields) coeff := by
    obtain ⟨tails, onCell⟩ := realizes coeff
    calc
      _ = ∑ cell : Cell .cylinder, rectangleValue moving param (1/256) upper cell (trial coeff).val :=
        partition moving param (1/256) upper (trial coeff) hp control tails
      _ = ∑ cell : Cell .cylinder, cellBilinear (fields cell) cell.weight
            (interpolant cell coeff) (interpolant cell coeff) := by
        apply Finset.sum_congr rfl
        intro cell _
        exact pullback moving param ref upper (1/256) flux hp hr control slope cell
          (trial coeff).val coeff (onCell cell)
      _ = _ := assembly moving param ref upper (1/256) flux hp hr control coeff
  obtain ⟨basis, invertible, minorant⟩ := cert
  have plane := (inertia 14280 (nodalTrial fields) basis
    (fun index => if index.val < 14278 then (-1 : ℝ) else 1) invertible minorant).2
  rw [nodal_positive_count] at plane
  obtain ⟨coordinates, negative⟩ := Proof.DenseFaceTrial.map_of_plane _ plane
  have atZero := energy 0
  rw [map_zero, Proof.DenseFaceTrial.matrixValue_zero, neg_zero] at atZero
  refine Proof.DenseFaceTrial.plane_of_map _ atZero (trial.comp coordinates) ?_
  intro vector nonzero
  exact (energy (coordinates vector)).trans_lt (negative vector nonzero)

end Cartan.Glue
