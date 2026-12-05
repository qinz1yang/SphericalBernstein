import Cartan.Lib.CertifiedFaceInertia
import Cartan.Lib.PhysicalFaceCoordinates
import Cartan.Lib.FaceProductMeans

noncomputable section

open Set Matrix
open scoped Matrix ContDiff

namespace Cartan.PhysicalSharedFaceMeans

open PhysicalChamberForms PhysicalFaceCoordinates FaceProductMeans FacePowerMeans CertifiedFaceInertia

def radialTrace (node col : ℕ) : tests →ₗ[ℝ] ℝ where
  toFun test := (angular col).avg (fun angle => test.val (coord 2 512 node 0, coord (2/3) 128 col angle))
  map_add' first second := (angular col).avg_add
    ((test_regular first).1.continuous.comp (continuous_const.prodMk (coord_continuous ..)))
    ((test_regular second).1.continuous.comp (continuous_const.prodMk (coord_continuous ..)))
  map_smul' scalar _ := (angular col).avg_const_mul scalar _

def angularTrace (dim row node : ℕ) : tests →ₗ[ℝ] ℝ where
  toFun test := (radial dim row).avg (fun time => test.val (coord 2 512 row time, coord (2/3) 128 node 0))
  map_add' first second := (radial dim row).avg_add
    ((test_regular first).1.continuous.comp ((coord_continuous ..).prodMk continuous_const))
    ((test_regular second).1.continuous.comp ((coord_continuous ..).prodMk continuous_const))
  map_smul' scalar _ := (radial dim row).avg_const_mul scalar _

def faceMeans (dim : ℕ) : tests →ₗ[ℝ] Coords (Mesh.physical dim).faces := LinearMap.pi fun slot =>
  if slot.val % 255 < 127 then angularTrace dim (slot.val / 255) (slot.val % 255 + 1)
  else radialTrace (slot.val / 255 + 1) (slot.val % 255 - 127)

def localFace {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) (face : Fin 4) : ℝ :=
  if !cell.present face then 0 else match face.val with
  | 0 => radialTrace cell.row cell.col test
  | 1 => radialTrace (cell.row.val + 1) cell.col test
  | 2 => angularTrace dim cell.row cell.col test
  | _ => angularTrace dim cell.row (cell.col.val + 1) test

theorem seam (dim row : ℕ) (test : tests) : angularTrace dim row 0 test = 0 := by
  have vanish (time : ℝ) : test.val (coord 2 512 row time, coord (2/3) 128 0 0) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro supp
    have bad := ((test_regular test).2 supp).2.1
    simp [coord] at bad
  change (radial dim row).avg _ = 0
  simp_rw [vanish]
  apply Axis.avg_const

private theorem incidence_some {mesh : Mesh} (cell : Cell mesh) (face : Fin 4)
    (slot : Fin mesh.faces) (matchId : cell.faceId face = some slot.val) (values : Coords mesh.faces) :
    (incidence cell *ᵥ values) face = values slot := by
  classical
  simp only [incidence, mulVec, dotProduct, Matrix.of_apply, matchId, Option.some.injEq, ← Fin.ext_iff]
  simp [ite_mul]

private theorem incidence_none {mesh : Mesh} (cell : Cell mesh) (face : Fin 4)
    (matchId : cell.faceId face = none) (values : Coords mesh.faces) :
    (incidence cell *ᵥ values) face = 0 := by
  simp [incidence, mulVec, dotProduct, matchId]

theorem shared {dim : ℕ} (cell : Cell (.physical dim)) (test : tests) :
    incidence cell *ᵥ faceMeans dim test = localFace cell test := by
  ext face
  have hr : cell.row.val < 512 := cell.row.isLt
  have hc : cell.col.val < 128 := cell.col.isLt
  by_cases present : cell.present face = true
  · have cases' : face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 := by fin_cases face <;> decide
    rcases cases' with rfl | rfl | rfl | rfl
    · have pos : 0 < cell.row.val := by simpa [Cell.present] using present
      let index := (cell.row.val-1)*255 + 127 + cell.col.val
      let slot : Fin (Mesh.physical dim).faces := ⟨index, by change index < 130432; dsimp [index]; omega⟩
      have id_eq : cell.faceId 0 = some slot.val := by simp [Cell.faceId, present, Mesh.cols, slot, index]
      rw [incidence_some _ _ slot id_eq]
      simp only [faceMeans, LinearMap.pi_apply]
      have rem : slot.val % 255 = 127 + cell.col.val := by change index % 255 = _; dsimp [index]; omega
      have div : slot.val / 255 + 1 = cell.row.val := by change index / 255 + 1 = _; dsimp [index]; omega
      simp [localFace, present, rem, div]
    · have pos : cell.row.val + 1 < 512 := by simpa [Cell.present, Mesh.rows] using present
      let index := cell.row.val*255 + 127 + cell.col.val
      let slot : Fin (Mesh.physical dim).faces := ⟨index, by change index < 130432; dsimp [index]; omega⟩
      have id_eq : cell.faceId 1 = some slot.val := by simp [Cell.faceId, present, Mesh.cols, slot, index]
      rw [incidence_some _ _ slot id_eq]
      simp only [faceMeans, LinearMap.pi_apply]
      have rem : slot.val % 255 = 127 + cell.col.val := by change index % 255 = _; dsimp [index]; omega
      have div : slot.val / 255 = cell.row.val := by change index / 255 = _; dsimp [index]; omega
      simp [localFace, present, rem, div]
    · by_cases boundary : cell.col.val = 0
      · have id_eq : cell.faceId 2 = none := by simp [Cell.faceId, boundary]
        rw [incidence_none _ _ id_eq]
        simp [localFace, present, boundary, seam]
      · let index := cell.row.val*255 + cell.col.val - 1
        let slot : Fin (Mesh.physical dim).faces := ⟨index, by change index < 130432; dsimp [index]; omega⟩
        have id_eq : cell.faceId 2 = some slot.val := by simp [Cell.faceId, present, boundary, Mesh.cols, slot, index]
        rw [incidence_some _ _ slot id_eq]
        simp only [faceMeans, LinearMap.pi_apply]
        have rem : slot.val % 255 = cell.col.val - 1 := by change index % 255 = _; dsimp [index]; omega
        have div : slot.val / 255 = cell.row.val := by change index / 255 = _; dsimp [index]; omega
        have before : cell.col.val - 1 < 127 := by omega
        have next : cell.col.val - 1 + 1 = cell.col.val := by omega
        simp [localFace, present, rem, div, before, next]
    · have pos' : cell.col.val + 1 < 128 := of_decide_eq_true present
      have pos : cell.col.val < 127 := by omega
      let index := cell.row.val*255 + cell.col.val
      let slot : Fin (Mesh.physical dim).faces := ⟨index, by change index < 130432; dsimp [index]; omega⟩
      have id_eq : cell.faceId 3 = some slot.val := by simp [Cell.faceId, present, Mesh.cols, slot, index]
      rw [incidence_some _ _ slot id_eq]
      simp only [faceMeans, LinearMap.pi_apply]
      have rem : slot.val % 255 = cell.col.val := by change index % 255 = _; dsimp [index]; omega
      have div : slot.val / 255 = cell.row.val := by change index / 255 = _; dsimp [index]; omega
      simp [localFace, present, rem, div, pos]
  · rw [incidence_none cell face (by simp [Cell.faceId, present])]
    simp [localFace, present]

end Cartan.PhysicalSharedFaceMeans
