import Cartan.Lib.FoldedCayleyOrbitPair
import Cartan.Lib.FoldedCayleyCompactMeridian
import Cartan.Lib.CayleyParallelHeightPairing
import Cartan.Lib.UnitCylinderHeightChristoffel

noncomputable section

open Filter Topology Matrix Function
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyProfileColumns

open FoldedInvariantTubeJetMetric FoldedCayleyOrbitPair AngularCylinder UnitCylinderCoordinateJets
open FoldedCayleyCompactMeridian BindingCayleyColumns FoldedPrescribedCayleyChart

def profile (scalar : Triple → ℝ) (field : Triple → Vec 3) (coord : Coords 6) : Point 6 :=
  (scalar (read coord), lifted field coord)

def time (param : ℝ) (pos : Triple) := FoldedCoreSlab.timeAt param (pos 0)
abbrev source (pts : Field (Vec 3)) (param : ℝ) := profile (time param) (ray pts)
abbrev normal (pts : Field (Vec 3)) (param : ℝ) := profile (speed pts param) (vertical pts)

theorem read_smooth : ContDiff ℝ 2 read := contDiff_pi.mpr fun idx => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) (idx.castAdd 3)).contDiff

theorem time_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ 2 (time param) := by
  unfold time FoldedCoreSlab.timeAt stripTime
  simp only [ite_eq_right hp.ne']; fun_prop

theorem time_col {param : ℝ} (hp : 0 < param) (pos : Triple) (idx : Fin 3) :
    coordinateDeriv (time param) pos idx = clock param pos idx := by
  by_cases e : idx = 0
  · subst idx
    simpa [coordinateDeriv,time,clock] using (CoreSlabMeridianRates.time_derivative hp (pos 0)).deriv
  · simp [coordinateDeriv,time,clock,update_of_ne (Ne.symm e),e]

theorem profile_smooth {scalar : Triple → ℝ} {field : Triple → Vec 3} {coord : Coords 6}
    (ss : ContDiffAt ℝ 2 scalar (read coord)) (fs : ContDiffAt ℝ 2 field (read coord)) :
    ContDiffAt ℝ 2 (profile scalar field) coord :=
  (ss.comp (f := read) coord read_smooth.contDiffAt).prodMk (place_smooth (fs.comp (f := read) coord read_smooth.contDiffAt))

theorem profile_col {scalar : Triple → ℝ} {field : Triple → Vec 3} {coord : Coords 6}
    (ss : ContDiffAt ℝ 2 scalar (read coord)) (fs : ContDiffAt ℝ 2 field (read coord)) (idx : Fin 6) :
    column (profile scalar field) coord idx =
      (coordinateDeriv (scalar ∘ read) coord idx,coordinateDeriv (lifted field) coord idx) := by
  have sd := (ss.comp (f := read) coord read_smooth.contDiffAt).differentiableAt (by decide)
  have fd := (place_smooth (fs.comp (f := read) coord read_smooth.contDiffAt)).differentiableAt (by decide)
  rw [column_eq sd,column_eq (chart := lifted field) fd]
  exact DFunLike.congr_fun (sd.hasFDerivAt.prodMk fd.hasFDerivAt).fderiv _

theorem profile_active {scalar : Triple → ℝ} {field : Triple → Vec 3} {coord : Coords 6}
    (ss : ContDiffAt ℝ 2 scalar (read coord)) (fs : ContDiffAt ℝ 2 field (read coord)) (idx : Fin 3) :
    column (profile scalar field) coord (idx.castAdd 3) =
      (coordinateDeriv scalar (read coord) idx,place (rotationAt coord) (coordinateDeriv field (read coord) idx)) := by
  rw [profile_col ss fs,lifted_active coord (fs.differentiableAt (by decide))]
  simp only [coordinateDeriv,Function.comp_apply,read_active]; rfl

theorem profile_orbit {scalar : Triple → ℝ} {field : Triple → Vec 3} {coord : Coords 6}
    (ss : ContDiffAt ℝ 2 scalar (read coord)) (fs : ContDiffAt ℝ 2 field (read coord)) (idx : Fin 3) :
    column (profile scalar field) coord (idx.natAdd 3) = (0,coordinateDeriv (lifted field) coord (idx.natAdd 3)) := by
  rw [profile_col ss fs]; simp only [coordinateDeriv,Function.comp_apply,read_orbit,deriv_const]

theorem source_lift (pts : Field (Vec 3)) : lifted (ray pts) = tubeChart pts := by
  funext coord; exact (chart_rotated pts coord).symm

theorem gram_eq {param : ℝ} {pts : Field (Vec 3)} (hp : 0 < param) {coord : Coords 6}
    (fs : ContDiffAt ℝ 2 (ray pts) (read coord)) : tubeMetric pts param coord = gramField (source pts param) coord := by
  have scalar (idx : Fin 6) : coordinateDeriv (time param ∘ read) coord idx =
      if idx = 0 then (timeRate param (coord 0))⁻¹ else 0 := by
    change deriv (fun value => FoldedCoreSlab.timeAt param (update coord idx value 0)) _ = _
    by_cases same : idx = 0
    · subst idx; simpa using (CoreSlabMeridianRates.time_derivative hp (coord 0)).deriv
    · simp [update_of_ne (Ne.symm same),same]
  ext row col
  simp only [gramField,Matrix.of_apply,profile_col (time_smooth hp).contDiffAt fs,scalar,source_lift,pairing,tubeMetric]
  by_cases hr : row = 0 <;> by_cases hc : col = 0 <;> simp [hr,hc,sq,add_comm]

theorem dual_pairs {param : ℝ} {pts : Field (Vec 3)} (hp : 0 < param) {coord : Coords 6}
    (fs : ContDiffAt ℝ 2 (ray pts) (read coord)) (frame : FoldedContactGram.Frame pts param (coord 0) (coord 1)) (idx : Fin 6) :
    pairing (normal pts param coord) (column (source pts param) coord idx) = axis 2 idx := by
  let pos := read coord
  let origin := full pos
  have same : read origin = pos := read_full pos
  have atOrigin := fs; change ContDiffAt ℝ 2 (ray pts) pos at atOrigin; rw [← same] at atOrigin
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ idx
  · intro index
    have atBase := (CayleyParallelHeightPairing.height_pairings frame hp (coord 2)).2 (index.castAdd 3)
    have columnBase := lifted_active origin (atOrigin.differentiableAt (by decide)) index
    rw [source_lift,same,show rotationAt origin = 1 from rotation_center ..,place_one] at columnBase
    change ⟪coordinateDeriv (tubeChart pts) origin (index.castAdd 3),insertMeridian (vertical pts pos)⟫_ℝ + _ = _ at atBase
    rw [columnBase,inner_insert] at atBase
    rw [profile_active (time_smooth hp).contDiffAt fs,time_col hp]
    change speed pts param pos * clock param pos index + ⟪place _ (vertical pts pos),place _ _⟫_ℝ = _
    rw [inner_place,real_inner_comm,mul_comm,add_comm]
    fin_cases index <;> exact atBase
  · intro index
    rw [profile_orbit (time_smooth hp).contDiffAt fs]
    change _ * 0 + ⟪place _ _,coordinateDeriv (lifted _) _ _⟫_ℝ = _
    rw [real_inner_comm,lifted_perp,mul_zero,zero_add]
    fin_cases index <;> rfl

end Cartan.FoldedCayleyProfileColumns
