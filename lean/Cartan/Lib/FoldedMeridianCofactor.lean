import Cartan.Lib.FoldedPhysicalMeridianRank
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedMeridianCofactor

open Folded FoldedCenterPreparation FoldedRoundSectionRegularity

def areaNormal (base first second : Vec 4) : Vec 4 := WithLp.toLp 2 (exteriorNormal ![base.ofLp, first.ofLp, second.ofLp])

theorem area_entries (base first second : Vec 4) : areaNormal base first second =
    let minor := fun i j k : Fin 4 => base i * first j * second k + base j * first k * second i + base k * first i * second j -
      base k * first j * second i - base j * first i * second k - base i * first k * second j
    !₂[-minor 1 2 3, minor 0 2 3, -minor 0 1 3, minor 0 1 2] := by
  have slots (i : Fin 4) (j : Fin 3) : i.succAbove j =
      (![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] : Fin 4 → Fin 3 → Fin 4) i j := by
    fin_cases i <;> fin_cases j <;> decide
  ext slot
  fin_cases slot <;> norm_num [areaNormal, exteriorNormal, Matrix.det_fin_three, slots, Matrix.cons_val] <;> ring!

theorem area_sq (base first second : Vec 4) : ‖areaNormal base first second‖ ^ 2 =
    (Matrix.gram ℝ ![base, first, second]).det := by
  rw [area_entries, FoldedSlice.norm4_sq, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, FoldedSlice.inner4, Matrix.cons_val]
  ring

theorem area_perps (base first second : Vec 4) :
    ⟪areaNormal base first second, base⟫_ℝ = 0 ∧ ⟪areaNormal base first second, first⟫_ℝ = 0 ∧
    ⟪areaNormal base first second, second⟫_ℝ = 0 := by
  simp only [area_entries, FoldedSlice.inner4, Matrix.cons_val]
  exact ⟨by ring, by ring, by ring⟩

theorem area_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {base first second : E → Vec 4}
    (hb : ContDiffAt ℝ ∞ base x) (hf : ContDiffAt ℝ ∞ first x) (hs : ContDiffAt ℝ ∞ second x) :
    ContDiffAt ℝ ∞ (fun p => areaNormal (base p) (first p) (second p)) x := by
  have cb := (contDiffAt_piLp 2).mp hb
  have cf := (contDiffAt_piLp 2).mp hf
  have cs := (contDiffAt_piLp 2).mp hs
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ ∞ (fun p => (-1 : ℝ) ^ (i.val + 3) *
    (Matrix.of (fun row col : Fin 3 => ![(base p).ofLp, (first p).ofLp, (second p).ofLp] row (i.succAbove col))).det) x
  apply contDiffAt_const.mul (Angular.contDiffAt_coordinateDet _)
  intro row col
  fin_cases row
  · exact cb _
  · exact cf _
  · exact cs _

def metric (points : Field (Vec 4)) (p : ℝ × ℝ) : SqMat 2 :=
  Matrix.of fun i j => ⟪derivAxis i points p.1 p.2, derivAxis j points p.1 p.2⟫_ℝ

theorem frame_data (points : Field (Vec 4)) (p : ℝ × ℝ) (smooth : ContDiffAt ℝ ∞ (uncurry points) p)
    (unit : ∀ q : ℝ × ℝ, ‖uncurry points q‖ = 1) (inj : Injective (fderiv ℝ (uncurry points) p)) :
    (metric points p).det ≠ 0 ∧ areaNormal (points p.1 p.2) (derivAxis 0 points p.1 p.2) (derivAxis 1 points p.1 p.2) ≠ 0 := by
  let lin := fderiv ℝ (uncurry points) p
  let base := points p.1 p.2
  let first := derivAxis 0 points p.1 p.2
  let second := derivAxis 1 points p.1 p.2
  have hd := (smooth.differentiableAt (by simp)).hasFDerivAt
  have left := (hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  have right := (hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  have hl : first = lin (1, 0) := left.deriv
  have hr : second = lin (0, 1) := right.deriv
  have independent : LinearIndependent ℝ (![first, second] : Fin 2 → Vec 4) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f vanish i
    rw [Fin.sum_univ_two] at vanish
    change f 0 • first + f 1 • second = 0 at vanish
    rw [hl, hr, ← map_smul, ← map_smul, ← map_add, ← lin.map_zero] at vanish
    have cert := inj vanish
    have zero : (f 0, f 1) = (0 : ℝ × ℝ) := by simpa using cert
    fin_cases i
    · exact congrArg Prod.fst zero
    · exact congrArg Prod.snd zero
  have det : (Matrix.gram ℝ ![first, second]).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr independent
  have metricEq : metric points p = Matrix.gram ℝ ![first, second] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have perp {curve : ℝ → Vec 4} {t : ℝ} (diff : DifferentiableAt ℝ curve t) (hc : ∀ x, ‖curve x‖ = 1) : ⟪curve t, deriv curve t⟫_ℝ = 0 := by
    have eq : (fun x => ⟪curve x, curve x⟫_ℝ) = fun _ => (1 : ℝ) := funext fun x => by rw [real_inner_self_eq_norm_sq, hc, one_pow]
    have h := deriv_inner_apply ℝ diff diff
    rw [eq, deriv_const, real_inner_comm (curve t) (deriv curve t)] at h
    linarith
  have bp : ⟪base, first⟫_ℝ = 0 := perp left.differentiableAt (fun x => unit (x, p.2))
  have bq : ⟪base, second⟫_ℝ = 0 := perp right.differentiableAt (fun x => unit (p.1, x))
  have baseUnit : ‖base‖ = 1 := unit p
  refine ⟨metricEq ▸ det, ?_⟩
  intro zero
  have sq := area_sq base first second
  rw [show areaNormal base first second = 0 from zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at sq
  apply det
  rw [Matrix.det_fin_two]
  rw [Matrix.det_fin_three] at sq
  simp only [Matrix.gram_apply, Matrix.cons_val, real_inner_self_eq_norm_sq, baseUnit, one_pow, bp, bq,
    zero_mul, one_mul, add_zero, sub_zero] at sq ⊢
  linarith only [sq]

end Cartan.FoldedMeridianCofactor
