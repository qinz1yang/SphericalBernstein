import Cartan.Lib.EquatorStereographicPatches

noncomputable section

open Set Metric Topology NormedSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.OffBindingMatrixStereo

structure Chart where
  put : Vec 4 → Vec 5
  get : Vec 5 → Vec 4
  valid : Set (Vec 5)
  opened : IsOpen valid
  smooth : ContDiff ℝ ∞ put
  get_smooth : ContDiffOn ℝ ∞ get valid
  unit : ∀ base, ‖put base‖ = 1
  inside : ∀ base, put base ∈ valid
  left : Function.LeftInverse get put
  right : ∀ {point}, ‖point‖ = 1 → point ∈ valid → put (get point) = point

theorem chart_at (focus : Sphere 4) : ∃ chart : Chart, focus.val ∈ chart.valid := by
  let : Fact (Module.finrank ℝ (Vec 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let pole := -focus
  let chart := stereographic' 4 pole
  let repr : (ℝ ∙ pole.val)ᗮ ≃ₗᵢ[ℝ] Vec 4 := (OrthonormalBasis.fromOrthogonalSpanSingleton 4 (ne_zero_of_mem_unit_sphere pole)).repr
  let put := fun base : Vec 4 => (chart.symm base).val
  let get := fun point : Vec 5 => repr (stereoToFun pole.val point)
  let valid := {point : Vec 5 | inner ℝ pole.val point ≠ 1}
  have hsrc (point : Sphere 4) : point ∈ chart.source ↔ point ≠ pole := by simp [chart]
  have htgt (base : Vec 4) : base ∈ chart.target := by simp [chart]
  have hvalid (point : Sphere 4) : point.val ∈ valid ↔ point ≠ pole := by
    change inner ℝ pole.val point.val ≠ 1 ↔ _
    constructor
    · rintro different rfl
      exact different (by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere pole]; norm_num)
    · intro different equal
      exact different (Subtype.ext (((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere pole)
        (norm_eq_of_mem_sphere point)).mp equal).symm))
  refine ⟨⟨put, get, valid, isOpen_ne_fun (innerSL ℝ pole.val).continuous continuous_const,
    (contDiff_stereoInvFunAux.comp (ℝ ∙ pole.val)ᗮ.subtypeL.contDiff).comp repr.symm.contDiff,
    repr.contDiff.comp_contDiffOn contDiffOn_stereoToFun,
    fun base => mem_sphere_zero_iff_norm.mp (chart.symm base).property,
    fun base => (hvalid _).mpr ((hsrc _).mp (chart.map_target (htgt base))),
    fun base => chart.right_inv (htgt base), ?_⟩, (hvalid focus).mpr (ne_neg_of_mem_unit_sphere ℝ focus)⟩
  intro point unit inside
  let vec : Sphere 4 := ⟨point, mem_sphere_zero_iff_norm.mpr unit⟩
  exact congrArg Subtype.val (chart.left_inv ((hsrc vec).mpr ((hvalid vec).mp inside)))

end Cartan.OffBindingMatrixStereo
