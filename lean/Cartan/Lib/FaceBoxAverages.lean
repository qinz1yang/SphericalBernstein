import Cartan.Lib.FaceProductMeans

noncomputable section

open Set MeasureTheory

namespace Cartan.FaceBoxAverages

abbrev Point := ℝ × ℝ

def box : Set Point := Ioo 0 1 ×ˢ Ioo 0 1

theorem measurable_box : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo

theorem box_subset : box ⊆ (Icc 0 1 ×ˢ Icc 0 1 : Set Point) := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem regular_integrable {field : Point → ℝ} (hf : ContinuousOn field box)
    (bound : ∃ size, ∀ point ∈ box, |field point| ≤ size) : IntegrableOn field box := by
  obtain ⟨size, bound⟩ := bound
  have finite := measure_mono box_subset (μ := (volume : Measure Point))
  apply (integrableOn_const (C := size) (lt_of_le_of_lt finite (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne).mono'
    (hf.aestronglyMeasurable measurable_box)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_box] with point inside
  exact (Real.norm_eq_abs _).trans_le (bound point inside)

theorem square_eq {field : Point → ℝ} (hint : IntegrableOn field box) :
    squareIntegral (fun time angle => field (time, angle)) = ∫ point in box, field point := by
  have prod : (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) =
      (volume : Measure Point).restrict box := by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
  unfold squareIntegral
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  change Integrable field ((volume : Measure Point).restrict box) at hint
  rw [← prod] at hint ⊢
  exact integral_integral (f := fun time angle => field (time, angle)) hint

def algebra : Subalgebra ℝ (Point → ℝ) where
  carrier := {field | ContinuousOn field box ∧ ∃ size, ∀ point ∈ box, |field point| ≤ size}
  algebraMap_mem' scalar := ⟨continuousOn_const, |scalar|, fun _ _ => le_rfl⟩
  add_mem' := by
    rintro first second ⟨hf, left, hl⟩ ⟨hs, right, hr⟩
    exact ⟨hf.add hs, left + right, fun point inside => (abs_add_le ..).trans
      (add_le_add (hl point inside) (hr point inside))⟩
  mul_mem' := by
    rintro first second ⟨hf, left, hl⟩ ⟨hs, right, hr⟩
    refine ⟨hf.mul hs, left * right, fun point inside => ?_⟩
    change |first point * second point| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hl point inside) (hr point inside) (abs_nonneg _) ((abs_nonneg _).trans (hl point inside))

abbrev bounded := ↥algebra

def ofContinuous {field : Point → ℝ} (hf : Continuous field) : bounded := by
  refine ⟨field, hf.continuousOn, ?_⟩
  obtain ⟨size, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Icc 0 1 ×ˢ Icc 0 1 : Set Point)) (f := field) hf.continuousOn
  exact ⟨size, fun point inside => by simpa [Real.norm_eq_abs] using bound point (box_subset inside)⟩

def constant (value : ℝ) : bounded := algebraMap ℝ bounded value

def weight {dim : ℕ} (cell : Cell (.physical dim)) : bounded := ofContinuous (field := cell.weight.uncurry) (by
  change Continuous (fun pair : Point => cell.weight pair.1 pair.2)
  simp_rw [FaceProductMeans.weight_eq]
  exact ((FacePowerMeans.Axis.weight_continuous _).comp continuous_fst).mul
    ((FacePowerMeans.Axis.weight_continuous _).comp continuous_snd))

theorem weight_nonneg {dim : ℕ} (cell : Cell (.physical dim)) {point : Point} (inside : point ∈ box) :
    0 ≤ (weight cell).val point := by
  change 0 ≤ cell.weight point.1 point.2
  rw [FaceProductMeans.weight_eq]
  exact mul_nonneg (FacePowerMeans.Axis.weight_nonneg _ ⟨inside.1.1.le, inside.1.2.le⟩)
    (FacePowerMeans.Axis.weight_nonneg _ ⟨inside.2.1.le, inside.2.2.le⟩)

theorem mass_pos {dim : ℕ} (cell : Cell (.physical dim)) : 0 < squareIntegral cell.weight := by
  rw [FaceProductMeans.cell_weight_integral]
  exact mul_pos (inv_pos.mpr (FacePowerMeans.Axis.factor_pos _)) (inv_pos.mpr (FacePowerMeans.Axis.factor_pos _))

theorem integrable (field : bounded) : IntegrableOn field.val box := regular_integrable field.2.1 field.2.2

def raw {dim : ℕ} (cell : Cell (.physical dim)) (field : Point → ℝ) :=
  (∫ point in box, (weight cell).val point * field point) / squareIntegral cell.weight

theorem raw_eq {dim : ℕ} (cell : Cell (.physical dim)) {field : Point → ℝ}
    (hint : IntegrableOn (fun point => (weight cell).val point * field point) box) :
    raw cell field = cell.average (fun time angle => field (time, angle)) := by
  unfold raw Cell.average
  rw [← square_eq hint]
  rfl

def expect {dim : ℕ} (cell : Cell (.physical dim)) : bounded →ₗ[ℝ] ℝ where
  toFun field := raw cell field.val
  map_add' first second := by
    unfold raw
    change (∫ point in box, (weight cell).val point * (first.val point + second.val point)) / _ = _
    simp_rw [mul_add]
    rw [integral_add (f := fun point => (weight cell).val point * first.val point)
      (g := fun point => (weight cell).val point * second.val point)
      (integrable (weight cell * first)) (integrable (weight cell * second)), add_div]
  map_smul' scalar field := by
    change (∫ point in box, (weight cell).val point * (scalar * field.val point)) / _ = scalar * _
    simp_rw [mul_left_comm ((weight cell).val _) scalar, integral_const_mul]
    unfold raw
    ring

theorem expect_eq {dim : ℕ} (cell : Cell (.physical dim)) (field : bounded) :
    expect cell field = cell.average (fun time angle => field.val (time, angle)) :=
  raw_eq cell (integrable (weight cell * field))

theorem expect_constant {dim : ℕ} (cell : Cell (.physical dim)) (value : ℝ) : expect cell (constant value) = value := by
  rw [expect_eq, FaceProductMeans.cell_average_eq]
  change (FaceProductMeans.radial dim cell.row).avg (fun _ => (FaceProductMeans.angular cell.col).avg (fun _ => value)) = value
  simp only [FacePowerMeans.Axis.avg_const]

theorem raw_le {dim : ℕ} (cell : Cell (.physical dim)) {first second : Point → ℝ}
    (hfirst : IntegrableOn (fun point => (weight cell).val point * first point) box)
    (hsecond : IntegrableOn (fun point => (weight cell).val point * second point) box)
    (bound : ∀ point ∈ box, first point ≤ second point) : raw cell first ≤ raw cell second := by
  apply div_le_div_of_nonneg_right _ (mass_pos cell).le
  apply integral_mono_ae hfirst hsecond
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_box] with point inside
  exact mul_le_mul_of_nonneg_left (bound point inside) (weight_nonneg cell inside)

theorem expect_le {dim : ℕ} (cell : Cell (.physical dim)) (first second : bounded)
    (bound : ∀ point ∈ box, first.val point ≤ second.val point) : expect cell first ≤ expect cell second :=
  raw_le cell (integrable (weight cell * first)) (integrable (weight cell * second)) bound

end Cartan.FaceBoxAverages
