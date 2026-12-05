import Mathlib

noncomputable section

open Set Metric

namespace Cartan.CompactCarrierTravelTime

variable {Space : Type*} [MetricSpace Space] {carrier : Set Space} {start middle finish : Space}

structure Trip (carrier : Set Space) (start finish : Space) (length : ℝ) : Prop where
  nonneg : 0 ≤ length
  path : ∃ curve : ℝ → Space, curve 0 = start ∧ curve length = finish ∧ MapsTo curve (Icc 0 length) carrier ∧
    ∀ left ∈ Icc 0 length, ∀ right ∈ Icc 0 length, dist (curve left) (curve right) ≤ |left - right|

theorem Trip.stationary (inside : start ∈ carrier) : Trip carrier start start 0 :=
  ⟨le_rfl, fun _ => start, rfl, rfl, fun _ _ => inside, fun _ _ _ _ => by simp⟩

theorem Trip.reverse {length : ℝ} (trip : Trip carrier start finish length) : Trip carrier finish start length := by
  obtain ⟨nonneg, curve, first, last, maps, lip⟩ := trip
  have mem {time : ℝ} (ht : time ∈ Icc 0 length) : length - time ∈ Icc 0 length :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨nonneg, fun time => curve (length - time), by simpa using last, by simpa using first,
    fun _ ht => maps (mem ht), ?_⟩
  intro left hl right hr
  have h := lip _ (mem hl) _ (mem hr)
  rwa [show length - left - (length - right) = -(left - right) by ring, abs_neg] at h

theorem Trip.append {before after : ℝ} (firstTrip : Trip carrier start middle before)
    (nextTrip : Trip carrier middle finish after) : Trip carrier start finish (before + after) := by
  obtain ⟨hb, first, begins, joins, leftMaps, leftLip⟩ := firstTrip
  obtain ⟨ha, last, starts, ends, rightMaps, rightLip⟩ := nextTrip
  let curve := fun time => if time ≤ before then first time else last (time - before)
  have lmem {time : ℝ} (ht : time ∈ Icc 0 (before + after)) (hle : time ≤ before) : time ∈ Icc 0 before := ⟨ht.1, hle⟩
  have rmem {time : ℝ} (ht : time ∈ Icc 0 (before + after)) (hle : before ≤ time) : time - before ∈ Icc 0 after :=
    ⟨sub_nonneg.mpr hle, by linarith [ht.2]⟩
  have ordered (left : ℝ) (hl : left ∈ Icc 0 (before + after)) (right : ℝ) (hr : right ∈ Icc 0 (before + after))
      (hle : left ≤ right) : dist (curve left) (curve right) ≤ right - left := by
    by_cases hright : right ≤ before
    · simpa [curve, hright, hle.trans hright, abs_of_nonpos (sub_nonpos.mpr hle)] using
        leftLip left (lmem hl (hle.trans hright)) right (lmem hr hright)
    · by_cases hleft : left ≤ before
      · simp only [curve, ite_eq_left hleft, ite_eq_right hright]
        have firstHalf := leftLip left (lmem hl hleft) before (right_mem_Icc.mpr hb)
        have secondHalf := rightLip 0 (left_mem_Icc.mpr ha) (right - before) (rmem hr (le_of_not_ge hright))
        rw [joins, abs_of_nonpos (sub_nonpos.mpr hleft)] at firstHalf
        rw [starts, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hright))] at secondHalf
        linarith [dist_triangle (first left) middle (last (right - before))]
      · simp only [curve, ite_eq_right hleft, ite_eq_right hright]
        have h := rightLip _ (rmem hl (le_of_not_ge hleft)) _ (rmem hr (le_of_not_ge hright))
        rw [abs_of_nonpos (by linarith : left - before - (right - before) ≤ 0)] at h
        linarith
  refine ⟨add_nonneg hb ha, curve, by simpa [curve, hb] using begins, ?_, ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | pos
    · simpa [curve, joins, starts] using starts.symm.trans ends
    · simpa [curve, pos.not_ge] using ends
  · intro time ht
    by_cases hle : time ≤ before
    · simpa [curve, hle] using leftMaps (lmem ht hle)
    · simpa [curve, hle] using rightMaps (rmem ht (le_of_not_ge hle))
  · intro left hl right hr
    rcases le_total left right with hle | hge
    · simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using ordered left hl right hr hle
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      exact ordered right hr left hl hge

theorem trip_of_unit_interval {curve : ℝ → Space} {cost : ℝ} (nonneg : 0 ≤ cost)
    (maps : MapsTo curve (Icc 0 1) carrier)
    (lip : ∀ left ∈ Icc 0 1, ∀ right ∈ Icc 0 1, dist (curve left) (curve right) ≤ cost * |left - right|) :
    Trip carrier (curve 0) (curve 1) cost := by
  rcases nonneg.eq_or_lt with rfl | positive
  · refine ⟨le_rfl, fun _ => curve 0, rfl, ?_, fun _ _ => maps (by norm_num), fun _ _ _ _ => by simp⟩
    exact dist_le_zero.mp (by simpa only [zero_mul] using lip 0 (by norm_num) 1 (by norm_num))
  have hm {time : ℝ} (ht : time ∈ Icc 0 cost) : time / cost ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 positive.le, (div_le_one positive).mpr ht.2⟩
  refine ⟨positive.le, fun time => curve (time / cost), by simp, by simp [positive.ne'],
    fun _ ht => maps (hm ht), ?_⟩
  intro left hl right hr
  simpa [← sub_div, abs_div, abs_of_pos positive, mul_div_cancel₀ _ positive.ne'] using lip _ (hm hl) _ (hm hr)

def travelTime (carrier : Set Space) (start finish : Space) := sInf {length | Trip carrier start finish length}

theorem travel_le {length : ℝ} (trip : Trip carrier start finish length) : travelTime carrier start finish ≤ length :=
  csInf_le ⟨0, fun _ witness => witness.nonneg⟩ trip

theorem travel_nonneg : 0 ≤ travelTime carrier start finish :=
  Real.sInf_nonneg fun _ witness => witness.nonneg

theorem travel_self (inside : start ∈ carrier) : travelTime carrier start start = 0 :=
  le_antisymm (travel_le (.stationary inside)) travel_nonneg

theorem travel_comm (carrier : Set Space) (start finish : Space) :
    travelTime carrier start finish = travelTime carrier finish start := by
  unfold travelTime
  congr 1
  ext length
  exact ⟨Trip.reverse, Trip.reverse⟩

theorem travel_triangle (left : ∃ length, Trip carrier start middle length)
    (right : ∃ length, Trip carrier middle finish length) :
    travelTime carrier start finish ≤ travelTime carrier start middle + travelTime carrier middle finish := by
  apply sub_le_iff_le_add'.mp
  apply le_csInf right
  intro after hafter
  have lower : travelTime carrier start finish - after ≤ travelTime carrier start middle :=
    le_csInf left fun before hbefore => sub_le_iff_le_add.mpr (travel_le (hbefore.append hafter))
  linarith

theorem travel_ge_dist (connected : ∃ length, Trip carrier start finish length) :
    dist start finish ≤ travelTime carrier start finish := by
  apply le_csInf connected
  rintro length ⟨nonneg, curve, first, last, _, lip⟩
  simpa [first, last, abs_of_nonneg nonneg] using lip 0 (left_mem_Icc.mpr nonneg) length (right_mem_Icc.mpr nonneg)

theorem travel_attained (compact : IsCompact carrier) (connected : ∃ length, Trip carrier start finish length) :
    Trip carrier start finish (travelTime carrier start finish) := by
  let : CompactSpace carrier := isCompact_iff_compactSpace.mp compact
  let Interval := Icc (0 : ℝ) 1
  let Paths := Interval → carrier
  let initial : Interval := ⟨0, by norm_num [Interval]⟩
  let terminal : Interval := ⟨1, by norm_num [Interval]⟩
  let feasible : Set (Paths × ℝ) := {pair | 0 ≤ pair.2 ∧ (pair.1 initial).val = start ∧ (pair.1 terminal).val = finish ∧
    ∀ left right : Interval, dist (pair.1 left).val (pair.1 right).val ≤ pair.2 * |left.val - right.val|}
  have coord (time : Interval) : Continuous fun pair : Paths × ℝ => (pair.1 time).val :=
    continuous_subtype_val.comp ((continuous_apply time).comp continuous_fst)
  have closed : IsClosed feasible := (isClosed_le continuous_const continuous_snd).inter <|
    (isClosed_eq (coord initial) continuous_const).inter <| (isClosed_eq (coord terminal) continuous_const).inter <|
    by
      change IsClosed {pair : Paths × ℝ | ∀ left right : Interval,
        dist (pair.1 left).val (pair.1 right).val ≤ pair.2 * |left.val - right.val|}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun left : Interval => isClosed_iInter fun right : Interval =>
        isClosed_le ((coord left).dist (coord right)) (continuous_snd.mul continuous_const)
  have represent : Prod.snd '' feasible = {length | Trip carrier start finish length} := by
    ext length
    constructor
    · rintro ⟨⟨path, length⟩, ⟨nonneg, begins, ends, lip⟩, rfl⟩
      let curve := fun time : ℝ => (path (projIcc (0 : ℝ) 1 zero_le_one time)).val
      have proj {time : ℝ} (ht : time ∈ Icc 0 1) : projIcc 0 1 zero_le_one time = ⟨time, ht⟩ := projIcc_of_mem _ ht
      have trip := trip_of_unit_interval (curve := curve) nonneg (fun _ _ => Subtype.property _) <|
        fun left hl right hr => by simpa only [curve, proj hl, proj hr] using lip ⟨left,hl⟩ ⟨right,hr⟩
      have c0 : curve 0 = start := by simpa only [curve, proj (show (0 : ℝ) ∈ Icc 0 1 by norm_num)] using begins
      have c1 : curve 1 = finish := by simpa only [curve, proj (show (1 : ℝ) ∈ Icc 0 1 by norm_num)] using ends
      exact c0 ▸ c1 ▸ trip
    · rintro ⟨nonneg, curve, begins, ends, maps, lip⟩
      have mem (time : Interval) : length * time.val ∈ Icc 0 length :=
        ⟨mul_nonneg nonneg time.property.1, by simpa using mul_le_mul_of_nonneg_left time.property.2 nonneg⟩
      let path : Paths := fun time => ⟨curve (length * time.val), maps (mem time)⟩
      refine ⟨(path, length), ⟨nonneg, by simpa [path, initial] using begins, by simpa [path, terminal] using ends, ?_⟩, rfl⟩
      intro left right
      simpa only [path, ← mul_sub, abs_mul, abs_of_nonneg nonneg] using lip _ (mem left) _ (mem right)
  have closedTimes := isClosedMap_snd_of_compactSpace feasible closed
  rw [represent] at closedTimes
  exact closedTimes.csInf_mem connected ⟨0, fun _ hl => hl.nonneg⟩

theorem metric_segment (compact : IsCompact carrier) (connected : ∃ length, Trip carrier start finish length) :
    let length := travelTime carrier start finish
    ∃ curve : ℝ → Space, curve 0 = start ∧ curve length = finish ∧ MapsTo curve (Icc 0 length) carrier ∧
      (∀ left ∈ Icc 0 length, ∀ right ∈ Icc 0 length, dist (curve left) (curve right) ≤ |left - right|) ∧
      ∀ left ∈ Icc 0 length, ∀ right ∈ Icc 0 length, travelTime carrier (curve left) (curve right) = |left - right| := by
  let length := travelTime carrier start finish
  obtain ⟨nonneg, curve, begins, ends, maps, lip⟩ := travel_attained compact connected
  have segment {left right : ℝ} (lo : 0 ≤ left) (ordered : left ≤ right) (hi : right ≤ length) :
      Trip carrier (curve left) (curve right) (right - left) := by
    have inside {time : ℝ} (ht : time ∈ Icc 0 (right - left)) : left + time ∈ Icc 0 length :=
      ⟨add_nonneg lo ht.1, by linarith [ht.2]⟩
    refine ⟨sub_nonneg.mpr ordered, fun time => curve (left + time), by simp, by simp,
      fun _ ht => maps (inside ht), ?_⟩
    intro first hf last hh
    simpa using lip _ (inside hf) _ (inside hh)
  have exactLength {left right : ℝ} (lo : left ∈ Icc 0 length) (hi : right ∈ Icc 0 length) (ordered : left ≤ right) :
      travelTime carrier (curve left) (curve right) = right - left := by
    have before := segment le_rfl lo.1 lo.2
    have during := segment lo.1 ordered hi.2
    have after := segment hi.1 hi.2 le_rfl
    apply le_antisymm (travel_le during)
    have first := travel_triangle ⟨_, before⟩ ⟨_, during.append after⟩
    have second := travel_triangle ⟨_, during⟩ ⟨_, after⟩
    have equality : travelTime carrier (curve 0) (curve length) = length := by rw [begins, show curve length = finish from ends]
    rw [equality] at first
    linarith only [first, second, travel_le before, travel_le after]
  refine ⟨curve, begins, ends, maps, lip, fun left hl right hr => ?_⟩
  rcases le_total left right with ordered | ordered
  · rw [exactLength hl hr ordered, abs_of_nonpos (sub_nonpos.mpr ordered)]; ring
  · rw [travel_comm, exactLength hr hl ordered, abs_of_nonneg (sub_nonneg.mpr ordered)]

end Cartan.CompactCarrierTravelTime
