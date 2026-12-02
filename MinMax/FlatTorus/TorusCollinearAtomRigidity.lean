import MinMax.FlatTorus.TorusPolyhedralCollinearRefinement
import MinMax.FlatTorus.TorusRefinedSegmentChains

/-!
# Rigidity of collinear refinement atoms

This file proves the elementary planar interval rigidity needed to finish the
parallel branch of the canonical global-cut refinement.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem unit_Icc_eq_of_rigid_unordered_interval {a b x : ℝ}
    (hxUnit : x ∈ Ioo (0 : ℝ) 1)
    (hxOther : x ∈ Ioo (min a b) (max a b))
    (hzero : 0 ∉ Ioo (min a b) (max a b))
    (hone : 1 ∉ Ioo (min a b) (max a b))
    (ha : a ∉ Ioo (0 : ℝ) 1) (hb : b ∉ Ioo (0 : ℝ) 1) :
    Icc (min a b) (max a b) = Icc (0 : ℝ) 1 := by
  have hmin : min a b ∉ Ioo (0 : ℝ) 1 := by
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab] using ha
    · simpa [min_eq_right hba] using hb
  have hmax : max a b ∉ Ioo (0 : ℝ) 1 := by
    rcases le_total a b with hab | hba
    · simpa [max_eq_right hab] using hb
    · simpa [max_eq_left hba] using ha
  have hmin_lt_one : min a b < 1 := hxOther.1.trans hxUnit.2
  have hzero_lt_max : 0 < max a b := hxUnit.1.trans hxOther.2
  have hmin_le_zero : min a b ≤ 0 := by
    by_contra h
    exact hmin ⟨lt_of_not_ge h, hmin_lt_one⟩
  have hzero_le_min : 0 ≤ min a b := by
    by_contra h
    exact hzero ⟨lt_of_not_ge h, hzero_lt_max⟩
  have hone_le_max : 1 ≤ max a b := by
    by_contra h
    exact hmax ⟨hzero_lt_max, lt_of_not_ge h⟩
  have hmax_le_one : max a b ≤ 1 := by
    by_contra h
    exact hone ⟨hmin_lt_one, lt_of_not_ge h⟩
  rw [le_antisymm hmin_le_zero hzero_le_min,
    le_antisymm hmax_le_one hone_le_max]

/-- Two nondegenerate parallel planar segments with overlapping relative
interiors and no endpoint strictly inside the other segment have the same
closed carrier. -/
theorem segment_eq_of_parallel_of_openSegment_inter_nonempty
    (a b c d : Plane) (hab : a ≠ b) (hcd : c ≠ d)
    (hparallel : parallelogramDet (b - a) (d - c) = 0)
    (hinter : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty)
    (ha : a ∉ openSegment ℝ c d) (hb : b ∉ openSegment ℝ c d)
    (hc : c ∉ openSegment ℝ a b) (hd : d ∉ openSegment ℝ a b) :
    segment ℝ a b = segment ℝ c d := by
  let F : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  obtain ⟨x, hxab, hxcd⟩ := hinter
  rw [openSegment_eq_image_lineMap] at hxab hxcd
  obtain ⟨u, hu, hux⟩ := hxab
  obtain ⟨v, hv, hvx⟩ := hxcd
  obtain ⟨r, hr⟩ := exists_smul_of_parallelogramDet_eq_zero
    (sub_ne_zero.mpr hab.symm) hparallel
  let α : ℝ := u - v * r
  let β : ℝ := α + r
  have hEq : a + u • (b - a) = c + v • (d - c) := by
    simpa only [AffineMap.lineMap_apply_module', add_comm] using hux.trans hvx.symm
  have hcCoord : c = F α := by
    calc
      c = (c + v • (d - c)) - v • (d - c) := by abel
      _ = (a + u • (b - a)) - v • (d - c) := by rw [← hEq]
      _ = a + (u - v * r) • (b - a) := by rw [hr]; module
      _ = F α := by
        simp only [F, α, AffineMap.lineMap_apply_module']
        module
  have hdCoord : d = F β := by
    rw [show d = c + (d - c) by abel, hr, hcCoord]
    simp only [F, β, AffineMap.lineMap_apply_module']
    module
  have hF : Injective F := AffineMap.lineMap_injective ℝ hab
  have hαβ : α ≠ β := by
    intro h
    apply hcd
    rw [hcCoord, hdCoord, h]
  have hOpenImage : F '' openSegment ℝ α β = openSegment ℝ c d := by
    rw [image_openSegment, ← hcCoord, ← hdCoord]
  have huOtherOpen : u ∈ openSegment ℝ α β := by
    have hxCd : x ∈ openSegment ℝ c d := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨v, hv, hvx⟩
    have hxImage : x ∈ F '' openSegment ℝ α β := hOpenImage.symm ▸ hxCd
    obtain ⟨t, ht, htx⟩ := hxImage
    have htu : t = u := hF (htx.trans hux.symm)
    simpa [htu] using ht
  have huOther : u ∈ Ioo (min α β) (max α β) := by
    rwa [openSegment_eq_Ioo' hαβ] at huOtherOpen
  have hα : α ∉ Ioo (0 : ℝ) 1 := by
    intro h
    apply hc
    rw [hcCoord]
    exact lineMap_mem_openSegment ℝ a b h
  have hβ : β ∉ Ioo (0 : ℝ) 1 := by
    intro h
    apply hd
    rw [hdCoord]
    exact lineMap_mem_openSegment ℝ a b h
  have hzero : 0 ∉ Ioo (min α β) (max α β) := by
    intro h
    apply ha
    have h0Open : (0 : ℝ) ∈ openSegment ℝ α β := by
      rwa [openSegment_eq_Ioo' hαβ]
    have hFa : F 0 ∈ openSegment ℝ c d := by
      rw [← hOpenImage]
      exact ⟨0, h0Open, rfl⟩
    simpa [F, AffineMap.lineMap_apply_module'] using hFa
  have hone : 1 ∉ Ioo (min α β) (max α β) := by
    intro h
    apply hb
    have h1Open : (1 : ℝ) ∈ openSegment ℝ α β := by
      rwa [openSegment_eq_Ioo' hαβ]
    have hFb : F 1 ∈ openSegment ℝ c d := by
      rw [← hOpenImage]
      exact ⟨1, h1Open, rfl⟩
    simpa [F, AffineMap.lineMap_apply_module'] using hFb
  have hIntervals : Icc (min α β) (max α β) = Icc (0 : ℝ) 1 :=
    unit_Icc_eq_of_rigid_unordered_interval hu huOther hzero hone hα hβ
  symm
  calc
    segment ℝ c d = F '' segment ℝ α β := by
      rw [image_segment, ← hcCoord, ← hdCoord]
    _ = F '' Icc (min α β) (max α β) := by rw [segment_eq_Icc']
    _ = F '' Icc (0 : ℝ) 1 := by rw [hIntervals]
    _ = segment ℝ a b := by
      rw [segment_eq_image_lineMap]

private theorem parallelogramDet_atom_directions
    (a b c d : Plane) (r s u v : ℝ)
    (hparallel : parallelogramDet (b - a) (d - c) = 0) :
    parallelogramDet
      (AffineMap.lineMap a b s - AffineMap.lineMap a b r)
      (AffineMap.lineMap c d v - AffineMap.lineMap c d u) = 0 := by
  simp only [AffineMap.lineMap_apply_module', parallelogramDet, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hparallel ⊢
  linear_combination (s - r) * (v - u) * hparallel

private theorem lineMap_mem_atom_openSegment (a b : Plane) {r s t : ℝ}
    (hrs : r < s) (ht : t ∈ Ioo r s) :
    AffineMap.lineMap a b t ∈
      openSegment ℝ (AffineMap.lineMap a b r) (AffineMap.lineMap a b s) := by
  rw [← image_openSegment ℝ (AffineMap.lineMap a b) r s]
  refine ⟨t, ?_, rfl⟩
  rwa [openSegment_eq_Ioo hrs]

namespace GlobalCutRefinement

variable {s : Finset (ShortTorusSegment basis)} {cuts : Finset (Torus basis)}

/-- A global cut cannot lie in the relative interior of a consecutive atom. -/
theorem cut_not_mem_pieceInterior (R : GlobalCutRefinement s cuts)
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    (i : Fin (R.subdivision P hP).pieceCount) {q : Torus basis}
    (hq : q ∈ cuts) : q ∉ (R.subdivision P hP).pieceInterior i := by
  rintro ⟨t, ht, rfl⟩
  obtain ⟨k, hk⟩ := R.captures_cuts P hP t hq
  have hloValue : (R.subdivision P hP).parameter i.castSucc <
      (R.subdivision P hP).parameter k := by simpa only [hk] using ht.1
  have hhiValue : (R.subdivision P hP).parameter k <
      (R.subdivision P hP).parameter i.succ := by simpa only [hk] using ht.2
  have hlo : i.castSucc < k := (R.subdivision P hP).parameter.lt_iff_lt.mp hloValue
  have hhi : k < i.succ := (R.subdivision P hP).parameter.lt_iff_lt.mp hhiValue
  change i.val < k.val at hlo
  change k.val < i.val + 1 at hhi
  omega

end GlobalCutRefinement

private theorem coe_mem_pieceInterior_of_mem_openSegment
    (P : ShortTorusSegment basis) (D : P.Subdivision)
    (i : Fin D.pieceCount) {x : Plane}
    (hx : x ∈ openSegment ℝ
      (AffineMap.lineMap P.start P.finish (D.parameter i.castSucc : ℝ))
      (AffineMap.lineMap P.start P.finish (D.parameter i.succ : ℝ))) :
    (x : Torus basis) ∈ D.pieceInterior i := by
  let F : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap P.start P.finish
  have hrs : (D.parameter i.castSucc : ℝ) < (D.parameter i.succ : ℝ) := by
    exact_mod_cast D.parameter.strictMono (by change i.val < i.val + 1; omega)
  rw [← image_openSegment ℝ F (D.parameter i.castSucc : ℝ)
    (D.parameter i.succ : ℝ)] at hx
  obtain ⟨t, ht, htx⟩ := hx
  rw [openSegment_eq_Ioo hrs] at ht
  let t' : unitInterval :=
    ⟨t, (D.parameter i.castSucc).property.1.trans ht.1.le,
      ht.2.le.trans (D.parameter i.succ).property.2⟩
  refine ⟨t', ?_, ?_⟩
  · exact_mod_cast ht
  · change ((F t : Plane) : Torus basis) = (x : Torus basis)
    rw [htx]

private theorem projection_image_translate_segment (z : lattice basis) (a b : Plane) :
    (fun x : Plane => (x : Torus basis)) ''
        segment ℝ ((z : Plane) + a) ((z : Plane) + b) =
      (fun x : Plane => (x : Torus basis)) '' segment ℝ a b := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← segment_translate_image ℝ (z : Plane) a b] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, hy, ?_⟩
    have hz : (((z : Plane) : Torus basis)) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr z.property
    change (y : Torus basis) = (((z : Plane) + y : Plane) : Torus basis)
    rw [QuotientAddGroup.mk_add, hz, zero_add]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(z : Plane) + y, ?_, ?_⟩
    · rw [← segment_translate_image ℝ (z : Plane) a b]
      exact ⟨y, hy, rfl⟩
    · have hz : (((z : Plane) : Torus basis)) = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr z.property
      change (((z : Plane) + y : Plane) : Torus basis) = (y : Torus basis)
      rw [QuotientAddGroup.mk_add, hz, zero_add]

namespace ExactGlobalCutRefinement

variable {s : Finset (ShortTorusSegment basis)}

/-- Two parallel atoms of the exact canonical refinement which share two
distinct projected points have the same closed carrier. -/
theorem pieceCarrier_eq_of_parallel_of_two_common_points
    (R : ExactGlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s) (hPshort : P.StronglyShort)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s) (hQshort : Q.StronglyShort)
    (hparallel : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount)
    {q₁ q₂ : Torus basis}
    (hq₁ : q₁ ∈ (R.subdivision P hP).pieceCarrier i ∩
      (R.subdivision Q hQ).pieceCarrier j)
    (hq₂ : q₂ ∈ (R.subdivision P hP).pieceCarrier i ∩
      (R.subdivision Q hQ).pieceCarrier j)
    (hqne : q₁ ≠ q₂) :
    (R.subdivision P hP).pieceCarrier i =
      (R.subdivision Q hQ).pieceCarrier j := by
  let DP := R.subdivision P hP
  let DQ := R.subdivision Q hQ
  change q₁ ∈ DP.pieceCarrier i ∩ DQ.pieceCarrier j at hq₁
  change q₂ ∈ DP.pieceCarrier i ∩ DQ.pieceCarrier j at hq₂
  obtain ⟨u₁, hu₁, hu₁q⟩ := hq₁.1
  obtain ⟨v₁, hv₁, hv₁q⟩ := hq₁.2
  obtain ⟨u₂, hu₂, hu₂q⟩ := hq₂.1
  obtain ⟨v₂, hv₂, hv₂q⟩ := hq₂.2
  let x₁ := AffineMap.lineMap P.start P.finish (u₁ : ℝ)
  let x₂ := AffineMap.lineMap P.start P.finish (u₂ : ℝ)
  let y₁ := AffineMap.lineMap Q.start Q.finish (v₁ : ℝ)
  let y₂ := AffineMap.lineMap Q.start Q.finish (v₂ : ℝ)
  have hx₁q : (x₁ : Torus basis) = q₁ := by
    change torusSegmentPath basis P.start P.finish u₁ = q₁
    exact hu₁q
  have hx₂q : (x₂ : Torus basis) = q₂ := by
    change torusSegmentPath basis P.start P.finish u₂ = q₂
    exact hu₂q
  have hy₁q : (y₁ : Torus basis) = q₁ := by
    change torusSegmentPath basis Q.start Q.finish v₁ = q₁
    exact hv₁q
  have hy₂q : (y₂ : Torus basis) = q₂ := by
    change torusSegmentPath basis Q.start Q.finish v₂ = q₂
    exact hv₂q
  let z₁ : lattice basis :=
    ⟨x₁ - y₁, QuotientAddGroup.eq_iff_sub_mem.mp (hx₁q.trans hy₁q.symm)⟩
  let z₂ : lattice basis :=
    ⟨x₂ - y₂, QuotientAddGroup.eq_iff_sub_mem.mp (hx₂q.trans hy₂q.symm)⟩
  have hz₁ : (z₁ : Plane) + y₁ = x₁ := by
    change (x₁ - y₁) + y₁ = x₁
    abel
  have hz₂ : (z₂ : Plane) + y₂ = x₂ := by
    change (x₂ - y₂) + y₂ = x₂
    abel
  have hshort := P.sum_length_lt_systole_of_stronglyShort Q hPshort hQshort
  have hzEq : z₁ = z₂ := lattice_shifts_eq_of_short_segment_parameters
    P Q hshort u₁ u₂ v₁ v₂ z₁ z₂ hz₁ hz₂
  rw [← hzEq] at hz₂
  let p₀ := AffineMap.lineMap P.start P.finish (DP.parameter i.castSucc : ℝ)
  let p₁ := AffineMap.lineMap P.start P.finish (DP.parameter i.succ : ℝ)
  let r₀ := AffineMap.lineMap Q.start Q.finish (DQ.parameter j.castSucc : ℝ)
  let r₁ := AffineMap.lineMap Q.start Q.finish (DQ.parameter j.succ : ℝ)
  have hp₀p₁ : p₀ ≠ p₁ := by
    intro h
    have hParam := (AffineMap.lineMap_injective ℝ P.start_ne_finish) h
    have hParam' : DP.parameter i.castSucc = DP.parameter i.succ := Subtype.ext hParam
    have hIndex := DP.parameter.injective hParam'
    have hVal := congrArg Fin.val hIndex
    simp at hVal
  have hr₀r₁ : r₀ ≠ r₁ := by
    intro h
    have hParam := (AffineMap.lineMap_injective ℝ Q.start_ne_finish) h
    have hParam' : DQ.parameter j.castSucc = DQ.parameter j.succ := Subtype.ext hParam
    have hIndex := DQ.parameter.injective hParam'
    have hVal := congrArg Fin.val hIndex
    simp at hVal
  have hzr₀r₁ : (z₁ : Plane) + r₀ ≠ (z₁ : Plane) + r₁ := by
    exact fun h => hr₀r₁ (add_left_cancel h)
  have huNe : (u₁ : ℝ) ≠ (u₂ : ℝ) := by
    intro h
    apply hqne
    have huEq : u₁ = u₂ := Subtype.ext h
    exact hu₁q.symm.trans (huEq ▸ hu₂q)
  have hvNe : (v₁ : ℝ) ≠ (v₂ : ℝ) := by
    intro h
    apply hqne
    have hvEq : v₁ = v₂ := Subtype.ext h
    exact hv₁q.symm.trans (hvEq ▸ hv₂q)
  change (DP.parameter i.castSucc : ℝ) ≤ (u₁ : ℝ) ∧
    (u₁ : ℝ) ≤ (DP.parameter i.succ : ℝ) at hu₁
  change (DP.parameter i.castSucc : ℝ) ≤ (u₂ : ℝ) ∧
    (u₂ : ℝ) ≤ (DP.parameter i.succ : ℝ) at hu₂
  change (DQ.parameter j.castSucc : ℝ) ≤ (v₁ : ℝ) ∧
    (v₁ : ℝ) ≤ (DQ.parameter j.succ : ℝ) at hv₁
  change (DQ.parameter j.castSucc : ℝ) ≤ (v₂ : ℝ) ∧
    (v₂ : ℝ) ≤ (DQ.parameter j.succ : ℝ) at hv₂
  let um : ℝ := ((u₁ : ℝ) + (u₂ : ℝ)) / 2
  let vm : ℝ := ((v₁ : ℝ) + (v₂ : ℝ)) / 2
  have hum : um ∈ Ioo (DP.parameter i.castSucc : ℝ)
      (DP.parameter i.succ : ℝ) := by
    rcases huNe.lt_or_gt with h | h
    · constructor <;> dsimp [um] <;> linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
    · constructor <;> dsimp [um] <;> linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
  have hvm : vm ∈ Ioo (DQ.parameter j.castSucc : ℝ)
      (DQ.parameter j.succ : ℝ) := by
    rcases hvNe.lt_or_gt with h | h
    · constructor <;> dsimp [vm] <;> linarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
    · constructor <;> dsimp [vm] <;> linarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
  let xm := AffineMap.lineMap P.start P.finish um
  let ym := AffineMap.lineMap Q.start Q.finish vm
  have hmid : (z₁ : Plane) + ym = xm := by
    dsimp [xm, ym, um, vm, x₁, x₂, y₁, y₂] at hz₁ hz₂ ⊢
    simp only [AffineMap.lineMap_apply_module'] at hz₁ hz₂ ⊢
    ext k
    have h₁ := congrArg (fun w : Plane => w k) hz₁
    have h₂ := congrArg (fun w : Plane => w k) hz₂
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
    linear_combination (1 / 2 : ℝ) * h₁ + (1 / 2 : ℝ) * h₂
  have hinter :
      (openSegment ℝ p₀ p₁ ∩
        openSegment ℝ ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁)).Nonempty := by
    refine ⟨xm, lineMap_mem_atom_openSegment P.start P.finish
      (by exact_mod_cast DP.parameter.strictMono (by change i.val < i.val + 1; omega)) hum, ?_⟩
    rw [← hmid, mem_openSegment_translate ℝ]
    exact lineMap_mem_atom_openSegment Q.start Q.finish
      (by exact_mod_cast DQ.parameter.strictMono (by change j.val < j.val + 1; omega)) hvm
  have hzproj : (((z₁ : Plane) : Torus basis)) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr z₁.property
  have hp₀cut : (p₀ : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
    change torusSegmentPath basis P.start P.finish (DP.parameter i.castSucc) ∈
      shortTorusSegmentGlobalCutSet s
    exact R.parameters_mem_cuts P hP i.castSucc
  have hp₁cut : (p₁ : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
    change torusSegmentPath basis P.start P.finish (DP.parameter i.succ) ∈
      shortTorusSegmentGlobalCutSet s
    exact R.parameters_mem_cuts P hP i.succ
  have hr₀cut : (r₀ : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
    change torusSegmentPath basis Q.start Q.finish (DQ.parameter j.castSucc) ∈
      shortTorusSegmentGlobalCutSet s
    exact R.parameters_mem_cuts Q hQ j.castSucc
  have hr₁cut : (r₁ : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
    change torusSegmentPath basis Q.start Q.finish (DQ.parameter j.succ) ∈
      shortTorusSegmentGlobalCutSet s
    exact R.parameters_mem_cuts Q hQ j.succ
  have hp₀not : p₀ ∉ openSegment ℝ ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁) := by
    intro hp₀
    rw [← openSegment_translate_image ℝ (z₁ : Plane) r₀ r₁] at hp₀
    obtain ⟨y, hy, hyEq⟩ := hp₀
    have hyPiece : (y : Torus basis) ∈ DQ.pieceInterior j :=
      coe_mem_pieceInterior_of_mem_openSegment Q DQ j hy
    have hyProj : (y : Torus basis) = (p₀ : Torus basis) := by
      have h := congrArg (fun w : Plane => (w : Torus basis)) hyEq
      change (((z₁ : Plane) + y : Plane) : Torus basis) = (p₀ : Torus basis) at h
      rw [QuotientAddGroup.mk_add, hzproj, zero_add] at h
      exact h
    exact (R.toGlobalCutRefinement.cut_not_mem_pieceInterior Q hQ j hp₀cut) (hyProj ▸ hyPiece)
  have hp₁not : p₁ ∉ openSegment ℝ ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁) := by
    intro hp₁
    rw [← openSegment_translate_image ℝ (z₁ : Plane) r₀ r₁] at hp₁
    obtain ⟨y, hy, hyEq⟩ := hp₁
    have hyPiece : (y : Torus basis) ∈ DQ.pieceInterior j :=
      coe_mem_pieceInterior_of_mem_openSegment Q DQ j hy
    have hyProj : (y : Torus basis) = (p₁ : Torus basis) := by
      have h := congrArg (fun w : Plane => (w : Torus basis)) hyEq
      change (((z₁ : Plane) + y : Plane) : Torus basis) = (p₁ : Torus basis) at h
      rw [QuotientAddGroup.mk_add, hzproj, zero_add] at h
      exact h
    exact (R.toGlobalCutRefinement.cut_not_mem_pieceInterior Q hQ j hp₁cut) (hyProj ▸ hyPiece)
  have hr₀not : (z₁ : Plane) + r₀ ∉ openSegment ℝ p₀ p₁ := by
    intro hr₀
    have hzPiece : (((z₁ : Plane) + r₀ : Plane) : Torus basis) ∈ DP.pieceInterior i :=
      coe_mem_pieceInterior_of_mem_openSegment P DP i hr₀
    have hzProj : (((z₁ : Plane) + r₀ : Plane) : Torus basis) =
        (r₀ : Torus basis) := by
      rw [QuotientAddGroup.mk_add, hzproj, zero_add]
    exact (R.toGlobalCutRefinement.cut_not_mem_pieceInterior P hP i hr₀cut) (hzProj ▸ hzPiece)
  have hr₁not : (z₁ : Plane) + r₁ ∉ openSegment ℝ p₀ p₁ := by
    intro hr₁
    have hzPiece : (((z₁ : Plane) + r₁ : Plane) : Torus basis) ∈ DP.pieceInterior i :=
      coe_mem_pieceInterior_of_mem_openSegment P DP i hr₁
    have hzProj : (((z₁ : Plane) + r₁ : Plane) : Torus basis) =
        (r₁ : Torus basis) := by
      rw [QuotientAddGroup.mk_add, hzproj, zero_add]
    exact (R.toGlobalCutRefinement.cut_not_mem_pieceInterior P hP i hr₁cut) (hzProj ▸ hzPiece)
  have hAtomParallel : parallelogramDet (p₁ - p₀)
      (((z₁ : Plane) + r₁) - ((z₁ : Plane) + r₀)) = 0 := by
    rw [add_sub_add_left_eq_sub]
    exact parallelogramDet_atom_directions P.start P.finish Q.start Q.finish
      (DP.parameter i.castSucc : ℝ) (DP.parameter i.succ : ℝ)
      (DQ.parameter j.castSucc : ℝ) (DQ.parameter j.succ : ℝ) hparallel
  have hPlanar : segment ℝ p₀ p₁ =
      segment ℝ ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁) :=
    segment_eq_of_parallel_of_openSegment_inter_nonempty p₀ p₁
      ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁)
      hp₀p₁ hzr₀r₁ hAtomParallel hinter hp₀not hp₁not hr₀not hr₁not
  have hPCarrier := DP.pieceCarrier_eq_projection_image_segment i
  have hQCarrier := DQ.pieceCarrier_eq_projection_image_segment j
  change DP.pieceCarrier i = (fun x : Plane => (x : Torus basis)) '' segment ℝ p₀ p₁ at hPCarrier
  change DQ.pieceCarrier j = (fun x : Plane => (x : Torus basis)) '' segment ℝ r₀ r₁ at hQCarrier
  change DP.pieceCarrier i = DQ.pieceCarrier j
  calc
    DP.pieceCarrier i = (fun x : Plane => (x : Torus basis)) '' segment ℝ p₀ p₁ := hPCarrier
    _ = (fun x : Plane => (x : Torus basis)) ''
        segment ℝ ((z₁ : Plane) + r₀) ((z₁ : Plane) + r₁) := by rw [hPlanar]
    _ = (fun x : Plane => (x : Torus basis)) '' segment ℝ r₀ r₁ :=
      projection_image_translate_segment z₁ r₀ r₁
    _ = DQ.pieceCarrier j := hQCarrier.symm

/-- Parallel strongly short atoms in the exact canonical refinement either
have equal closed carriers or Hausdorff-null overlap. -/
theorem pieceCarrier_eq_or_hausdorffMeasure_inter_eq_zero_of_parallel
    (R : ExactGlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s) (hPshort : P.StronglyShort)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s) (hQshort : Q.StronglyShort)
    (hparallel : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    (R.subdivision P hP).pieceCarrier i = (R.subdivision Q hQ).pieceCarrier j ∨
      (μH[1] : Measure (Torus basis))
        ((R.subdivision P hP).pieceCarrier i ∩
          (R.subdivision Q hQ).pieceCarrier j) = 0 := by
  let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  let A := (R.subdivision P hP).pieceCarrier i ∩
    (R.subdivision Q hQ).pieceCarrier j
  by_cases hA : A.Subsingleton
  · right
    exact hA.countable.measure_zero _
  · left
    obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Set.not_subsingleton_iff.mp hA
    exact R.pieceCarrier_eq_of_parallel_of_two_common_points P hP hPshort Q hQ hQshort
      hparallel i j hq₁ hq₂ hqne

/-- Any two atoms of a strongly short finite family in the exact canonical
refinement have equal closed carriers or Hausdorff-null overlap. -/
theorem pieceCarrier_eq_or_hausdorffMeasure_inter_eq_zero
    (R : ExactGlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s) (hPshort : P.StronglyShort)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s) (hQshort : Q.StronglyShort)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    (R.subdivision P hP).pieceCarrier i = (R.subdivision Q hQ).pieceCarrier j ∨
      (μH[1] : Measure (Torus basis))
        ((R.subdivision P hP).pieceCarrier i ∩
          (R.subdivision Q hQ).pieceCarrier j) = 0 := by
  by_cases hparallel :
      parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0
  · exact R.pieceCarrier_eq_or_hausdorffMeasure_inter_eq_zero_of_parallel
      P hP hPshort Q hQ hQshort hparallel i j
  · exact Or.inr (R.toGlobalCutRefinement.hausdorffMeasure_inter_pieceCarrier_of_det_ne_zero
      P hP Q hQ hparallel i j)

end ExactGlobalCutRefinement

end MinMax.FlatTorus
