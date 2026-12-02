import MinMax.FlatTorus.TorusPolyhedralCommonSegmentRefinement

/-! # Short segments representing consecutive subdivision pieces -/

namespace MinMax.FlatTorus.ShortTorusSegment.Subdivision

open Function Set
open scoped ENNReal

variable {basis : LatticeBasis} {P : ShortTorusSegment basis}

private theorem parameterNat_castSucc (D : P.Subdivision) (j : Fin D.pieceCount) :
    D.parameterNat j.val = D.parameter j.castSucc := by
  rw [parameterNat, dite_eq_left (Nat.lt_succ_of_lt j.isLt)]
  rfl

private theorem parameterNat_succ (D : P.Subdivision) (j : Fin D.pieceCount) :
    D.parameterNat (j.val + 1) = D.parameter j.succ := by
  rw [parameterNat, dite_eq_left (Nat.succ_lt_succ j.isLt)]
  rfl

/-- The ordered interval of a subdivision is itself a short segment. -/
noncomputable def pieceSegment (D : P.Subdivision) (j : Fin D.pieceCount) : ShortTorusSegment basis := by
  let a := D.pointNat j.val
  let b := D.pointNat (j.val + 1)
  let u := D.parameter j.castSucc
  let v := D.parameter j.succ
  have hD : dist b a = dist (v : ℝ) (u : ℝ) * ‖P.finish - P.start‖ := by
    change dist (AffineMap.lineMap P.start P.finish (D.parameterNat (j.val + 1)))
      (AffineMap.lineMap P.start P.finish (D.parameterNat j.val)) = _
    rw [D.parameterNat_castSucc j, D.parameterNat_succ j, dist_lineMap_lineMap,
      dist_comm P.start P.finish, dist_eq_norm P.finish P.start]
  have huv : (u : ℝ) < v := D.parameter.strictMono Fin.castSucc_lt_succ
  have hab : a ≠ b := by
    intro he
    rw [he, dist_self] at hD
    exact (mul_pos (dist_pos.mpr huv.ne.symm)
      (norm_pos_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm))).ne' hD.symm
  have hLen : ‖b - a‖ ≤ ‖P.finish - P.start‖ := by
    rw [← dist_eq_norm, hD, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.property.1, v.property.2])
  exact ⟨a, b, hab, (ENNReal.ofReal_le_ofReal hLen).trans_lt P.short⟩

/-- The closed carrier is the image of the segment between the lifted subdivision vertices. -/
theorem pieceCarrier_eq_projection_image_segment
    (D : P.Subdivision)
    (i : Fin D.pieceCount) :
    D.pieceCarrier i = (fun x : Plane => (x : Torus basis)) ''
      segment ℝ
        (AffineMap.lineMap P.start P.finish (D.parameter i.castSucc : ℝ))
        (AffineMap.lineMap P.start P.finish (D.parameter i.succ : ℝ)) := by
  let F : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap P.start P.finish
  have hrs : (D.parameter i.castSucc : ℝ) ≤ (D.parameter i.succ : ℝ) := by
    exact_mod_cast D.parameter.monotone (Fin.castSucc_le_succ i)
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨F (t : ℝ), ?_, rfl⟩
    rw [← image_segment ℝ F (D.parameter i.castSucc : ℝ)
      (D.parameter i.succ : ℝ)]
    refine ⟨(t : ℝ), ?_, rfl⟩
    rw [segment_eq_Icc hrs]
    exact_mod_cast ht
  · rintro ⟨x, hx, rfl⟩
    rw [← image_segment ℝ F (D.parameter i.castSucc : ℝ)
      (D.parameter i.succ : ℝ)] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [segment_eq_Icc hrs] at ht
    let t' : unitInterval :=
      ⟨t, (D.parameter i.castSucc).property.1.trans ht.1,
        ht.2.trans (D.parameter i.succ).property.2⟩
    refine ⟨t', ?_, ?_⟩
    · exact_mod_cast ht
    · rfl

/-- The segment between consecutive vertices has the carrier of the
corresponding closed subdivision piece. -/
theorem carrier_pieceSegment (D : P.Subdivision) (j : Fin D.pieceCount) :
    (D.pieceSegment j).carrier = D.pieceCarrier j := by
  change range (torusSegmentPath basis (D.pointNat j.val) (D.pointNat (j.val + 1))) = _
  rw [range_torusSegmentPath, D.pieceCarrier_eq_projection_image_segment,
    pointNat, pointNat, D.parameterNat_castSucc j, D.parameterNat_succ j]

/-- The oriented measure of a source segment is the sum over its short pieces. -/
theorem vectorMeasure_eq_sum_pieceSegment (D : P.Subdivision) :
    P.vectorMeasure = ∑ j : Fin D.pieceCount, (D.pieceSegment j).vectorMeasure := by
  rw [D.vectorMeasure_eq_sum]
  exact (Fin.sum_univ_eq_sum_range (fun j =>
    torusSegmentVectorMeasure basis (D.pointNat j) (D.pointNat (j + 1))) D.pieceCount).symm

end MinMax.FlatTorus.ShortTorusSegment.Subdivision
