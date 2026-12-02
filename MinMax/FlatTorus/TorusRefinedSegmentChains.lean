import MinMax.FlatTorus.TorusPolyhedralCommonSegmentRefinement

/-! # Short segments representing consecutive subdivision pieces -/

namespace MinMax.FlatTorus.ShortTorusSegment.Subdivision

open Function Set
open scoped ENNReal

variable {basis : LatticeBasis} {P : ShortTorusSegment basis}

theorem parameterNat_castSucc (D : P.Subdivision) (j : Fin D.pieceCount) :
    D.parameterNat j.val = D.parameter j.castSucc := by
  rw [parameterNat, dite_eq_left (Nat.lt_succ_of_lt j.isLt)]
  rfl

theorem parameterNat_succ (D : P.Subdivision) (j : Fin D.pieceCount) :
    D.parameterNat (j.val + 1) = D.parameter j.succ := by
  rw [parameterNat, dite_eq_left (Nat.succ_lt_succ j.isLt)]
  rfl

private theorem dist_pointNat_succ (D : P.Subdivision) (j : Fin D.pieceCount) :
    dist (D.pointNat (j.val + 1)) (D.pointNat j.val) =
      dist (D.parameter j.succ : ℝ) (D.parameter j.castSucc : ℝ) * ‖P.finish - P.start‖ := by
  rw [pointNat, pointNat, D.parameterNat_castSucc j, D.parameterNat_succ j, dist_lineMap_lineMap,
    dist_comm P.start P.finish, dist_eq_norm P.finish P.start]

private theorem norm_pointNat_sub_le (D : P.Subdivision) (j : Fin D.pieceCount) :
    ‖D.pointNat (j.val + 1) - D.pointNat j.val‖ ≤ ‖P.finish - P.start‖ := by
  have huv : (D.parameter j.castSucc : ℝ) ≤ D.parameter j.succ :=
    D.parameter.monotone Fin.castSucc_lt_succ.le
  rw [← dist_eq_norm, D.dist_pointNat_succ j, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    linarith [(D.parameter j.castSucc).property.1, (D.parameter j.succ).property.2])

/-- The ordered interval of a subdivision is itself a short segment. -/
noncomputable def pieceSegment (D : P.Subdivision) (j : Fin D.pieceCount) : ShortTorusSegment basis := by
  let a := D.pointNat j.val
  let b := D.pointNat (j.val + 1)
  let u := D.parameter j.castSucc
  let v := D.parameter j.succ
  have hD : dist b a = dist (v : ℝ) (u : ℝ) * ‖P.finish - P.start‖ := D.dist_pointNat_succ j
  have huv : (u : ℝ) < v := D.parameter.strictMono Fin.castSucc_lt_succ
  have hab : a ≠ b := by
    intro he
    rw [he, dist_self] at hD
    exact (mul_pos (dist_pos.mpr huv.ne.symm)
      (norm_pos_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm))).ne' hD.symm
  exact ⟨a, b, hab, (ENNReal.ofReal_le_ofReal (D.norm_pointNat_sub_le j)).trans_lt P.short⟩

theorem norm_pieceSegment_le (D : P.Subdivision) (j : Fin D.pieceCount) :
    ‖(D.pieceSegment j).finish - (D.pieceSegment j).start‖ ≤ ‖P.finish - P.start‖ :=
  D.norm_pointNat_sub_le j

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

/-- Piece endpoints agree with the original projected path at their
ordered parameters. -/
theorem pieceSegment_endpoints (D : P.Subdivision) (j : Fin D.pieceCount) :
    ((D.pieceSegment j).start : Torus basis) = torusSegmentPath basis P.start P.finish (D.parameter j.castSucc) ∧
    ((D.pieceSegment j).finish : Torus basis) = torusSegmentPath basis P.start P.finish (D.parameter j.succ) := by
  constructor
  · change (D.pointNat j.val : Torus basis) =
      ((AffineMap.lineMap P.start P.finish (D.parameter j.castSucc : ℝ) : Plane) : Torus basis)
    rw [pointNat, D.parameterNat_castSucc j]
  · change (D.pointNat (j.val + 1) : Torus basis) =
      ((AffineMap.lineMap P.start P.finish (D.parameter j.succ : ℝ) : Plane) : Torus basis)
    rw [pointNat, D.parameterNat_succ j]

/-- The straight parametrization of a short piece enters the relative
interior of its original subdivision interval. -/
theorem torusSegmentPath_pieceSegment_mem_pieceInterior (D : P.Subdivision) (j : Fin D.pieceCount)
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    torusSegmentPath basis (D.pieceSegment j).start (D.pieceSegment j).finish t ∈ D.pieceInterior j := by
  let u := D.parameter j.castSucc
  let v := D.parameter j.succ
  have huv : (u : ℝ) < v := D.parameter.strictMono Fin.castSucc_lt_succ
  have ht₀ : 0 < (t : ℝ) := ht.1
  have ht₁ : (t : ℝ) < 1 := ht.2
  let w : ℝ := (u : ℝ) + (t : ℝ) * ((v : ℝ) - u)
  have huw : (u : ℝ) < w := lt_add_of_pos_right _ (mul_pos ht₀ (sub_pos.mpr huv))
  have hwv : w < (v : ℝ) := by
    have hm := mul_lt_mul_of_pos_right ht₁ (sub_pos.mpr huv)
    dsimp [w]
    linarith
  let r : unitInterval := ⟨w, u.property.1.trans huw.le, hwv.le.trans v.property.2⟩
  refine ⟨r, ⟨huw, hwv⟩, ?_⟩
  change ((AffineMap.lineMap P.start P.finish w : Plane) : Torus basis) =
    ((AffineMap.lineMap (D.pointNat j.val) (D.pointNat (j.val + 1)) (t : ℝ) : Plane) : Torus basis)
  apply congrArg (fun x : Plane => (x : Torus basis))
  rw [pointNat, pointNat, D.parameterNat_castSucc j, D.parameterNat_succ j]
  simp only [w, u, v, AffineMap.lineMap_apply_module']
  module

/-- The oriented measure of a source segment is the sum over its short pieces. -/
theorem vectorMeasure_eq_sum_pieceSegment (D : P.Subdivision) :
    P.vectorMeasure = ∑ j : Fin D.pieceCount, (D.pieceSegment j).vectorMeasure := by
  rw [D.vectorMeasure_eq_sum]
  exact (Fin.sum_univ_eq_sum_range (fun j =>
    torusSegmentVectorMeasure basis (D.pointNat j) (D.pointNat (j + 1))) D.pieceCount).symm

end MinMax.FlatTorus.ShortTorusSegment.Subdivision
