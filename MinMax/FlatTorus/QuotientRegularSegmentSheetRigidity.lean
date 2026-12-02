import MinMax.FlatTorus.AffinePerimeterSymmetry
import MinMax.FlatTorus.TorusPolyhedralCollinearRefinement

/-!
# Rigidity of strongly short regular segment sheets

Strong shortness makes the projected affine parameterization isometric up to
the constant segment speed.  A carrier-preserving affine isometry must
therefore fix the midpoint, and a trivial midpoint stabilizer separates all
translated closed carriers.
-/

namespace MinMax.FlatTorus

open Function Metric Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Below half the lattice systole, projection to the flat torus preserves
the norm of a plane displacement. -/
theorem norm_coe_eq_norm_of_two_mul_lt_latticeSystole (v : Plane)
    (h : ENNReal.ofReal (2 * ‖v‖) < latticeSystole basis) :
    ‖(v : Torus basis)‖ = ‖v‖ := by
  apply le_antisymm QuotientAddGroup.norm_mk_le_norm
  apply QuotientAddGroup.le_norm_iff.mpr
  intro w hw
  by_contra! hwv
  let z : lattice basis := ⟨v - w, QuotientAddGroup.eq_iff_sub_mem.mp hw.symm⟩
  have hz : z = 0 := by
    by_contra hz
    have hNorm : ‖(z : Plane)‖ < 2 * ‖v‖ := by
      change ‖v - w‖ < 2 * ‖v‖
      exact (norm_sub_le v w).trans_lt (by linarith)
    have hTwoPos : 0 < 2 * ‖v‖ := lt_of_le_of_lt (norm_nonneg (z : Plane)) hNorm
    have hSys : latticeSystole basis < ENNReal.ofReal (2 * ‖v‖) :=
      (latticeSystole_le_norm hz).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hTwoPos).mpr hNorm)
    exact (not_lt_of_ge hSys.le) h
  have hvw : v = w := sub_eq_zero.mp (congrArg Subtype.val hz)
  exact (lt_irrefl ‖v‖) (hvw ▸ hwv)

namespace ShortTorusSegment

/-- The midpoint parameter of a closed segment. -/
noncomputable def midpointParameter : unitInterval := ⟨1 / 2, by norm_num⟩

@[simp] theorem coe_midpointParameter : (midpointParameter : ℝ) = 1 / 2 := rfl

private theorem eq_zero_one_or_eq_one_zero_of_dist_eq_one (s t : unitInterval)
    (h : dist s t = 1) : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h' : |(s : ℝ) - (t : ℝ)| = 1 := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using h
  rw [abs_eq (by norm_num)] at h'
  rcases h' with hst | hst
  · right
    have hs : (s : ℝ) = 1 := by linarith [s.property.2, t.property.1]
    have ht : (t : ℝ) = 0 := by linarith [s.property.2, t.property.1]
    exact ⟨Subtype.ext hs, Subtype.ext ht⟩
  · left
    have hs : (s : ℝ) = 0 := by linarith [s.property.1, t.property.2]
    have ht : (t : ℝ) = 1 := by linarith [s.property.1, t.property.2]
    exact ⟨Subtype.ext hs, Subtype.ext ht⟩

/-- The projected parameterization of a strongly short segment has exactly
the Euclidean affine distance formula. -/
theorem dist_torusSegmentPath_eq_of_stronglyShort (P : ShortTorusSegment basis)
    (hP : P.StronglyShort) (s t : unitInterval) :
    dist (torusSegmentPath basis P.start P.finish s)
        (torusSegmentPath basis P.start P.finish t) =
      dist s t * ‖P.finish - P.start‖ := by
  rw [dist_eq_norm]
  change ‖((AffineMap.lineMap P.start P.finish (s : ℝ) -
      AffineMap.lineMap P.start P.finish (t : ℝ) : Plane) : Torus basis)‖ = _
  rw [norm_coe_eq_norm_of_two_mul_lt_latticeSystole]
  · rw [← dist_eq_norm, dist_lineMap_lineMap]
    simp only [Subtype.dist_eq, dist_eq_norm]
    rw [show P.start - P.finish = -(P.finish - P.start) by abel, norm_neg]
  · apply (ENNReal.ofReal_le_ofReal ?_).trans_lt hP
    rw [← dist_eq_norm, dist_lineMap_lineMap]
    simp only [dist_eq_norm]
    rw [show P.start - P.finish = -(P.finish - P.start) by abel, norm_neg]
    have hst : ‖(s : ℝ) - (t : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [s.property.1, t.property.2],
        by linarith [s.property.2, t.property.1]⟩
    nlinarith [norm_nonneg (P.finish - P.start)]

/-- The midpoint is the unique carrier point at half the segment length from
the initial endpoint. -/
theorem eq_midpoint_of_mem_carrier_of_dist_start_eq_half
    (P : ShortTorusSegment basis) (hP : P.StronglyShort) {q : Torus basis}
    (hq : q ∈ P.carrier)
    (hDist : dist q (torusSegmentPath basis P.start P.finish 0) =
      ‖P.finish - P.start‖ / 2) :
    q = torusSegmentPath basis P.start P.finish midpointParameter := by
  change q ∈ range (torusSegmentPath basis P.start P.finish) at hq
  obtain ⟨r, hr⟩ := hq
  have hLenPos : 0 < ‖P.finish - P.start‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  have hParam : dist r (0 : unitInterval) * ‖P.finish - P.start‖ =
      ‖P.finish - P.start‖ / 2 := by
    calc
      _ = dist (torusSegmentPath basis P.start P.finish r)
          (torusSegmentPath basis P.start P.finish 0) :=
        (P.dist_torusSegmentPath_eq_of_stronglyShort hP r 0).symm
      _ = dist q (torusSegmentPath basis P.start P.finish 0) := by rw [hr]
      _ = _ := hDist
  have hrHalf : (r : ℝ) = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq] at hParam
    change |(r : ℝ) - 0| * ‖P.finish - P.start‖ =
      ‖P.finish - P.start‖ / 2 at hParam
    rw [sub_zero, abs_of_nonneg r.property.1] at hParam
    nlinarith
  have hrMid : r = midpointParameter := Subtype.ext hrHalf
  exact hr.symm.trans (congrArg (torusSegmentPath basis P.start P.finish) hrMid)

end ShortTorusSegment

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- An affine torus isometry preserving the closed carrier of a strongly
short segment fixes its projected midpoint. -/
theorem smul_midpoint_eq_of_carrier_eq (P : ShortTorusSegment basis)
    (hP : P.StronglyShort) (g : G)
    (hCarrier : (A.smulHomeomorph g) '' P.carrier = P.carrier) :
    A.smulHomeomorph g
        (torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter) =
      torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter := by
  let _ := A.torusMulAction
  let F := torusSegmentPath basis P.start P.finish
  have hStart : F 0 ∈ P.carrier := ⟨0, rfl⟩
  have hFinish : F 1 ∈ P.carrier := ⟨1, rfl⟩
  have hGStart : A.smulHomeomorph g (F 0) ∈ P.carrier := by
    rw [← hCarrier]
    exact ⟨F 0, hStart, rfl⟩
  have hGFinish : A.smulHomeomorph g (F 1) ∈ P.carrier := by
    rw [← hCarrier]
    exact ⟨F 1, hFinish, rfl⟩
  change A.smulHomeomorph g (F 0) ∈ range F at hGStart
  change A.smulHomeomorph g (F 1) ∈ range F at hGFinish
  obtain ⟨s, hs⟩ := hGStart
  obtain ⟨t, ht⟩ := hGFinish
  have hLenNe : ‖P.finish - P.start‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  have hFull : dist (F s) (F t) = ‖P.finish - P.start‖ := by
    rw [hs, ht]
    change dist (g • F 0) (g • F 1) = ‖P.finish - P.start‖
    rw [(A.isometry_smul g).dist_eq]
    simpa [F, Subtype.dist_eq, Real.dist_eq] using
      P.dist_torusSegmentPath_eq_of_stronglyShort hP 0 1
  have hst : dist s t = 1 := by
    apply mul_right_cancel₀ hLenNe
    calc
      dist s t * ‖P.finish - P.start‖ = dist (F s) (F t) :=
        (P.dist_torusSegmentPath_eq_of_stronglyShort hP s t).symm
      _ = ‖P.finish - P.start‖ := hFull
      _ = 1 * ‖P.finish - P.start‖ := (one_mul _).symm
  have hMid : F ShortTorusSegment.midpointParameter ∈ P.carrier :=
    ⟨ShortTorusSegment.midpointParameter, rfl⟩
  have hGMid : A.smulHomeomorph g (F ShortTorusSegment.midpointParameter) ∈ P.carrier := by
    rw [← hCarrier]
    exact ⟨F ShortTorusSegment.midpointParameter, hMid, rfl⟩
  rcases ShortTorusSegment.eq_zero_one_or_eq_one_zero_of_dist_eq_one s t hst with
    ⟨hs0, ht1⟩ | ⟨hs1, ht0⟩
  · subst s
    subst t
    have hFixStart : A.smulHomeomorph g (F 0) = F 0 := hs.symm
    apply P.eq_midpoint_of_mem_carrier_of_dist_start_eq_half hP hGMid
    rw [← hFixStart]
    change dist (g • F ShortTorusSegment.midpointParameter) (g • F 0) = _
    rw [(A.isometry_smul g).dist_eq]
    rw [P.dist_torusSegmentPath_eq_of_stronglyShort hP]
    norm_num [F, ShortTorusSegment.midpointParameter, Subtype.dist_eq, Real.dist_eq]
    ring
  · subst s
    subst t
    have hFinishToStart : A.smulHomeomorph g (F 1) = F 0 := ht.symm
    apply P.eq_midpoint_of_mem_carrier_of_dist_start_eq_half hP hGMid
    rw [← hFinishToStart]
    change dist (g • F ShortTorusSegment.midpointParameter) (g • F 1) = _
    rw [(A.isometry_smul g).dist_eq]
    rw [P.dist_torusSegmentPath_eq_of_stronglyShort hP]
    norm_num [F, ShortTorusSegment.midpointParameter, Subtype.dist_eq, Real.dist_eq]
    ring

/-- Triviality of the midpoint stabilizer implies triviality of the setwise
stabilizer of the closed segment carrier. -/
theorem eq_one_of_carrier_eq_of_midpointStabilizer
    (P : ShortTorusSegment basis) (hP : P.StronglyShort)
    (hFree : ∀ g : G,
      A.smulHomeomorph g
          (torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter) =
        torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter →
      g = 1)
    (g : G) (hCarrier : (A.smulHomeomorph g) '' P.carrier = P.carrier) :
    g = 1 :=
  hFree g (A.smul_midpoint_eq_of_carrier_eq P hP g hCarrier)

private theorem image_smulHomeomorph_mul (g k : G) (s : Set (Torus basis)) :
    (A.smulHomeomorph (g * k)) '' s =
      (A.smulHomeomorph g) '' ((A.smulHomeomorph k) '' s) := by
  let _ := A.torusMulAction
  rw [image_image]
  congr 1
  funext x
  change (g * k) • x = g • k • x
  rw [mul_smul]

/-- If the projected midpoint has trivial stabilizer, distinct group elements
give distinct translated closed carriers. -/
theorem carrierTranslate_injective_of_midpointStabilizer
    (P : ShortTorusSegment basis) (hP : P.StronglyShort)
    (hFree : ∀ g : G,
      A.smulHomeomorph g
          (torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter) =
        torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter →
      g = 1) :
    Injective fun g : G => (A.smulHomeomorph g) '' P.carrier := by
  let _ := A.torusMulAction
  intro g k hCarrier
  change (A.smulHomeomorph g) '' P.carrier =
    (A.smulHomeomorph k) '' P.carrier at hCarrier
  have hPreserve : (A.smulHomeomorph (k⁻¹ * g)) '' P.carrier = P.carrier := by
    rw [A.image_smulHomeomorph_mul, hCarrier, ← A.image_smulHomeomorph_mul,
      inv_mul_cancel]
    change (fun x : Torus basis => (1 : G) • x) '' P.carrier = P.carrier
    simp
  have hOne := A.eq_one_of_carrier_eq_of_midpointStabilizer
    P hP hFree (k⁻¹ * g) hPreserve
  exact (inv_mul_eq_one.mp hOne).symm

/-- The translated closed carriers of a strongly short segment are pairwise
distinct when its midpoint has trivial stabilizer. -/
theorem pairwise_ne_carrierTranslate_of_midpointStabilizer
    (P : ShortTorusSegment basis) (hP : P.StronglyShort)
    (hFree : ∀ g : G,
      A.smulHomeomorph g
          (torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter) =
        torusSegmentPath basis P.start P.finish ShortTorusSegment.midpointParameter →
      g = 1) :
    Pairwise fun g k : G =>
      (A.smulHomeomorph g) '' P.carrier ≠ (A.smulHomeomorph k) '' P.carrier := by
  intro g k hgk hCarrier
  exact hgk (A.carrierTranslate_injective_of_midpointStabilizer P hP hFree hCarrier)

end AffineTorusAction

end MinMax.FlatTorus
