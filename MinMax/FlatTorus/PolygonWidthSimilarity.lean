import MinMax.FlatTorus.LatticePolygonZonotope
import MinMax.FlatTorus.Spectrum

/-!
# Polygon spectrum under a lattice similarity

A linear map that identifies the lattices transports polygon generators
and preserves their lattice intersections. The zonotope presentation
shows that the half-perimeter scales by the norm ratio of the map.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise ENNReal

variable {basis₁ basis₂ : LatticeBasis}

/-- Restrict a linear equivalence identifying the lattices to the lattice vectors. -/
def latticeTransport (L : Plane ≃ₗ[ℝ] Plane)
    (hL : ∀ x : Plane, x ∈ lattice basis₁ ↔ L x ∈ lattice basis₂) : lattice basis₁ ≃+ lattice basis₂ where
  toFun z := ⟨L (z : Plane), (hL (z : Plane)).mp z.property⟩
  invFun z := ⟨L.symm (z : Plane), (hL (L.symm (z : Plane))).mpr (by simp [z.property])⟩
  left_inv z := Subtype.ext (L.symm_apply_apply (z : Plane))
  right_inv z := Subtype.ext (L.apply_symm_apply (z : Plane))
  map_add' a b := Subtype.ext (map_add L (a : Plane) (b : Plane))

namespace LatticePolygon

variable (L : Plane ≃ₗ[ℝ] Plane) (hL : ∀ x : Plane, x ∈ lattice basis₁ ↔ L x ∈ lattice basis₂)

/-- Transport the generators of a lattice polygon by the lattice equivalence. -/
def mapToLattice (P : LatticePolygon basis₁) : LatticePolygon basis₂ where
  generators := P.generators.map (latticeTransport L hL).toEquiv.toEmbedding
  nonempty_generators := P.nonempty_generators.map
  neg_mem_generators := by
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨-w, P.neg_mem_generators hw, (map_neg (latticeTransport L hL) w)⟩

theorem carrier_mapToLattice (P : LatticePolygon basis₁) : (P.mapToLattice L hL).carrier = L '' P.carrier := by
  have h : Subtype.val '' ((P.mapToLattice L hL).generators : Set (lattice basis₂)) =
      L '' (Subtype.val '' (P.generators : Set (lattice basis₁))) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨(w : Plane), ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨latticeTransport L hL w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩
  rw [carrier, h]
  exact (L.toLinearMap.image_convexHull _).symm

theorem latticePointCount_mapToLattice (P : LatticePolygon basis₁) :
    (P.mapToLattice L hL).latticePointCount = P.latticePointCount := by
  symm
  refine Fintype.card_congr ((latticeTransport L hL).toEquiv.subtypeEquiv fun z => ?_)
  change (z : Plane) ∈ P.carrier ↔ L (z : Plane) ∈ (P.mapToLattice L hL).carrier
  rw [carrier_mapToLattice]
  exact ⟨fun hz => ⟨(z : Plane), hz, rfl⟩, fun ⟨v, hv, he⟩ => L.injective he ▸ hv⟩

private theorem image_zonotopeCarrier (r : List (lattice basis₁)) :
    L '' zonotopeCarrier r = zonotopeCarrier (r.map (latticeTransport L hL)) := by
  induction r with
  | nil => simp [zonotopeCarrier_nil]
  | cons z r ih =>
    rw [zonotopeCarrier_cons, Set.image_add L, ih, List.map_cons, zonotopeCarrier_cons]
    have he : L '' segment ℝ 0 (z : Plane) = segment ℝ (L 0) (L (z : Plane)) :=
      image_segment ℝ L.toLinearMap.toAffineMap _ _
    rw [he, map_zero]
    rfl

theorem halfPerimeter_mapToLattice (P : LatticePolygon basis₁) {c : ℝ} (hc : 0 ≤ c)
    (hNorm : ∀ x : Plane, ‖L x‖ = c * ‖x‖) :
    (P.mapToLattice L hL).halfPerimeter = ENNReal.ofReal c * P.halfPerimeter := by
  obtain ⟨r, a, ha, _, hP⟩ := P.exists_centeredZonotope
  let E := latticeTransport L hL
  have ha' : E a + E a = (r.map E).sum := by
    rw [← E.map_add, ha, map_list_sum]
  let Q := centeredZonotope r a ha
  let Q' := centeredZonotope (r.map E) (E a) ha'
  have hP' : (P.mapToLattice L hL).carrier = Q'.carrier := by
    rw [carrier_mapToLattice, hP, centeredZonotope_carrier_eq, Set.image_add L, image_zonotopeCarrier L hL,
      Set.image_singleton, map_neg]
    change zonotopeCarrier (r.map E) + {-(E a : Plane)} = Q'.carrier
    rw [centeredZonotope_carrier_eq]
  have hPerim : P.halfPerimeter = Q.halfPerimeter := le_antisymm
    (P.halfPerimeter_mono hP.le) (Q.halfPerimeter_mono hP.ge)
  have hPerim' : (P.mapToLattice L hL).halfPerimeter = Q'.halfPerimeter := le_antisymm
    ((P.mapToLattice L hL).halfPerimeter_mono hP'.le) (Q'.halfPerimeter_mono hP'.ge)
  rw [hPerim, hPerim', halfPerimeter_centeredZonotope, halfPerimeter_centeredZonotope, ← ENNReal.ofReal_mul hc]
  have hSum (s : List (lattice basis₁)) : ((s.map E).map fun e : lattice basis₂ => ‖(e : Plane)‖).sum =
      c * (s.map fun e : lattice basis₁ => ‖(e : Plane)‖).sum := by
    induction s with
    | nil => simp
    | cons z s ih =>
      change ‖L (z : Plane)‖ + ((s.map E).map fun e : lattice basis₂ => ‖(e : Plane)‖).sum =
        c * (‖(z : Plane)‖ + (s.map fun e : lattice basis₁ => ‖(e : Plane)‖).sum)
      rw [hNorm, ih, mul_add]
  exact congrArg ENNReal.ofReal (hSum r)

end LatticePolygon

private theorem polygonWidth_le_scaled (L : Plane ≃ₗ[ℝ] Plane)
    (hL : ∀ x : Plane, x ∈ lattice basis₁ ↔ L x ∈ lattice basis₂) {c : ℝ} (hc : 0 ≤ c)
    (hNorm : ∀ x : Plane, ‖L x‖ = c * ‖x‖) (p : ℕ) :
    polygonWidth basis₂ p ≤ ENNReal.ofReal c * polygonWidth basis₁ p := by
  obtain ⟨P, hP, hEq⟩ := exists_polygonWidth_minimizer basis₁ p
  let Q := P.mapToLattice L hL
  have hQ : p + 1 ≤ Q.latticePointCount := by rw [LatticePolygon.latticePointCount_mapToLattice]; exact hP
  rw [hEq, ← P.halfPerimeter_mapToLattice L hL hc hNorm]
  exact iInf_le (fun V : {V : LatticePolygon basis₂ // p + 1 ≤ V.latticePointCount} => V.val.halfPerimeter)
    ⟨Q, hQ⟩

/-- The polygon spectrum scales by the ratio of a lattice similarity. -/
theorem polygonWidth_eq_scaled_of_similarity (L : Plane ≃ₗ[ℝ] Plane)
    (hL : ∀ x : Plane, x ∈ lattice basis₁ ↔ L x ∈ lattice basis₂) {c : ℝ} (hc : 0 < c)
    (hNorm : ∀ x : Plane, ‖L x‖ = c * ‖x‖) (p : ℕ) :
    polygonWidth basis₂ p = ENNReal.ofReal c * polygonWidth basis₁ p := by
  refine le_antisymm (polygonWidth_le_scaled L hL hc.le hNorm p) ?_
  have hL' (x : Plane) : x ∈ lattice basis₂ ↔ L.symm x ∈ lattice basis₁ := by simpa using (hL (L.symm x)).symm
  have hNorm' (x : Plane) : ‖L.symm x‖ = c⁻¹ * ‖x‖ := by
    rw [← show ‖L (L.symm x)‖ = ‖x‖ by rw [LinearEquiv.apply_symm_apply], hNorm, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  have h := mul_le_mul_of_nonneg_left (polygonWidth_le_scaled L.symm hL' (inv_nonneg.mpr hc.le) hNorm' p)
    (show 0 ≤ ENNReal.ofReal c from zero_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at h
  exact h

/-- A change of basis of the same lattice preserves all polygon widths. -/
theorem polygonWidth_eq_of_same_lattice (h : lattice basis₁ = lattice basis₂) (p : ℕ) :
    polygonWidth basis₁ p = polygonWidth basis₂ p := by
  have he (x : Plane) : x ∈ lattice basis₁ ↔ (LinearEquiv.refl ℝ Plane) x ∈ lattice basis₂ := by rw [h]; rfl
  simpa using (polygonWidth_eq_scaled_of_similarity (LinearEquiv.refl ℝ Plane) he (c := 1) zero_lt_one
    (by simp) p).symm

end MinMax.FlatTorus
