import MinMax.FlatTorus.PlanarTriangleFilling
import MinMax.FlatTorus.PlanarLinearStrips

/-! # Affine coordinates of an oriented planar triangle -/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- The determinant against a fixed first vector, as a continuous linear functional. -/
noncomputable def planarDetLinear (t : Plane) : Plane →L[ℝ] ℝ :=
  t 0 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) - t 1 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)

theorem planarDetLinear_apply (t x : Plane) : planarDetLinear t x = parallelogramDet t x := by
  simp [planarDetLinear, parallelogramDet, PiLp.proj_apply, smul_eq_mul]

theorem planarDetLinear_ne_zero {t : Plane} (ht : t ≠ 0) : planarDetLinear t ≠ 0 := by
  intro h
  have hTest (i : Fin 2) : parallelogramDet t (PiLp.single 2 i (1 : ℝ)) = 0 := by
    rw [← planarDetLinear_apply, h, zero_apply]
  apply ht
  ext i
  fin_cases i
  · simpa [parallelogramDet] using hTest 1
  · simpa [parallelogramDet] using hTest 0

/-- The two affine coordinates in the basis of the triangle's
successive edge vectors. -/
noncomputable def planarTriangleCoordinates (a t z x : Plane) : ℝ × ℝ :=
  (parallelogramDet (x - a) z / parallelogramDet t z,
    parallelogramDet t (x - a) / parallelogramDet t z)

theorem planarTriangleCoordinates_sweep (a t z : Plane) (h : parallelogramDet t z ≠ 0) (r u : ℝ) :
    planarTriangleCoordinates a t z (a + (r • t + u • z)) = (r, u) := by
  rw [planarTriangleCoordinates, add_sub_cancel_left]
  apply Prod.ext
  · apply (div_eq_iff h).mpr
    simp only [parallelogramDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · apply (div_eq_iff h).mpr
    simp only [parallelogramDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem planarTriangle_sweep_coordinates (a t z x : Plane) (h : parallelogramDet t z ≠ 0) :
    a + ((planarTriangleCoordinates a t z x).1 • t + (planarTriangleCoordinates a t z x).2 • z) = x := by
  let d := parallelogramDet t z
  have hd : d ≠ 0 := h
  have hCoord (i : Fin 2) : a i +
      (parallelogramDet (x - a) z / d * t i + parallelogramDet t (x - a) / d * z i) = x i := by
    fin_cases i
    · change a 0 + (parallelogramDet (x - a) z / d * t 0 +
        parallelogramDet t (x - a) / d * z 0) = x 0
      field_simp [hd]
      simp only [d, parallelogramDet, PiLp.sub_apply]
      ring
    · change a 1 + (parallelogramDet (x - a) z / d * t 1 +
        parallelogramDet t (x - a) / d * z 1) = x 1
      field_simp [hd]
      simp only [d, parallelogramDet, PiLp.sub_apply]
      ring
  ext i
  simpa only [planarTriangleCoordinates, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hCoord i

theorem mem_affineImage_iff_planarTriangleCoordinates_mem (a t z x : Plane) (h : parallelogramDet t z ≠ 0)
    (D : Set (ℝ × ℝ)) :
    x ∈ (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' D ↔ planarTriangleCoordinates a t z x ∈ D := by
  constructor
  · rintro ⟨⟨r, u⟩, hp, rfl⟩
    change planarTriangleCoordinates a t z (a + (r • t + u • z)) ∈ D
    rwa [planarTriangleCoordinates_sweep a t z h r u]
  · intro hp
    exact ⟨planarTriangleCoordinates a t z x, hp, planarTriangle_sweep_coordinates a t z x h⟩

theorem mem_image_triangleParameters_iff (a t z x : Plane) (h : parallelogramDet t z ≠ 0) :
    x ∈ (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' triangleParameters ↔
      let p := planarTriangleCoordinates a t z x
      0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by
  rw [mem_affineImage_iff_planarTriangleCoordinates_mem a t z x h]
  let p := planarTriangleCoordinates a t z x
  change (p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioc 0 p.1) ↔ 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1
  exact ⟨fun hp => ⟨hp.2.1, hp.2.2, hp.1.2⟩,
    fun hp => ⟨⟨hp.1.trans_le hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1⟩⟩⟩

/-- The signed triangle indicator is determined by the signs of three
affine inequalities. -/
theorem planarTriangleDensity_apply_of_det_ne_zero (a t z x : Plane) (h : parallelogramDet t z ≠ 0) :
    planarTriangleDensity a t z x =
      let p := planarTriangleCoordinates a t z x
      if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 then
        if 0 < parallelogramDet t z then 1 else -1
      else 0 := by
  classical
  rw [planarTriangleDensity, planarAffineImageDensity, ite_eq_right h, indicator_apply,
    mem_image_triangleParameters_iff a t z x h]
  dsimp only
  split_ifs <;> rfl

/-- The affine image of the closed reference triangle is the convex
hull of the three ordered vertices. This includes degenerate triangles. -/
theorem convexHull_triangle_eq_image (a t z : Plane) :
    convexHull ℝ ({a, a + t, a + t + z} : Set Plane) =
      (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) '' {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := by
  let D := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
  let V : Set Plane := {a, a + t, a + t + z}
  let L : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight t + (LinearMap.snd ℝ ℝ ℝ).smulRight z
  let F : (ℝ × ℝ) →ᵃ[ℝ] Plane :=
    ⟨fun p => a + L p, L, by
      intro p v
      change a + L (v + p) = L v + (a + L p)
      rw [map_add]
      abel⟩
  have hF (p : ℝ × ℝ) : F p = a + (p.1 • t + p.2 • z) := rfl
  have hD : Convex ℝ D := by
    intro p hp q hq r s hr hs hrs
    change 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 at hp
    change 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1 at hq
    change 0 ≤ r * p.2 + s * q.2 ∧ r * p.2 + s * q.2 ≤ r * p.1 + s * q.1 ∧
      r * p.1 + s * q.1 ≤ 1
    refine ⟨add_nonneg (mul_nonneg hr hp.1) (mul_nonneg hs hq.1),
      add_le_add (mul_le_mul_of_nonneg_left hp.2.1 hr) (mul_le_mul_of_nonneg_left hq.2.1 hs), ?_⟩
    calc
      _ ≤ r * 1 + s * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 hr)
        (mul_le_mul_of_nonneg_left hq.2.2 hs)
      _ = 1 := by simpa only [mul_one] using hrs
  change convexHull ℝ V = F '' D
  apply Subset.antisymm
  · apply convexHull_min _ (hD.affine_image F)
    intro x hx
    rcases show x = a ∨ x = a + t ∨ x = a + t + z by simpa only [V, mem_insert_iff, mem_singleton_iff] using hx
      with rfl | rfl | rfl
    · exact ⟨(0, 0), by simp [D], by simp [hF]⟩
    · exact ⟨(1, 0), by simp [D], by simp [hF]⟩
    · exact ⟨(1, 1), by simp [D], by simp [hF, add_assoc]⟩
  · rintro x ⟨⟨r, u⟩, hp, rfl⟩
    rw [hF]
    change 0 ≤ u ∧ u ≤ r ∧ r ≤ 1 at hp
    have ha : a ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hb : a + t ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hc : a + t + z ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    by_cases hr : r = 0
    · have hu : u = 0 := le_antisymm (hp.2.1.trans_eq hr) hp.1
      simpa only [hr, hu, zero_smul, add_zero] using ha
    · have hrPos : 0 < r := lt_of_le_of_ne (hp.1.trans hp.2.1) (Ne.symm hr)
      let v := u / r
      have hv : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp.1 hrPos.le, (div_le_one hrPos).mpr hp.2.1⟩
      have hcv := convex_convexHull ℝ V
      have hx : a + (t + v • z) ∈ convexHull ℝ V := by
        simpa only [add_assoc] using hcv.add_smul_mem hb hc hv
      have h := hcv.add_smul_mem ha hx ⟨hrPos.le, hp.2.2⟩
      have he : r * v = u := by dsimp [v]; field_simp
      simpa only [smul_add, smul_smul, he] using h

theorem mem_convexHull_triangle_iff_coordinates (a t z x : Plane) (h : parallelogramDet t z ≠ 0) :
    x ∈ convexHull ℝ ({a, a + t, a + t + z} : Set Plane) ↔
      let p := planarTriangleCoordinates a t z x
      0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by
  rw [convexHull_triangle_eq_image, mem_affineImage_iff_planarTriangleCoordinates_mem a t z x h]
  rfl

/-- The signed density of a nondegenerate planar triangle is almost
everywhere its closed convex-hull indicator, with the determinant sign. -/
theorem ae_planarTriangleDensity_eq_indicator_convexHull (a t z : Plane) (h : parallelogramDet t z ≠ 0) :
    planarTriangleDensity a t z =ᵐ[volume]
      (convexHull ℝ ({a, a + t, a + t + z} : Set Plane)).indicator
        (fun _ => if 0 < parallelogramDet t z then 1 else -1) := by
  classical
  let ξ := planarDetLinear t
  have hξ (x : Plane) : ξ x = parallelogramDet t x := planarDetLinear_apply t x
  have hn : ξ ≠ 0 := fun he => h ((hξ z).symm.trans (by rw [he]; rfl))
  have hae : ∀ᵐ x ∂(volume : Measure Plane), ξ x ≠ ξ a :=
    ae_iff.mpr (by simpa only [not_ne_iff] using volume_planar_linearLevel_eq_zero ξ hn (ξ a))
  filter_upwards [hae] with x hx
  let p := planarTriangleCoordinates a t z x
  have hp : p.2 ≠ 0 := by
    change parallelogramDet t (x - a) / parallelogramDet t z ≠ 0
    exact div_ne_zero (by rw [← hξ, map_sub]; exact sub_ne_zero.mpr hx) h
  have hOrder : 0 ≤ p.2 ↔ 0 < p.2 := ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hp), le_of_lt⟩
  rw [planarTriangleDensity_apply_of_det_ne_zero a t z x h, indicator_apply,
    mem_convexHull_triangle_iff_coordinates a t z x h]
  dsimp only
  by_cases hs : 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1
  · rw [ite_eq_left hs, ite_eq_left (show 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 from ⟨hs.1.le, hs.2⟩)]
  · rw [ite_eq_right hs, ite_eq_right (show ¬ (0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1) from
      fun ht => hs ⟨hOrder.mp ht.1, ht.2⟩)]

end MinMax.FlatTorus
