import MinMax.FlatTorus.QuotientRelativeMirrorArc
import MinMax.FlatTorus.ReflectionFixedLoci

/-! # Carrier classes on the fixed locus of a reflection -/

namespace MinMax.FlatTorus

open MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem exists_projected_line_embeddedArc_cover (x : Plane)
    (L : ℝ →ₗ[ℝ] Plane) (hL : Isometry L) :
    ∃ γ : ℤ → EmbeddedTorusArc basis,
      (⋃ n, range (γ n).path) = range (fun s : ℝ => ((x + L s : Plane) : Torus basis)) := by
  obtain ⟨z, hz, hSys⟩ := exists_latticeSystole_eq basis
  let δ := ‖(z : Plane)‖ / 2
  have hz' : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  have hδ : 0 < δ := half_pos hz'
  let a (n : ℤ) := x + L ((n : ℝ) * δ)
  let b (n : ℤ) := x + L (((n : ℝ) + 1) * δ)
  have hDiff (n : ℤ) : b n - a n = L δ := by
    change x + L (((n : ℝ) + 1) * δ) - (x + L ((n : ℝ) * δ)) = _
    rw [add_sub_add_left_eq_sub, ← map_sub]
    congr 1
    ring
  have hNorm (n : ℤ) : ‖b n - a n‖ = δ := by
    rw [hDiff]
    simpa only [map_zero, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ] using hL.dist_eq δ 0
  have hShort (n : ℤ) : ENNReal.ofReal ‖b n - a n‖ < latticeSystole basis := by
    rw [hNorm, hSys]
    exact (ENNReal.ofReal_lt_ofReal_iff hz').mpr (half_lt_self hz')
  have hNe (n : ℤ) : a n ≠ b n := by
    intro h
    have he := hNorm n
    rw [h, sub_self, norm_zero] at he
    exact hδ.ne' he.symm
  let γ (n : ℤ) : EmbeddedTorusArc basis := ⟨_, _, torusSegmentPath basis (a n) (b n), a n, rfl,
    _, lipschitzWith_torusSegmentPath (a n) (b n),
    injective_torusSegmentPath_of_length_lt_systole (a n) (b n) (hNe n) (hShort n)⟩
  have hPath (n : ℤ) (t : I) : (γ n).path t = ((x + L ((n : ℝ) * δ + (t : ℝ) * δ) : Plane) : Torus basis) := by
    change (((Path.segment (a n) (b n)) t : Plane) : Torus basis) = _
    apply congrArg (fun p : Plane => (p : Torus basis))
    rw [Path.segment_apply, AffineMap.lineMap_apply_module', hDiff, map_add]
    have hs : L ((t : ℝ) * δ) = (t : ℝ) • L δ := L.map_smul (t : ℝ) δ
    rw [hs]
    dsimp only [a]
    abel
  refine ⟨γ, ?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨n, t, rfl⟩ := mem_iUnion.mp hq
    exact ⟨_, (hPath n t).symm⟩
  · rintro ⟨s, rfl⟩
    let n := ⌊s / δ⌋
    have h₀ : 0 ≤ s / δ - (n : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h₁ : s / δ - (n : ℝ) ≤ 1 := sub_le_iff_le_add.mpr (by
      simpa only [add_comm] using (Int.lt_floor_add_one (s / δ)).le)
    let t : I := ⟨s / δ - n, h₀, h₁⟩
    refine mem_iUnion.mpr ⟨n, t, ?_⟩
    rw [hPath]
    have hs : (n : ℝ) * δ + (t : ℝ) * δ = s := by
      change (n : ℝ) * δ + (s / δ - n) * δ = s
      rw [sub_mul, div_mul_cancel₀ _ hδ.ne']
      ring
    rw [hs]

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- A nonempty reversing fixed locus is covered by countably many embedded
arcs that are pointwise fixed by the reversing element. -/
theorem exists_embeddedArc_cover_of_reversing_fixed (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) (x : Torus basis)
    (hx : A.smulHomeomorph g x = x) :
    ∃ γ : ℕ → EmbeddedTorusArc basis,
      (⋃ n, range (γ n).path) = {q | A.smulHomeomorph g q = q} := by
  let _ := A.torusMulAction
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨c, a, _, hFix⟩ := A.exists_reversing_fixedSet_eq_parallelLineImages g hg p hx
  let L := complexAxis c 1
  have hL : Isometry L := by
    apply AddMonoidHomClass.isometry_of_norm
    intro r
    change ‖complexAxis c 1 r‖ = ‖r‖
    rw [← c.norm_map, complexAxis_coordinates, norm_smul, norm_one, mul_one]
  obtain ⟨γ, hγ⟩ := exists_projected_line_embeddedArc_cover p L hL (basis := basis)
  obtain ⟨η, hη⟩ := exists_projected_line_embeddedArc_cover (p + complexAxis c Complex.I (a / 2)) L hL (basis := basis)
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × ℤ)
  let F (i : Bool × ℤ) := (if i.1 then η else γ) i.2
  refine ⟨F ∘ e, ?_⟩
  change (⋃ n, range (F (e n)).path) = {q | g • q = q}
  rw [he.iUnion_comp (fun i => range (F i).path), hFix, ← hγ]
  have hTranslate : (fun r : ℝ => ((p + L r + complexAxis c Complex.I (a / 2) : Plane) : Torus basis)) =
      fun r : ℝ => ((p + complexAxis c Complex.I (a / 2) + L r : Plane) : Torus basis) := by
    funext r
    exact congrArg (fun a : Plane => (a : Torus basis)) (by abel)
  rw [hTranslate, ← hη]
  ext q
  constructor
  · intro hq
    obtain ⟨⟨i, n⟩, hn⟩ := mem_iUnion.mp hq
    cases i
    · exact Or.inl (mem_iUnion.mpr ⟨n, hn⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  · rintro (hq | hq)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨(false, n), hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨(true, n), hn⟩

/-- A finite-length carrier contained in a reversing fixed set vanishes in
the relative flat completion. -/
theorem projectRelativeCarrier_eq_zero_of_subset_reversing_fixed
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hLength : (μH[1] : Measure (Torus basis)) S < ∞) (hFixed : S ⊆ {q | A.smulHomeomorph g q = q})
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    A.projectRelativePolyhedralOneCompletion z = 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
    have he : z = 0 := hz.unique hLength (h.symm ▸ γ.emptyCarrierClass)
    rw [he, map_zero]
  · obtain ⟨γ, hCover⟩ := A.exists_embeddedArc_cover_of_reversing_fixed g hg x (hFixed hx)
    exact A.projectRelativeCarrier_eq_zero_of_mirrorCover hEff γ (fun _ => g) (fun _ => hg) (fun n t => by
      have h : (γ n).path t ∈ ⋃ j, range (γ j).path := mem_iUnion.mpr ⟨n, mem_range_self t⟩
      rwa [hCover] at h) hS hLength (by rw [hCover, sdiff_eq_empty.mpr hFixed, measure_empty]) hz

end AffineTorusAction

end MinMax.FlatTorus
