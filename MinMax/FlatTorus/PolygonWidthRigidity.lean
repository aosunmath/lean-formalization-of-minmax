import MinMax.FlatTorus.LatticeReduction
import MinMax.FlatTorus.PolygonWidthLeadingArea

/-!
# Rigidity of the polygon spectrum

The first width recovers the systole, the leading term recovers the
normalized area, and the reduced-coordinate spectrum recovers the shear.
Equality of polygon spectra therefore gives an isometry of the quotient tori.
-/

namespace MinMax.FlatTorus

open Filter Set
open scoped ENNReal

/-- Equal polygon spectra give a linear isometry identifying the lattices. -/
theorem exists_latticeIsometry_of_polygonWidth_eq {basis₁ basis₂ : LatticeBasis}
    (he : ∀ p : ℕ, polygonWidth basis₁ p = polygonWidth basis₂ p) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, ∀ v : Plane, v ∈ lattice basis₁ ↔ L v ∈ lattice basis₂ := by
  obtain ⟨s₁, x₁, A₁, L₁, B₁, hs₁, hSys₁, hx₁, hA₁, hShort₁, hu₁, hv₁, hLat₁, hNorm₁, hW₁⟩ :=
    exists_reduced_lattice_basis basis₁
  obtain ⟨s₂, x₂, A₂, L₂, B₂, hs₂, hSys₂, hx₂, hA₂, hShort₂, hu₂, hv₂, hLat₂, hNorm₂, hW₂⟩ :=
    exists_reduced_lattice_basis basis₂
  have hFirst := he 1
  rw [polygonWidth_one_eq_two_mul_latticeSystole, polygonWidth_one_eq_two_mul_latticeSystole, hSys₁, hSys₂] at hFirst
  have hScale : s₁ = s₂ := by
    have h := congrArg ENNReal.toReal hFirst
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hs₁.le,
      ENNReal.toReal_ofReal hs₂.le] at h
    linarith
  subst s₂
  have hW (p : ℕ) : polygonWidth B₁ p = polygonWidth B₂ p := by
    rw [hW₁ p, hW₂ p, he p]
  have hArea : A₁ = A₂ := by
    apply tendsto_nhds_unique (tendsto_polygonWidth_sq_div_pi_index hA₁ hx₁ hShort₁ hu₁ hv₁)
    apply (tendsto_polygonWidth_sq_div_pi_index hA₂ hx₂ hShort₂ hu₂ hv₂).congr
    intro p
    rw [hW p]
  subst A₂
  have hShear := DirectionFamily.eq_shear_of_polygonWidth_eq hA₁ hx₁ hx₂ hShort₁ hShort₂ hu₁ hv₁ hu₂ hv₂ hW
  subst x₂
  have hLat : lattice B₁ = lattice B₂ := by
    have hBasis : (Set.range B₁ : Set Plane) = Set.range B₂ := by
      have hEval (i : Fin 2) : B₁ i = B₂ i := by
        fin_cases i
        · exact hu₁.trans hu₂.symm
        · exact hv₁.trans hv₂.symm
      rw [funext hEval]
    unfold lattice
    rw [hBasis]
  let E := L₁.trans L₂.symm
  have hNorm (p : Plane) : ‖E p‖ = ‖p‖ := by
    have h := hNorm₂ (L₂.symm (L₁ p))
    rw [L₂.apply_symm_apply, hNorm₁] at h
    exact (mul_left_cancel₀ (inv_ne_zero hs₁.ne') h).symm
  let L : Plane ≃ₗᵢ[ℝ] Plane := ⟨E, hNorm⟩
  refine ⟨L, fun p => ?_⟩
  change p ∈ lattice basis₁ ↔ L₂.symm (L₁ p) ∈ lattice basis₂
  rw [hLat₁ p, hLat, hLat₂, L₂.apply_symm_apply]

/-- A linear isometry identifying the lattices induces an isometry of the
two flat quotient tori. -/
noncomputable def torusIsometryOfLatticeIsometry {basis₁ basis₂ : LatticeBasis}
    (L : Plane ≃ₗᵢ[ℝ] Plane) (hL : ∀ v : Plane, v ∈ lattice basis₁ ↔ L v ∈ lattice basis₂) :
    Torus basis₁ ≃ᵢ Torus basis₂ := by
  have hImage : L '' (lattice basis₁ : Set Plane) = (lattice basis₂ : Set Plane) := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hL v).mp hv
    · intro hp
      refine ⟨L.symm p, (hL (L.symm p)).mpr ?_, L.apply_symm_apply p⟩
      rw [L.apply_symm_apply]
      exact hp
  let E : Torus basis₁ ≃+ Torus basis₂ := QuotientAddGroup.congr _ _ L.toLinearEquiv.toAddEquiv
    (SetLike.coe_injective hImage)
  have hNorm (p : Torus basis₁) : ‖E p‖ = ‖p‖ := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective p
    change ‖(L v : Torus basis₂)‖ = ‖(v : Torus basis₁)‖
    rw [QuotientAddGroup.norm_mk, QuotientAddGroup.norm_mk]
    change Metric.infDist (L v) (lattice basis₂ : Set Plane) = Metric.infDist v (lattice basis₁ : Set Plane)
    rw [← hImage, Metric.infDist_image L.isometry]
  refine ⟨E.toEquiv, Isometry.of_dist_eq fun p q => ?_⟩
  change dist (E p) (E q) = dist p q
  rw [dist_eq_norm, dist_eq_norm, ← E.map_sub, hNorm]

/-- The full polygon spectrum determines a flat torus up to isometry. -/
theorem nonempty_torusIsometry_of_polygonWidth_eq {basis₁ basis₂ : LatticeBasis}
    (he : ∀ p : ℕ, polygonWidth basis₁ p = polygonWidth basis₂ p) : Nonempty (Torus basis₁ ≃ᵢ Torus basis₂) := by
  obtain ⟨L, hL⟩ := exists_latticeIsometry_of_polygonWidth_eq he
  exact ⟨torusIsometryOfLatticeIsometry L hL⟩

end MinMax.FlatTorus
