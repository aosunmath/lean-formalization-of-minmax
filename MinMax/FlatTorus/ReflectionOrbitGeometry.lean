import MinMax.FlatTorus.RotationOrbitGeometry
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Half-disk charts for reversing stabilizers

In coordinates where one reflection is complex conjugation, rotation
orbits are powered to a disk and the reflection descends to conjugation.
Folding this disk gives a chart with a mirror boundary.
-/

namespace MinMax.FlatTorus

open Function Metric Set Topology
open scoped ComplexConjugate

private noncomputable def complexUnitRotation (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (Units.mk0 a (by intro h; simp [h] at ha)).mulLeftLinearEquiv ℝ ℂ
  norm_map' z := by change ‖a * z‖ = ‖z‖; rw [norm_mul, ha, one_mul]

/-- Complex isometric coordinates can be chosen in which a reversing
linear plane isometry acts by conjugation. -/
theorem exists_complexCoordinates_reversing (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : LinearMap.det L.toLinearMap < 0) :
    ∃ c : Plane ≃ₗᵢ[ℝ] ℂ, ∀ u, c (L u) = conj (c u) := by
  let c := planeComplex
  let J := (c.trans Complex.conjLIE).trans c.symm
  have hJ (u : Plane) : c (J u) = conj (c u) := c.apply_symm_apply _
  have hJJ (u : Plane) : J (J u) = u := by
    apply c.injective
    rw [hJ, hJ, Complex.conj_conj]
  have hJdet : LinearMap.det J.toLinearMap = -1 := by
    change LinearMap.det (c.symm.toLinearMap ∘ₗ Complex.conjLIE.toLinearMap ∘ₗ c.toLinearMap) = -1
    exact (LinearMap.det_conj Complex.conjLIE.toLinearMap c.symm.toLinearEquiv).trans Complex.det_conjLIE
  let R := L * J
  have hR : 0 < LinearMap.det R.toLinearMap := by
    change 0 < LinearMap.det (L.toLinearMap * J.toLinearMap)
    rw [map_mul, hJdet]
    linarith
  let a := c (R (c.symm 1))
  have ha (u : Plane) : c (L u) = a * conj (c u) := by
    have h := complexCoordinates_apply_rotation c R hR (J u)
    change c (L (J (J u))) = a * c (J u) at h
    rwa [hJJ, hJ] at h
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by omega)
  have hkn : ‖k‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hk
    change ‖k ^ 2‖ = ‖c (R (c.symm 1))‖ at h
    rw [norm_pow, c.norm_map, R.norm_map, c.symm.norm_map, norm_one] at h
    have hn := norm_nonneg k
    nlinarith
  have hkk : conj k * k = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hkn]
    norm_num
  let e := complexUnitRotation (conj k) ((Complex.norm_conj k).trans hkn)
  refine ⟨c.trans e, fun u => ?_⟩
  change conj k * c (L u) = conj (conj k * c u)
  rw [ha, map_mul, Complex.conj_conj, ← hk, pow_two, ← mul_assoc, ← mul_assoc, hkk, one_mul]

/-- In coordinates aligned with a reflection, a finite planar point group
has the fibers of the folded power map as its orbits. -/
theorem exists_linearOrbit_iff_fold_complexPow_eq (P : Subgroup (Plane ≃ₗᵢ[ℝ] Plane))
    [Finite P] (S : P) (hS : LinearMap.det S.val.toLinearMap < 0) :
    ∃ c : Plane ≃ₗᵢ[ℝ] ℂ, ∀ u v : Plane,
      (∃ g : P, g.val v = u) ↔
        complexFold (c u ^ Nat.card (rotationSubgroup P)) =
          complexFold (c v ^ Nat.card (rotationSubgroup P)) := by
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing S.val hS
  let K := rotationSubgroup P
  have hk (L : K) : 0 < LinearMap.det L.val.toLinearMap := (mem_rotationSubgroup_iff.mp L.property).2
  have hKP : K ≤ P := fun _ he => (mem_rotationSubgroup_iff.mp he).1
  let _ : Finite K := Finite.of_injective (Subgroup.inclusion hKP) (Subgroup.inclusion_injective hKP)
  have hcoset := pointGroup_eq_rotations_union_reflection_coset P S hS
  have hpow (u v : Plane) : (∃ L : K, L.val v = u) ↔ c u ^ Nat.card K = c v ^ Nat.card K :=
    linearRotationOrbit_iff_complexPow_eq K.subtype Subtype.val_injective hk c u v
  refine ⟨c, fun u v => ?_⟩
  change (∃ g : P, g.val v = u) ↔ complexFold (c u ^ Nat.card K) = complexFold (c v ^ Nat.card K)
  rw [complexFold_eq_iff]
  have hs (u : Plane) : c (S.val u) ^ Nat.card K = conj (c u ^ Nat.card K) := by rw [hc, map_pow]
  have hSS (u : Plane) : S.val (S.val u) = u := by
    apply c.injective
    rw [hc, hc, Complex.conj_conj]
  constructor
  · rintro ⟨g, hg⟩
    have hmem : g.val ∈ (P : Set (Plane ≃ₗᵢ[ℝ] Plane)) := g.property
    rw [hcoset] at hmem
    rcases hmem with h | ⟨L, hL, hEq⟩
    · exact Or.inl ((hpow u v).mp ⟨⟨g.val, h⟩, hg⟩)
    · have he : S.val (L v) = u := by rw [← hg, ← hEq]; rfl
      exact Or.inr ((congrArg (fun z => c z ^ Nat.card K) he.symm).trans
        ((hs (L v)).trans (congrArg conj ((hpow (L v) v).mp ⟨⟨L, hL⟩, rfl⟩))))
  · rintro (h | h)
    · obtain ⟨L, hL⟩ := (hpow u v).mpr h
      exact ⟨Subgroup.inclusion hKP L, hL⟩
    · have he : c (S.val u) ^ Nat.card K = c v ^ Nat.card K := by rw [hs, h, Complex.conj_conj]
      obtain ⟨L, hL⟩ := (hpow (S.val u) v).mpr he
      refine ⟨S * Subgroup.inclusion hKP L, ?_⟩
      change S.val (L.val v) = u
      rw [hL, hSS]

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The subgroup of linear parts of affine elements fixing `x`. -/
noncomputable def linearPointStabilizer (x : Torus basis) : Subgroup (Plane ≃ₗᵢ[ℝ] Plane) := by
  let _ := A.torusMulAction
  exact (A.linear.comp (MulAction.stabilizer G x).subtype).range

/-- A torus quotient orbit with a reversing stabilizer has an open
half-disk neighborhood. Its boundary diameter is included in the chart. -/
theorem exists_local_reflection_halfDisk_homeomorph [Finite G] (x : Torus basis)
    (S : G) (hfix : letI := A.torusMulAction; S • x = x)
    (hS : LinearMap.det (A.linear S).toLinearMap < 0) :
    letI := A.torusMulAction
    ∃ r : ℝ, 0 < r ∧ IsOpen (orbitQuotientProjection G (Torus basis) '' ball x r) ∧
      Nonempty (complexHalfDisk (r ^ Nat.card (rotationSubgroup (A.linearPointStabilizer x))) ≃ₜ
        (orbitQuotientProjection G (Torus basis) '' ball x r)) := by
  let _ := A.torusMulAction
  let _ := A.stabilizerLinearAction x
  obtain ⟨r, hr, ho, ⟨q⟩⟩ := A.exists_local_stabilizer_quotient_homeomorph x
  let H := MulAction.stabilizer G x
  let U := A.planeStabilizerBall x r
  let P := A.linearPointStabilizer x
  let p : H →* P := (A.linear.comp H.subtype).rangeRestrict
  have hp : Surjective p := (A.linear.comp H.subtype).rangeRestrict_surjective
  let _ : Finite P := Finite.of_surjective p hp
  let K := rotationSubgroup P
  have hKP : K ≤ P := fun _ he => (mem_rotationSubgroup_iff.mp he).1
  let _ : Finite K := Finite.of_injective (Subgroup.inclusion hKP) (Subgroup.inclusion_injective hKP)
  let m := Nat.card K
  let _ : NeZero m := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨c, hc⟩ := exists_linearOrbit_iff_fold_complexPow_eq P (p ⟨S, hfix⟩) hS
  let e : U ≃ₜ ball (0 : ℂ) r := c.toHomeomorph.subtype (fun u => by
    change u ∈ ball (0 : Plane) r ↔ c u ∈ ball (0 : ℂ) r
    simp only [mem_ball, dist_zero_right, c.norm_map])
  have he : IsQuotientMap (complexDiskFold (r ^ m) ∘ complexDiskPower m hr.le ∘ e) :=
    (isQuotientMap_complexDiskFold _).comp ((isQuotientMap_complexDiskPower m hr.le).comp e.isQuotientMap)
  have hrel (u v : U) : MulAction.orbitRel H U u v ↔
      (complexDiskFold (r ^ m) ∘ complexDiskPower m hr.le ∘ e) u =
        (complexDiskFold (r ^ m) ∘ complexDiskPower m hr.le ∘ e) v := by
    rw [Subtype.ext_iff]
    change MulAction.orbitRel H U u v ↔ complexFold (c u.val ^ m) = complexFold (c v.val ^ m)
    rw [← hc u.val v.val, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨p g, congrArg Subtype.val hg⟩
    · rintro ⟨g, hg⟩
      obtain ⟨h, rfl⟩ := hp g
      exact ⟨h, Subtype.ext hg⟩
  exact ⟨r, hr, ho, ⟨(homeomorphOfQuotientMapFibers _ he hrel).symm.trans q⟩⟩

end AffineTorusAction

end MinMax.FlatTorus
