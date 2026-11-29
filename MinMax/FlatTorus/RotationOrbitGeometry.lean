import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.VolumeSpectrum.ComplexDiskQuotient

/-!
# Disk charts for planar rotation stabilizers

An effective finite stabilizer consisting of rotations acts, in complex
coordinates, by all roots of unity of its order. The complex power map
therefore gives a disk chart for the underlying topological quotient.
-/

namespace MinMax.FlatTorus

open Function Metric Module Set Topology

/-- Complex coordinates for the standard Euclidean plane. -/
noncomputable def planeComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- In any complex isometric coordinates, a positive-determinant plane
isometry is complex multiplication by its value at the first unit vector. -/
theorem complexCoordinates_apply_rotation (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (hL : 0 < LinearMap.det L.toLinearMap) (u : Plane) :
    c (L u) = c (L (c.symm 1)) * c u := by
  let _ : Fact (finrank ℝ Plane = 2) := ⟨by simp [Plane, finrank_euclideanSpace]⟩
  let e := Orientation.map (Fin 2) c.toLinearEquiv
  let o := e.symm Complex.orientation
  have ho : Orientation.map (Fin 2) c.toLinearEquiv o = Complex.orientation :=
    e.apply_symm_apply _
  obtain ⟨θ, rfl⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hL
  rw [o.rotation_map_complex θ c ho u, o.rotation_map_complex θ c ho (c.symm 1),
    c.apply_symm_apply, mul_one]

/-- Any faithful finite planar rotation group of order `m` acts in complex
coordinates by the `m`th roots of unity. Its orbits are the fibers of the power map. -/
theorem linearRotationOrbit_iff_complexPow_eq {H : Type*} [Group H] [Finite H]
    (L : H →* (Plane ≃ₗᵢ[ℝ] Plane)) (hinj : Injective L)
    (hpos : ∀ g, 0 < LinearMap.det (L g).toLinearMap)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (u v : Plane) :
    (∃ g : H, L g v = u) ↔ c u ^ Nat.card H = c v ^ Nat.card H := by
  let m := Nat.card H
  change (∃ g : H, L g v = u) ↔ c u ^ m = c v ^ m
  let _ : NeZero m := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let coeff (g : H) := c (L g (c.symm 1))
  have hc (g : H) (z : Plane) : c (L g z) = coeff g * c z :=
    complexCoordinates_apply_rotation c _ (hpos g) z
  have hne (g : H) : coeff g ≠ 0 := by
    intro he
    have he' := ((L g).injective.comp c.symm.injective)
    have hzero : c (L g (c.symm 0)) = 0 := by simp
    exact one_ne_zero (he' (c.injective (he.trans hzero.symm)))
  let ρ : H →* ℂˣ :=
    { toFun := fun g => Units.mk0 (coeff g) (hne g)
      map_one' := by
        apply Units.ext
        change c (L 1 (c.symm 1)) = (1 : ℂ)
        rw [map_one]
        exact c.apply_symm_apply _
      map_mul' := fun g h => by
        apply Units.ext
        change c (L (g * h) (c.symm 1)) = coeff g * coeff h
        rw [map_mul]
        exact hc g (L h (c.symm 1)) }
  let ψ (g : H) : rootsOfUnity m ℂ := ⟨ρ g, (mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow, show g ^ m = 1 from pow_card_eq_one', map_one])⟩
  have hψinj : Injective ψ := by
    intro g h he
    have hcoeff : coeff g = coeff h := congrArg (fun a : rootsOfUnity m ℂ => (a.val : ℂ)) he
    apply hinj
    apply LinearIsometryEquiv.ext
    intro z
    apply c.injective
    rw [hc, hc, hcoeff]
  have hψsurj : Surjective ψ :=
    (hψinj.bijective_of_nat_card_le (Complex.card_rootsOfUnity m).le).2
  rw [complexPow_eq_iff_exists_root]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨ψ g, (hc g v).symm.trans (congrArg c hg)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := hψsurj a
    exact ⟨g, c.injective ((hc g v).trans ha)⟩

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- In complex coordinates a stabilizer of order `m` acting faithfully by
rotations has the fibers of `z ↦ z ^ m` as its orbits. -/
theorem stabilizer_orbit_iff_complexPow_eq [Finite G] (x : Torus basis)
    (hinj : Injective A.linear)
    (hpos : letI := A.torusMulAction
      ∀ g : MulAction.stabilizer G x, 0 < LinearMap.det (A.linear g.val).toLinearMap) (u v : Plane) :
    letI := A.torusMulAction
    letI := A.stabilizerLinearAction x
    let H := MulAction.stabilizer G x
    MulAction.orbitRel H Plane u v ↔ planeComplex u ^ Nat.card H = planeComplex v ^ Nat.card H := by
  let _ := A.torusMulAction
  let _ := A.stabilizerLinearAction x
  let H := MulAction.stabilizer G x
  change MulAction.orbitRel H Plane u v ↔ planeComplex u ^ Nat.card H = planeComplex v ^ Nat.card H
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact linearRotationOrbit_iff_complexPow_eq (A.linear.comp H.subtype)
    (hinj.comp Subtype.val_injective) hpos planeComplex u v

/-- The Euclidean-ball quotient of a faithful rotation stabilizer of order
`m` is homeomorphic to the complex disk of radius `r ^ m`. -/
noncomputable def rotationStabilizerBallHomeomorph [Finite G] (x : Torus basis)
    (hinj : Injective A.linear)
    (hpos : letI := A.torusMulAction
      ∀ g : MulAction.stabilizer G x, 0 < LinearMap.det (A.linear g.val).toLinearMap)
    {r : ℝ} (hr : 0 ≤ r) :
    letI := A.torusMulAction
    letI := A.stabilizerLinearAction x
    let H := MulAction.stabilizer G x
    MulAction.orbitRel.Quotient H (A.planeStabilizerBall x r) ≃ₜ ball (0 : ℂ) (r ^ Nat.card H) := by
  let _ := A.torusMulAction
  let _ := A.stabilizerLinearAction x
  let H := MulAction.stabilizer G x
  let m := Nat.card H
  letI : NeZero m := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let U := A.planeStabilizerBall x r
  let e : U ≃ₜ ball (0 : ℂ) r := planeComplex.toHomeomorph.subtype (fun u => by
    change u ∈ ball (0 : Plane) r ↔ planeComplex u ∈ ball (0 : ℂ) r
    simp only [mem_ball, dist_zero_right, planeComplex.norm_map])
  change MulAction.orbitRel.Quotient H U ≃ₜ ball (0 : ℂ) (r ^ m)
  apply homeomorphOfQuotientMapFibers (MulAction.orbitRel H U)
    ((isQuotientMap_complexDiskPower m hr).comp e.isQuotientMap)
  intro u v
  simp only [comp_apply, Subtype.ext_iff, complexDiskPower_apply]
  change MulAction.orbitRel H U u v ↔ planeComplex u.val ^ m = planeComplex v.val ^ m
  have hpow : MulAction.orbitRel H Plane u.val v.val ↔
      planeComplex u.val ^ m = planeComplex v.val ^ m :=
    A.stabilizer_orbit_iff_complexPow_eq x hinj hpos u.val v.val
  rw [← hpow]
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩,
    fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

/-- Every orbit with a rotation-only stabilizer has an open disk neighborhood
in an effective finite affine torus quotient. -/
theorem exists_local_rotation_disk_homeomorph [Finite G] (x : Torus basis) (hinj : Injective A.linear)
    (hpos : letI := A.torusMulAction
      ∀ g : MulAction.stabilizer G x, 0 < LinearMap.det (A.linear g.val).toLinearMap) :
    letI := A.torusMulAction
    ∃ r : ℝ, 0 < r ∧ IsOpen (orbitQuotientProjection G (Torus basis) '' ball x r) ∧
      Nonempty (ball (0 : ℂ) (r ^ Nat.card (MulAction.stabilizer G x)) ≃ₜ
        (orbitQuotientProjection G (Torus basis) '' ball x r)) := by
  let _ := A.torusMulAction
  obtain ⟨r, hr, ho, ⟨e⟩⟩ := A.exists_local_stabilizer_quotient_homeomorph x
  exact ⟨r, hr, ho, ⟨(A.rotationStabilizerBallHomeomorph x hinj hpos hr.le).symm.trans e⟩⟩

end AffineTorusAction

end MinMax.FlatTorus
