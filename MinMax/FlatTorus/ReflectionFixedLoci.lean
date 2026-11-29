import MinMax.FlatTorus.ReflectionOrbitGeometry
import MinMax.FlatTorus.TorusFixedPoints
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Fixed loci of affine reflections on a flat torus

The lattice on the transverse axis is cyclic. Each fixed lift differs
from a horizontal line by an integer or half-integer transverse period.
-/

namespace MinMax.FlatTorus

open Function Metric Set Topology
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The real line through a vector in complex plane coordinates. -/
noncomputable def complexAxis (c : Plane ≃ₗᵢ[ℝ] ℂ) (u : ℂ) : ℝ →ₗ[ℝ] Plane where
  toFun t := c.symm (t • u)
  map_add' s t := by rw [add_smul, map_add]
  map_smul' s t := by simp only [RingHom.id_apply, ← map_smul, smul_assoc]

theorem complexAxis_coordinates (c : Plane ≃ₗᵢ[ℝ] ℂ) (u : ℂ) (t : ℝ) :
    c (complexAxis c u t) = t • u := c.apply_symm_apply _

theorem complexAxis_add_coordinates (c : Plane ≃ₗᵢ[ℝ] ℂ) (p : Plane) :
    complexAxis c 1 (c p).re + complexAxis c Complex.I (c p).im = p := by
  apply c.injective
  rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
  simpa only [Complex.real_smul, mul_one] using Complex.re_add_im (c p)

private theorem isometry_complexAxis (c : Plane ≃ₗᵢ[ℝ] ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    Isometry (complexAxis c u) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖c.symm ((s - t) • u)‖ = ‖s - t‖
  rw [c.symm.norm_map, norm_smul, hu, mul_one]

private theorem exists_axis_lattice_period (basis : LatticeBasis) (e : ℝ →ₗ[ℝ] Plane) (he : Isometry e) :
    ∃ a : ℝ, ∀ t : ℝ, e t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a := by
  let W := (lattice basis).toAddSubgroup.comap e.toAddMonoidHom
  let f : W → (lattice basis).toAddSubgroup := fun t => ⟨e t.val, t.property⟩
  have hf : Isometry f := Isometry.of_dist_eq (fun s t => he.dist_eq s.val t.val)
  let : DiscreteTopology W := hf.isEmbedding.discreteTopology
  obtain ⟨a, ha⟩ := (W.isAddCyclic_iff_exists_zmultiples_eq_top).mp
    (AddSubgroup.discrete_iff_addCyclic.mpr (inferInstance : DiscreteTopology W))
  refine ⟨a, fun t => ?_⟩
  change t ∈ W ↔ _
  rw [← ha, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, eq_comm]

private theorem exists_circleParameter_of_axis_period (basis : LatticeBasis) (e : ℝ →ₗ[ℝ] Plane)
    {a : ℝ} (ha : a ≠ 0) (hPeriod : ∀ t : ℝ, e t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a) :
    ∃ φ : UnitAddCircle →+ Torus basis, Continuous φ ∧ Injective φ ∧ ∀ x : Plane,
      range (fun t => (x : Torus basis) + φ t) = range (fun t : ℝ => ((x + e t : Plane) : Torus basis)) := by
  let w : lattice basis := ⟨e a, (hPeriod a).mpr ⟨1, by simp⟩⟩
  let φ := latticeLine basis w
  have hMul (t : ℝ) : t • (w : Plane) = e (t * a) := by
    change t • e a = e (t * a)
    rw [← map_smul, smul_eq_mul]
  have hEval (t : ℝ) : φ (t : UnitAddCircle) = (e (t * a) : Torus basis) := by
    rw [show φ (t : UnitAddCircle) = latticeLine basis w (t : UnitAddCircle) from rfl, latticeLine_coe, hMul]
  refine ⟨φ, continuous_latticeLine basis w, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero φ).mpr
    intro t ht
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [hEval] at ht
    obtain ⟨n, hn⟩ := (hPeriod (s * a)).mp ((QuotientAddGroup.eq_zero_iff _).mp ht)
    have hN : s = (n : ℝ) := mul_right_cancel₀ ha hn
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hN.symm⟩
  · intro x
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      refine ⟨s * a, ?_⟩
      change ((x + e (s * a) : Plane) : Torus basis) = (x : Torus basis) + φ (s : UnitAddCircle)
      rw [hEval, QuotientAddGroup.mk_add]
    · rintro ⟨t, rfl⟩
      refine ⟨(t / a : ℝ), ?_⟩
      change (x : Torus basis) + φ ((t / a : ℝ) : UnitAddCircle) = ((x + e t : Plane) : Torus basis)
      rw [hEval, div_mul_cancel₀ _ ha, QuotientAddGroup.mk_add]

private theorem translated_circle_ranges_eq_or_disjoint {T : Type*} [AddCommGroup T]
    (φ : UnitAddCircle →+ T) (a b : T) :
    range (fun t => a + φ t) = range (fun t => b + φ t) ∨
      Disjoint (range (fun t => a + φ t)) (range (fun t => b + φ t)) := by
  by_cases h : Disjoint (range (fun t => a + φ t)) (range (fun t => b + φ t))
  · exact Or.inr h
  · obtain ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ := not_disjoint_iff.mp h
    have he : a + φ s = b + φ t := hs.trans ht.symm
    apply Or.inl
    ext p
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨t + (r - s), ?_⟩
      change b + φ (t + (r - s)) = a + φ r
      rw [map_add, map_sub, ← add_assoc, ← he]
      abel
    · rintro ⟨r, rfl⟩
      refine ⟨s + (r - t), ?_⟩
      change a + φ (s + (r - t)) = b + φ r
      rw [map_add, map_sub, ← add_assoc, he]
      abel

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem sub_reversing_eq_complexAxis (g : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear g p) = conj (c p)) (p : Plane) :
    p - A.linear g p = complexAxis c Complex.I (2 * (c p).im) := by
  apply c.injective
  rw [map_sub, hc, complexAxis_coordinates]
  apply Complex.ext
  · simp [Complex.sub_re]
  · simp [Complex.sub_im]
    ring

/-- In reflection coordinates, the fixed set is nonempty exactly when
the translation lies in the projection of the transverse axis. -/
theorem reversing_fixedSet_nonempty_iff_translation (g : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear g p) = conj (c p)) :
    letI := A.torusMulAction
    ({p : Torus basis | g • p = p} : Set (Torus basis)).Nonempty ↔
      A.translation g ∈ range (fun r : ℝ => (complexAxis c Complex.I r : Torus basis)) := by
  let _ := A.torusMulAction
  have hFix (p : Plane) : g • (p : Torus basis) = (p : Torus basis) ↔
      ((p - A.linear g p : Plane) : Torus basis) = A.translation g := by
    change A.linearTorus g (p : Torus basis) + A.translation g = (p : Torus basis) ↔ _
    rw [linearTorus, mapTorus_coe, QuotientAddGroup.mk_sub, sub_eq_iff_eq_add]
    change (A.linear g p : Torus basis) + A.translation g = (p : Torus basis) ↔
      (p : Torus basis) = A.translation g + (A.linear g p : Torus basis)
    rw [add_comm (A.translation g)]
    exact eq_comm
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨2 * (c p).im, ?_⟩
    have h := (hFix p).mp hq
    rwa [A.sub_reversing_eq_complexAxis g c hc p] at h
  · rintro ⟨r, hr⟩
    let p := complexAxis c Complex.I (r / 2)
    refine ⟨(p : Torus basis), (hFix p).mpr ?_⟩
    have hp : (c p).im = r / 2 := by
      change (c (complexAxis c Complex.I (r / 2))).im = r / 2
      rw [complexAxis_coordinates]
      simp
    rw [A.sub_reversing_eq_complexAxis g c hc p, hp, show 2 * (r / 2) = r by ring]
    exact hr

private theorem fixed_add_iff_sub_linear_mem_lattice (g : G) (x y : Plane)
    (h : letI := A.torusMulAction; g • (x : Torus basis) = (x : Torus basis)) :
    letI := A.torusMulAction
    g • ((x + y : Plane) : Torus basis) = ((x + y : Plane) : Torus basis) ↔ y - A.linear g y ∈ lattice basis := by
  let _ := A.torusMulAction
  change A.linearTorus g (↑(x + y) : Torus basis) + A.translation g = (↑(x + y) : Torus basis) ↔ _
  change A.linearTorus g (x : Torus basis) + A.translation g = (x : Torus basis) at h
  rw [QuotientAddGroup.mk_add, map_add, show A.linearTorus g (x : Torus basis) + A.linearTorus g (y : Torus basis) +
    A.translation g = (A.linearTorus g (x : Torus basis) + A.translation g) + A.linearTorus g (y : Torus basis) by abel,
    h, add_left_cancel_iff, linearTorus, mapTorus_coe]
  exact eq_comm.trans QuotientAddGroup.eq_iff_sub_mem

set_option maxHeartbeats 750000 in
/-- The nonempty fixed set of a reversing affine torus isometry is the
union of the projections of two parallel lines a half-period apart. -/
theorem exists_reversing_fixedSet_eq_parallelLineImages (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) (x : Plane)
    (hx : letI := A.torusMulAction; g • (x : Torus basis) = (x : Torus basis)) :
    letI := A.torusMulAction
    ∃ (c : Plane ≃ₗᵢ[ℝ] ℂ) (a : ℝ), (∀ p, c (A.linear g p) = conj (c p)) ∧
      {p : Torus basis | g • p = p} =
        range (fun r : ℝ => ((x + complexAxis c 1 r : Plane) : Torus basis)) ∪
          range (fun r : ℝ => ((x + complexAxis c 1 r + complexAxis c Complex.I (a / 2) : Plane) : Torus basis)) := by
  let _ := A.torusMulAction
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing (A.linear g) hg
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  obtain ⟨a, ha⟩ := exists_axis_lattice_period basis v (isometry_complexAxis c Complex.norm_I)
  have hu (r : ℝ) : c (u r) = r • (1 : ℂ) := complexAxis_coordinates c 1 r
  have hv (s : ℝ) : c (v s) = s • Complex.I := complexAxis_coordinates c Complex.I s
  have hD (y : Plane) : y - A.linear g y = v (2 * (c y).im) := A.sub_reversing_eq_complexAxis g c hc y
  have hIm (r s : ℝ) : (c (u r + v s)).im = s := by
    rw [map_add, hu, hv]
    simp [Complex.add_im]
  have hSum (y : Plane) : u (c y).re + v (c y).im = y := complexAxis_add_coordinates c y
  refine ⟨c, a, hc, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective p
    let z := y - x
    have hy : x + z = y := by dsimp [z]; abel
    have hfix : g • ((x + z : Plane) : Torus basis) = ((x + z : Plane) : Torus basis) := by
      rwa [hy]
    have hz := (A.fixed_add_iff_sub_linear_mem_lattice g x z hx).mp hfix
    rw [hD] at hz
    let r := (c z).re
    let s := (c z).im
    obtain ⟨n, hn⟩ := (ha (2 * s)).mp hz
    let k := n / 2
    have hDec : (n : ℝ) = 2 * (k : ℝ) + ((n % 2 : ℤ) : ℝ) := by
      exact_mod_cast (show n = 2 * k + n % 2 by dsimp [k]; omega)
    have hS : s = (k : ℝ) * a + ((n % 2 : ℤ) : ℝ) * (a / 2) := by
      calc
        s = (2 * s) / 2 := by ring
        _ = _ := by rw [hn, hDec]; ring
    have hBase : y = x + u r + v s := by
      rw [add_assoc, show u r + v s = z from hSum z, hy]
    have hModulo : (y : Torus basis) = (↑(x + u r + v (((n % 2 : ℤ) : ℝ) * (a / 2))) : Torus basis) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [hBase, hS, map_add]
      rw [show x + u r + (v ((k : ℝ) * a) + v (((n % 2 : ℤ) : ℝ) * (a / 2))) -
        (x + u r + v (((n % 2 : ℤ) : ℝ) * (a / 2))) = v ((k : ℝ) * a) by abel]
      exact (ha _).mpr ⟨k, rfl⟩
    rcases Int.emod_two_eq_zero_or_one n with hEven | hOdd
    · refine Or.inl ⟨r, ?_⟩
      simpa only [hEven, Int.cast_zero, zero_mul, map_zero, add_zero] using hModulo.symm
    · refine Or.inr ⟨r, ?_⟩
      simpa only [hOdd, Int.cast_one, one_mul] using hModulo.symm
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · apply (A.fixed_add_iff_sub_linear_mem_lattice g x (u r) hx).mpr
      rw [hD, hu]
      simp
    · change g • ((x + u r + v (a / 2) : Plane) : Torus basis) =
        ((x + u r + v (a / 2) : Plane) : Torus basis)
      rw [add_assoc]
      apply (A.fixed_add_iff_sub_linear_mem_lattice g x (u r + v (a / 2)) hx).mpr
      rw [hD, hIm, show 2 * (a / 2) = a by ring]
      exact (ha a).mpr ⟨1, by simp⟩

private theorem exists_horizontal_axis_period (g : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear g p) = conj (c p)) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t : ℝ, complexAxis c 1 t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a := by
  obtain ⟨a, ha⟩ := exists_axis_lattice_period basis (complexAxis c 1) (isometry_complexAxis c norm_one)
  let r : Plane →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp c.toLinearMap
  have h : ∃ i, r (basis i) ≠ 0 := by
    by_contra! h
    have hz : r = 0 := basis.ext fun i => h i
    have he := LinearMap.congr_fun hz (c.symm 1)
    change (c (c.symm 1)).re = 0 at he
    simp at he
  obtain ⟨i, hi⟩ := h
  let z := latticeBasisVector basis i
  have he : (z : Plane) + A.linear g (z : Plane) = complexAxis c 1 (2 * r (z : Plane)) := by
    apply c.injective
    rw [map_add, hc, complexAxis_coordinates]
    change c (z : Plane) + conj (c (z : Plane)) = (2 * (c (z : Plane)).re) • (1 : ℂ)
    apply Complex.ext
    · simp [Complex.add_re]
      ring
    · simp
  have hz : complexAxis c 1 (2 * r (z : Plane)) ∈ lattice basis :=
    he ▸ (lattice basis).add_mem z.property (A.lattice_mem g z)
  obtain ⟨n, hn⟩ := (ha _).mp hz
  refine ⟨a, ?_, ha⟩
  intro hzero
  rw [hzero, mul_zero, mul_eq_zero] at hn
  exact hn.elim (by norm_num) hi

private theorem exists_transverse_axis_period (g : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear g p) = conj (c p)) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t : ℝ, complexAxis c Complex.I t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a := by
  obtain ⟨a, ha⟩ := exists_axis_lattice_period basis (complexAxis c Complex.I) (isometry_complexAxis c Complex.norm_I)
  let r : Plane →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap.comp c.toLinearMap
  have h : ∃ i, r (basis i) ≠ 0 := by
    by_contra! h
    have hz : r = 0 := basis.ext fun i => h i
    have he := LinearMap.congr_fun hz (c.symm Complex.I)
    change (c (c.symm Complex.I)).im = 0 at he
    simp at he
  obtain ⟨i, hi⟩ := h
  let z := latticeBasisVector basis i
  have hz : complexAxis c Complex.I (2 * r (z : Plane)) ∈ lattice basis :=
    A.sub_reversing_eq_complexAxis g c hc (z : Plane) ▸ (lattice basis).sub_mem z.property (A.lattice_mem g z)
  obtain ⟨n, hn⟩ := (ha _).mp hz
  refine ⟨a, ?_, ha⟩
  intro hzero
  rw [hzero, mul_zero, mul_eq_zero] at hn
  exact hn.elim (by norm_num) hi

private theorem eq_half_integer_mul_of_double_eq {x a : ℝ} {n : ℤ} (h : 2 * x = (n : ℝ) * a) :
    x = (((n / 2 : ℤ) : ℝ) + ((n % 2 : ℤ) : ℝ) / 2) * a := by
  have hn : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + ((n % 2 : ℤ) : ℝ) := by
    exact_mod_cast (show n = 2 * (n / 2) + n % 2 by omega)
  calc
    x = (2 * x) / 2 := by ring
    _ = _ := by rw [h, hn]; ring

set_option maxHeartbeats 1300000 in
/-- A lattice preserved by a reflection is rectangular or centered
rectangular in reflection coordinates. In the centered case it consists
of the rectangular grid and its translate by both half-periods. -/
theorem exists_rectangular_or_centered_reflection_lattice (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) :
    ∃ (c : Plane ≃ₗᵢ[ℝ] ℂ) (a b : ℝ), (∀ p, c (A.linear g p) = conj (c p)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      let grid (η : ℝ) := range fun mn : ℤ × ℤ =>
        complexAxis c 1 (((mn.1 : ℝ) + η) * a) + complexAxis c Complex.I (((mn.2 : ℝ) + η) * b)
      ((lattice basis : Set Plane) = grid 0 ∨ (lattice basis : Set Plane) = grid 0 ∪ grid (1 / 2)) := by
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing (A.linear g) hg
  obtain ⟨a, ha, hU⟩ := A.exists_horizontal_axis_period g c hc
  obtain ⟨b, hb, hV⟩ := A.exists_transverse_axis_period g c hc
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  let grid (η : ℝ) := range fun mn : ℤ × ℤ => u (((mn.1 : ℝ) + η) * a) + v (((mn.2 : ℝ) + η) * b)
  let center := u (a / 2) + v (b / 2)
  have huLat (m : ℤ) : u ((m : ℝ) * a) ∈ lattice basis := (hU _).mpr ⟨m, rfl⟩
  have hvLat (n : ℤ) : v ((n : ℝ) * b) ∈ lattice basis := (hV _).mpr ⟨n, rfl⟩
  have hAdd (z : Plane) : z + A.linear g z = u (2 * (c z).re) := by
    apply c.injective
    rw [map_add, hc, show c (u (2 * (c z).re)) = (2 * (c z).re) • (1 : ℂ) from complexAxis_coordinates c 1 _]
    apply Complex.ext
    · simp [Complex.add_re]
      ring
    · simp
  have hDecomp (z : Plane) : u (c z).re + v (c z).im = z := complexAxis_add_coordinates c z
  have hRectangle : grid 0 ⊆ (lattice basis : Set Plane) := by
    rintro _ ⟨⟨m, n⟩, rfl⟩
    exact (lattice basis).add_mem (by simpa only [add_zero] using huLat m)
      (by simpa only [add_zero] using hvLat n)
  have hUpper : (lattice basis : Set Plane) ⊆ grid 0 ∪ grid (1 / 2) := by
    intro z hz
    let x := (c z).re
    let y := (c z).im
    let Z : lattice basis := ⟨z, hz⟩
    have hx : u (2 * x) ∈ lattice basis := hAdd z ▸ (lattice basis).add_mem hz (A.lattice_mem g Z)
    have hy : v (2 * y) ∈ lattice basis :=
      A.sub_reversing_eq_complexAxis g c hc z ▸ (lattice basis).sub_mem hz (A.lattice_mem g Z)
    obtain ⟨m, hm⟩ := (hU (2 * x)).mp hx
    obtain ⟨n, hn⟩ := (hV (2 * y)).mp hy
    have hX := eq_half_integer_mul_of_double_eq hm
    have hY := eq_half_integer_mul_of_double_eq hn
    have hEvenX (he : m % 2 = 0) : n % 2 = 0 := by
      have hLat : u x ∈ lattice basis := by
        rw [hX, he, Int.cast_zero, zero_div, add_zero]
        exact huLat (m / 2)
      have heq : z - u x = v y := by rw [← hDecomp z]; change u x + v y - u x = v y; abel
      obtain ⟨j, hj⟩ := (hV y).mp (heq ▸ (lattice basis).sub_mem hz hLat)
      have hN : (n : ℝ) = 2 * (j : ℝ) := mul_right_cancel₀ hb (by rw [← hn, hj]; ring)
      have hN' : n = 2 * j := by exact_mod_cast hN
      omega
    have hEvenY (he : n % 2 = 0) : m % 2 = 0 := by
      have hLat : v y ∈ lattice basis := by
        rw [hY, he, Int.cast_zero, zero_div, add_zero]
        exact hvLat (n / 2)
      have heq : z - v y = u x := by rw [← hDecomp z]; change u x + v y - v y = u x; abel
      obtain ⟨j, hj⟩ := (hU x).mp (heq ▸ (lattice basis).sub_mem hz hLat)
      have hM : (m : ℝ) = 2 * (j : ℝ) := mul_right_cancel₀ ha (by rw [← hm, hj]; ring)
      have hM' : m = 2 * j := by exact_mod_cast hM
      omega
    rcases Int.emod_two_eq_zero_or_one m with he | ho
    · have hn' := hEvenX he
      refine Or.inl ⟨(m / 2, n / 2), ?_⟩
      simp only [he, hn', Int.cast_zero, zero_div] at hX hY
      change u ((((m / 2 : ℤ) : ℝ) + 0) * a) + v ((((n / 2 : ℤ) : ℝ) + 0) * b) = z
      rw [← hX, ← hY]
      exact hDecomp z
    · have hn' : n % 2 = 1 := (Int.emod_two_eq_zero_or_one n).resolve_left (fun h => by
        have hzero := hEvenY h
        omega)
      refine Or.inr ⟨(m / 2, n / 2), ?_⟩
      simp only [ho, hn', Int.cast_one] at hX hY
      change u ((((m / 2 : ℤ) : ℝ) + 1 / 2) * a) + v ((((n / 2 : ℤ) : ℝ) + 1 / 2) * b) = z
      rw [← hX, ← hY]
      exact hDecomp z
  have hCenter (m n : ℤ) : u (((m : ℝ) + 1 / 2) * a) + v (((n : ℝ) + 1 / 2) * b) =
      (u ((m : ℝ) * a) + v ((n : ℝ) * b)) + center := by
    rw [add_mul, add_mul, map_add, map_add, show 1 / 2 * a = a / 2 by ring, show 1 / 2 * b = b / 2 by ring]
    dsimp [center]
    abel
  refine ⟨c, a, b, hc, ha, hb, ?_⟩
  change (lattice basis : Set Plane) = grid 0 ∨ (lattice basis : Set Plane) = grid 0 ∪ grid (1 / 2)
  by_cases h : center ∈ lattice basis
  · refine Or.inr (Subset.antisymm hUpper ?_)
    rintro z (hz | ⟨⟨m, n⟩, rfl⟩)
    · exact hRectangle hz
    · change u (((m : ℝ) + 1 / 2) * a) + v (((n : ℝ) + 1 / 2) * b) ∈ lattice basis
      rw [hCenter]
      exact (lattice basis).add_mem ((lattice basis).add_mem (huLat m) (hvLat n)) h
  · refine Or.inl (Subset.antisymm ?_ hRectangle)
    intro z hz
    rcases hUpper hz with hGrid | ⟨⟨m, n⟩, hm⟩
    · exact hGrid
    · change u (((m : ℝ) + 1 / 2) * a) + v (((n : ℝ) + 1 / 2) * b) = z at hm
      rw [hCenter] at hm
      have hLat := (lattice basis).sub_mem hz ((lattice basis).add_mem (huLat m) (hvLat n))
      exact (h (by rwa [← hm, add_sub_cancel_left] at hLat)).elim

private theorem exists_rebased_affine_reflection_parallel_shift (g : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear g p) = conj (c p)) :
    letI := A.torusMulAction
    ∃ (x : Plane) (r : ℝ), ∀ y : Plane,
      g • ((x + y : Plane) : Torus basis) = ((x + A.linear g y + complexAxis c 1 r : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let x := complexAxis c Complex.I ((c t).im / 2)
  let r := (c t).re
  have hIm : (c x).im = (c t).im / 2 := by
    change (c (complexAxis c Complex.I ((c t).im / 2))).im = _
    rw [complexAxis_coordinates]
    simp
  have hSub := A.sub_reversing_eq_complexAxis g c hc x
  rw [hIm, show 2 * ((c t).im / 2) = (c t).im by ring] at hSub
  have hShift : A.linear g x + t = x + complexAxis c 1 r := by
    rw [← complexAxis_add_coordinates c t, ← hSub]
    abel
  refine ⟨x, r, fun y => ?_⟩
  change A.linearTorus g ((x + y : Plane) : Torus basis) + A.translation g = _
  rw [linearTorus, mapTorus_coe, ← ht, ← QuotientAddGroup.mk_add]
  apply congrArg (fun p : Plane => (p : Torus basis))
  change A.linear g (x + y) + t = x + A.linear g y + complexAxis c 1 r
  rw [map_add, show A.linear g x + A.linear g y + t = (A.linear g x + t) + A.linear g y by abel, hShift]
  abel

set_option maxHeartbeats 850000 in
/-- After shifting the origin, a reversing involution has translation
zero or one horizontal half-period in the supplied reflection coordinates. -/
theorem exists_rebased_affine_reflection_involution_of_periods (g : G)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) (a : ℝ)
    (hPeriod : ∀ t : ℝ, complexAxis c 1 t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a)
    (hgg : g * g = 1) :
    letI := A.torusMulAction
    ∃ (x : Plane) (r : ℝ), (r = 0 ∨ r = a / 2) ∧ ∀ y : Plane,
      g • ((x + y : Plane) : Torus basis) =
        ((x + A.linear g y + complexAxis c 1 r : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  obtain ⟨x, s, hAct⟩ := A.exists_rebased_affine_reflection_parallel_shift g c hc
  let u := complexAxis c 1
  have hZero : g • (x : Torus basis) = ((x + u s : Plane) : Torus basis) := by
    simpa only [add_zero, map_zero] using hAct 0
  have hL : A.linear g (u s) = u s := by
    apply c.injective
    rw [hc, show c (u s) = s • (1 : ℂ) from complexAxis_coordinates c 1 s]
    simp [Complex.real_smul]
  have hSquare : g • (g • (x : Torus basis)) = (x : Torus basis) := by rw [← mul_smul, hgg, one_smul]
  rw [hZero, hAct (u s), hL] at hSquare
  have hPeriod2 : u (2 * s) ∈ lattice basis := by
    have he := QuotientAddGroup.eq_iff_sub_mem.mp hSquare
    change x + u s + u s - x ∈ lattice basis at he
    rw [show x + u s + u s - x = u s + u s by abel, ← map_add, ← two_mul] at he
    exact he
  obtain ⟨n, hn⟩ := (hPeriod (2 * s)).mp hPeriod2
  let r := ((n % 2 : ℤ) : ℝ) * (a / 2)
  have hR : r = 0 ∨ r = a / 2 := by
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · exact Or.inl (by simp only [r, h, Int.cast_zero, zero_mul])
    · exact Or.inr (by simp only [r, h, Int.cast_one, one_mul])
  have hs : s = ((n / 2 : ℤ) : ℝ) * a + r := by
    rw [eq_half_integer_mul_of_double_eq hn]
    dsimp [r]
    ring
  refine ⟨x, r, hR, fun y => ?_⟩
  rw [hAct y]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change (x + A.linear g y + u s) - (x + A.linear g y + u r) ∈ lattice basis
  rw [hs, map_add, show x + A.linear g y + (u (((n / 2 : ℤ) : ℝ) * a) + u r) -
    (x + A.linear g y + u r) = u (((n / 2 : ℤ) : ℝ) * a) by abel]
  exact (hPeriod _).mpr ⟨n / 2, rfl⟩

/-- After shifting the origin, a reversing involution is represented by
a reflection with either zero or one half of a horizontal period as its translation. -/
theorem exists_rebased_affine_reflection_involution (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) (hgg : g * g = 1) :
    letI := A.torusMulAction
    ∃ (c : Plane ≃ₗᵢ[ℝ] ℂ) (a : ℝ) (x : Plane) (r : ℝ),
      (∀ p, c (A.linear g p) = conj (c p)) ∧ a ≠ 0 ∧
      (∀ t : ℝ, complexAxis c 1 t ∈ lattice basis ↔ ∃ n : ℤ, t = (n : ℝ) * a) ∧ (r = 0 ∨ r = a / 2) ∧
      ∀ y : Plane, g • ((x + y : Plane) : Torus basis) =
        ((x + A.linear g y + complexAxis c 1 r : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing (A.linear g) hg
  obtain ⟨a, ha, hPeriod⟩ := A.exists_horizontal_axis_period g c hc
  obtain ⟨x, r, hR, hAct⟩ := A.exists_rebased_affine_reflection_involution_of_periods g c hc a hPeriod hgg
  exact ⟨c, a, x, r, hc, ha, hPeriod, hR, hAct⟩

set_option maxHeartbeats 650000 in
/-- A reversing affine torus isometry has no fixed points, or its fixed
set is the union of two embedded circle images that coincide or are disjoint. -/
theorem reversing_fixedSet_empty_or_circleImages (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) :
    letI := A.torusMulAction
    let S := {p : Torus basis | g • p = p}
    S = ∅ ∨ ∃ (φ : UnitAddCircle →+ Torus basis) (a b : Torus basis), Continuous φ ∧ Injective φ ∧
      S = range (fun t => a + φ t) ∪ range (fun t => b + φ t) ∧
      (range (fun t => a + φ t) = range (fun t => b + φ t) ∨
        Disjoint (range (fun t => a + φ t)) (range (fun t => b + φ t))) := by
  let _ := A.torusMulAction
  let S := {p : Torus basis | g • p = p}
  rcases S.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact Or.inl he
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨c, a, hc, hS⟩ := A.exists_reversing_fixedSet_eq_parallelLineImages g hg x hp
    obtain ⟨t, ht, hPeriod⟩ := A.exists_horizontal_axis_period g c hc
    obtain ⟨φ, hCont, hInj, hImage⟩ := exists_circleParameter_of_axis_period basis (complexAxis c 1) ht hPeriod
    let y := x + complexAxis c Complex.I (a / 2)
    refine Or.inr ⟨φ, (x : Torus basis), (y : Torus basis), hCont, hInj, ?_,
      translated_circle_ranges_eq_or_disjoint φ _ _⟩
    rw [hImage x, hImage y]
    change S = _
    rw [show S = _ from hS]
    have hTranslate (r : ℝ) : x + complexAxis c 1 r + complexAxis c Complex.I (a / 2) =
        y + complexAxis c 1 r := by dsimp [y]; abel
    simp_rw [hTranslate]

set_option maxHeartbeats 750000 in
/-- The fixed locus of a reversing affine isometry is empty, a circle,
or the disjoint union of two circles. -/
theorem reversing_fixedSet_topology (g : G) (hg : LinearMap.det (A.linear g).toLinearMap < 0) :
    letI := A.torusMulAction
    let S := {p : Torus basis | g • p = p}
    S = ∅ ∨ Nonempty (UnitAddCircle ≃ₜ S) ∨ Nonempty (UnitAddCircle ⊕ UnitAddCircle ≃ₜ S) := by
  let _ := A.torusMulAction
  let S := {p : Torus basis | g • p = p}
  rcases A.reversing_fixedSet_empty_or_circleImages g hg with he | ⟨φ, a, b, hc, hi, hS, hDisj⟩
  · exact Or.inl he
  let f (t : UnitAddCircle) := a + φ t
  let h (t : UnitAddCircle) := b + φ t
  have hf : Continuous f := continuous_const.add hc
  have hh : Continuous h := continuous_const.add hc
  have hfi : Injective f := fun _ _ he => hi (add_left_cancel he)
  have hhi : Injective h := fun _ _ he => hi (add_left_cancel he)
  have hS' : S = range f ∪ range h := hS
  let F (t : UnitAddCircle) : S := ⟨f t, hS'.symm ▸ Or.inl (mem_range_self t)⟩
  let H (t : UnitAddCircle) : S := ⟨h t, hS'.symm ▸ Or.inr (mem_range_self t)⟩
  have hFC : Continuous F := hf.subtype_mk _
  have hHC : Continuous H := hh.subtype_mk _
  apply Or.inr
  rcases hDisj with he | hd
  · have hEq : S = range f := hS'.trans (by rw [← show range f = range h from he, union_self])
    have hBij : Bijective F := by
      refine ⟨fun _ _ h => hfi (congrArg Subtype.val h), ?_⟩
      intro p
      obtain ⟨t, ht⟩ := (hEq ▸ p.property : p.val ∈ range f)
      exact ⟨t, Subtype.ext ht⟩
    exact Or.inl ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hBij) hFC⟩
  · let E : UnitAddCircle ⊕ UnitAddCircle → S := Sum.elim F H
    have hE : Continuous E := continuous_sumElim.mpr ⟨hFC, hHC⟩
    have hNo (s t : UnitAddCircle) : f s ≠ h t := by
      intro he
      exact Set.disjoint_left.mp hd (mem_range_self s) ⟨t, he.symm⟩
    have hEi : Injective E := by
      intro s t he
      rcases s with s | s <;> rcases t with t | t
      · exact congrArg Sum.inl (hfi (congrArg Subtype.val he))
      · exact (hNo s t (congrArg Subtype.val he)).elim
      · exact (hNo t s (congrArg Subtype.val he).symm).elim
      · exact congrArg Sum.inr (hhi (congrArg Subtype.val he))
    have hEs : Surjective E := by
      intro p
      rcases (hS' ▸ p.property : p.val ∈ range f ∪ range h) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨.inl t, Subtype.ext ht⟩
      · exact ⟨.inr t, Subtype.ext ht⟩
    exact Or.inr ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E ⟨hEi, hEs⟩) hE⟩

end AffineTorusAction

end MinMax.FlatTorus
