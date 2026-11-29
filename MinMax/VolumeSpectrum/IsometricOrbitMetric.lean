import MinMax.VolumeSpectrum.IsometricOrbitCharts

/-!
# The metric on a finite isometric orbit quotient

The distance between two orbits is the minimum distance from one chosen
point to a translate of the other. The resulting metric induces the
quotient topology, and its balls lift to unions of balls of the same radius.
-/

namespace MinMax

open Function Metric MulAction Set Topology

variable (G X : Type*) [Group G] [Finite G] [MetricSpace X] [MulAction G X]

private theorem exists_isLeast_orbitDistances (x y : X) :
    ∃ d, IsLeast (range (fun g : G => dist x (g • y))) d := by
  obtain ⟨g, -, hg⟩ := exists_min_image (univ : Set G) (fun g => dist x (g • y))
    (Set.toFinite _) univ_nonempty
  refine ⟨dist x (g • y), mem_range_self g, ?_⟩
  rintro _ ⟨h, rfl⟩
  exact hg h (mem_univ h)

/-- The minimum distance from a point to another point's orbit. -/
noncomputable def orbitRepresentativeDist (x y : X) : ℝ :=
  (exists_isLeast_orbitDistances G X x y).choose

theorem exists_orbitRepresentativeDist_eq (x y : X) :
    ∃ g : G, orbitRepresentativeDist G X x y = dist x (g • y) := by
  obtain ⟨g, hg⟩ := (exists_isLeast_orbitDistances G X x y).choose_spec.1
  exact ⟨g, hg.symm⟩

theorem orbitRepresentativeDist_le (x y : X) (g : G) :
    orbitRepresentativeDist G X x y ≤ dist x (g • y) :=
  (exists_isLeast_orbitDistances G X x y).choose_spec.2 (mem_range_self g)

private theorem orbitRepresentativeDist_comm (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (x y : X) :
    orbitRepresentativeDist G X x y = orbitRepresentativeDist G X y x := by
  suffices h : ∀ u v : X, orbitRepresentativeDist G X u v ≤ orbitRepresentativeDist G X v u from
    le_antisymm (h x y) (h y x)
  intro u v
  obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G X v u
  calc
    orbitRepresentativeDist G X u v ≤ dist u (g⁻¹ • v) := orbitRepresentativeDist_le G X u v _
    _ = dist (g • u) v := by
      rw [← (hiso g).dist_eq, smul_inv_smul]
    _ = orbitRepresentativeDist G X v u := (dist_comm _ _).trans hg.symm

private theorem orbitRepresentativeDist_smul_right (x y : X) (g : G) :
    orbitRepresentativeDist G X x (g • y) = orbitRepresentativeDist G X x y := by
  suffices h : ∀ (z : X) (a : G), orbitRepresentativeDist G X x (a • z) ≤ orbitRepresentativeDist G X x z from
    le_antisymm (h y g) (by simpa only [inv_smul_smul] using h (g • y) g⁻¹)
  intro z a
  obtain ⟨a₀, ha₀⟩ := exists_orbitRepresentativeDist_eq G X x z
  calc
    orbitRepresentativeDist G X x (a • z) ≤ dist x ((a₀ * a⁻¹) • (a • z)) :=
      orbitRepresentativeDist_le G X x (a • z) _
    _ = orbitRepresentativeDist G X x z := by simpa only [mul_smul, inv_smul_smul] using ha₀.symm

variable (hiso : ∀ g : G, Isometry (fun x : X => g • x))

/-- The minimum distance between representatives of two finite orbits. -/
noncomputable def orbitDistance (u v : MulAction.orbitRel.Quotient G X) : ℝ :=
  Quotient.liftOn₂' u v (orbitRepresentativeDist G X) (by
    intro x y x' y' hx hy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hx)
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hy)
    rw [← hg, ← hh, orbitRepresentativeDist_smul_right, orbitRepresentativeDist_comm G X hiso (g • x'),
      orbitRepresentativeDist_smul_right, orbitRepresentativeDist_comm G X hiso x' y'])

@[simp] theorem orbitDistance_projection (x y : X) :
    orbitDistance G X hiso (orbitQuotientProjection G X x) (orbitQuotientProjection G X y) =
      orbitRepresentativeDist G X x y := rfl

omit [Finite G] [MetricSpace X] in
private theorem orbitQuotientProjection_surjective : Surjective (orbitQuotientProjection G X) :=
  @Quotient.mk'_surjective X (MulAction.orbitRel G X)

omit [Finite G] [MetricSpace X] in
private theorem orbitQuotientProjection_smul (g : G) (x : X) :
    orbitQuotientProjection G X (g • x) = orbitQuotientProjection G X x :=
  Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

/-- The finite orbit quotient carries its distance-minimizing metric with
the existing quotient topology. -/
@[instance_reducible]
noncomputable def orbitQuotientMetric : MetricSpace (MulAction.orbitRel.Quotient G X) := by
  let q := orbitQuotientProjection G X
  let d := orbitDistance G X hiso
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hsurj : Surjective q := orbitQuotientProjection_surjective G X
  have hd (x y : X) : d (q x) (q y) ≤ dist x y := by
    simpa only [d, q, orbitDistance_projection, one_smul] using orbitRepresentativeDist_le G X x y 1
  have hmin (x y : X) : ∃ g : G, d (q x) (q y) = dist x (g • y) :=
    exists_orbitRepresentativeDist_eq G X x y
  refine MetricSpace.ofDistTopology d ?_ ?_ ?_ ?_ ?_
  · intro u
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨g, hg⟩ := hmin x x
    exact le_antisymm ((hd x x).trans_eq (dist_self x)) (hg ▸ dist_nonneg)
  · intro u v
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, rfl⟩ := hsurj v
    exact orbitRepresentativeDist_comm G X hiso x y
  · intro u v w
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨z, rfl⟩ := hsurj w
    obtain ⟨g, hg⟩ := hmin x y
    obtain ⟨h, hh⟩ := hmin y z
    calc
      d (q x) (q z) ≤ dist x ((g * h) • z) := orbitRepresentativeDist_le G X x z _
      _ ≤ dist x (g • y) + dist (g • y) (g • (h • z)) := by
        rw [mul_smul]
        exact dist_triangle _ _ _
      _ = d (q x) (q y) + d (q y) (q z) := by rw [(hiso g).dist_eq, hg, hh]
  · intro s
    rw [← hq.isCoinducing.isOpen_preimage]
    constructor
    · intro hs u hu
      obtain ⟨x, rfl⟩ := hsurj u
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hs x hu
      refine ⟨r, hr, fun v hv => ?_⟩
      obtain ⟨y, rfl⟩ := hsurj v
      obtain ⟨g, hg⟩ := hmin x y
      have hy : g • y ∈ ball x r := by simpa only [mem_ball, dist_comm (g • y), ← hg] using hv
      have hgy : q (g • y) ∈ s := hb hy
      change orbitQuotientProjection G X (g • y) ∈ s at hgy
      rwa [orbitQuotientProjection_smul G X] at hgy
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨r, hr, hb⟩ := hs (q x) hx
      refine ⟨r, hr, fun y hy => hb (q y) ?_⟩
      exact (hd x y).trans_lt (by simpa only [mem_ball, dist_comm y x] using hy)
  · intro u v huv
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨g, hg⟩ := hmin x y
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g, (dist_eq_zero.mp (hg.symm.trans huv)).symm⟩))

/-- The preimage of a quotient ball is the union of the balls of the same
radius about representatives in the center's orbit. -/
theorem preimage_orbitQuotientProjection_ball (x : X) (r : ℝ) :
    letI := orbitQuotientMetric G X hiso
    (orbitQuotientProjection G X) ⁻¹' ball (orbitQuotientProjection G X x) r =
      ⋃ g : G, ball (g • x) r := by
  let _ := orbitQuotientMetric G X hiso
  ext y
  change orbitRepresentativeDist G X y x < r ↔ y ∈ ⋃ g : G, ball (g • x) r
  simp only [mem_iUnion, mem_ball]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G X y x
    exact ⟨g, hg ▸ h⟩
  · rintro ⟨g, hg⟩
    exact (orbitRepresentativeDist_le G X y x g).trans_lt hg

/-- Taking the quotient of a ball gives the ball of the same radius
about its image. -/
theorem image_ball_orbitQuotientProjection (x : X) (r : ℝ) :
    letI := orbitQuotientMetric G X hiso
    orbitQuotientProjection G X '' ball x r = ball (orbitQuotientProjection G X x) r := by
  let _ := orbitQuotientMetric G X hiso
  let q := orbitQuotientProjection G X
  ext z
  obtain ⟨y, rfl⟩ := orbitQuotientProjection_surjective G X z
  change q y ∈ q '' ball x r ↔ orbitRepresentativeDist G X y x < r
  constructor
  · rintro ⟨u, hu, hq⟩
    have he : orbitRepresentativeDist G X u x < r :=
      (orbitRepresentativeDist_le G X u x 1).trans_lt (by simpa only [mem_ball, one_smul] using hu)
    change orbitDistance G X hiso (q u) (q x) < r at he
    rwa [hq] at he
  · intro h
    obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G X y x
    have he : dist (g⁻¹ • y) x = dist y (g • x) := by
      rw [← (hiso g).dist_eq, smul_inv_smul]
    refine ⟨g⁻¹ • y, ?_, orbitQuotientProjection_smul G X _ _⟩
    rw [mem_ball, he, ← hg]
    exact h

omit [Finite G] in
theorem isometry_stabilizerBall_smul (x : X) (r : ℝ) (g : MulAction.stabilizer G x) :
    Isometry (fun u : stabilizerBall G X hiso x r => g • u) :=
  fun u v => hiso g.val u.val v.val

private theorem orbitRepresentativeDist_eq_stabilizerBall (x : X) {r : ℝ}
    (hsep : ∀ g : G, g • x ≠ x → 4 * r ≤ dist (g • x) x)
    (u v : stabilizerBall G X hiso x r) :
    orbitRepresentativeDist G X u.val v.val =
      orbitRepresentativeDist (MulAction.stabilizer G x) (stabilizerBall G X hiso x r) u v := by
  let H := MulAction.stabilizer G x
  let U := stabilizerBall G X hiso x r
  obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G X u.val v.val
  obtain ⟨h, hh⟩ := exists_orbitRepresentativeDist_eq H U u v
  apply le_antisymm
  · rw [hh]
    exact orbitRepresentativeDist_le G X u.val v.val h.val
  · have hfix : g • x = x := by
      by_contra hn
      have h₁ := dist_triangle (g • x) (g • v.val) x
      have h₂ := dist_triangle (g • v.val) u.val x
      have h₃ : orbitRepresentativeDist G X u.val v.val ≤ dist u.val v.val := by
        simpa only [one_smul] using orbitRepresentativeDist_le G X u.val v.val 1
      have h₄ := dist_triangle u.val x v.val
      have hu : dist u.val x < r := u.property
      have hv : dist v.val x < r := v.property
      rw [(hiso g).dist_eq, dist_comm x v.val] at h₁
      rw [dist_comm (g • v.val) u.val, ← hg] at h₂
      rw [dist_comm x v.val] at h₄
      linarith [hsep g hn]
    rw [hg]
    exact orbitRepresentativeDist_le H U u v ⟨g, hfix⟩

/-- If translates of the center are far enough apart, the quotient ball
is isometric to the ball modulo the point stabilizer. -/
noncomputable def stabilizerBall_orbitIsometry (x : X) {r : ℝ}
    (hsep : ∀ g : G, g • x ≠ x → 4 * r ≤ dist (g • x) x) :
    letI := orbitQuotientMetric G X hiso
    let H := MulAction.stabilizer G x
    let U := stabilizerBall G X hiso x r
    letI := orbitQuotientMetric H U (isometry_stabilizerBall_smul G X hiso x r)
    MulAction.orbitRel.Quotient H U ≃ᵢ ball (orbitQuotientProjection G X x) r := by
  letI := orbitQuotientMetric G X hiso
  let H := MulAction.stabilizer G x
  let U := stabilizerBall G X hiso x r
  letI := orbitQuotientMetric H U (isometry_stabilizerBall_smul G X hiso x r)
  let q := orbitQuotientProjection G X
  let f₀ (u : U) : ball (q x) r := ⟨q u.val, by
    rw [← image_ball_orbitQuotientProjection G X hiso]
    exact mem_image_of_mem q u.property⟩
  let f : MulAction.orbitRel.Quotient H U → ball (q x) r := Quotient.lift f₀ (by
    intro u v huv
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp huv)
    apply Subtype.ext
    change q u.val = q v.val
    rw [← congrArg Subtype.val hg]
    exact orbitQuotientProjection_smul G X g.val v.val)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro u v
    obtain ⟨u, rfl⟩ := orbitQuotientProjection_surjective H U u
    obtain ⟨v, rfl⟩ := orbitQuotientProjection_surjective H U v
    exact orbitRepresentativeDist_eq_stabilizerBall G X hiso x hsep u v
  have hfs : Surjective f := by
    intro z
    have hz : z.val ∈ q '' ball x r := by
      rw [image_ball_orbitQuotientProjection G X hiso]
      exact z.property
    obtain ⟨y, hy, he⟩ := hz
    exact ⟨orbitQuotientProjection H U ⟨y, hy⟩, Subtype.ext he⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hf.injective, hfs⟩, isometry_toFun := hf }

/-- An equivariant isometry induces an isometry of finite orbit quotients. -/
noncomputable def orbitIsometryCongr {Y : Type*} [MetricSpace Y] [MulAction G Y]
    (hisoY : ∀ g : G, Isometry (fun y : Y => g • y))
    (e : X ≃ᵢ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    letI := orbitQuotientMetric G X hiso
    letI := orbitQuotientMetric G Y hisoY
    MulAction.orbitRel.Quotient G X ≃ᵢ MulAction.orbitRel.Quotient G Y := by
  letI := orbitQuotientMetric G X hiso
  letI := orbitQuotientMetric G Y hisoY
  have hrel (x y : X) : MulAction.orbitRel G X x y ↔ MulAction.orbitRel G Y (e x) (e y) := by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, (he g y).symm.trans (congrArg e hg)⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, e.injective ((he g y).trans hg)⟩
  let q := Homeomorph.Quotient.congr e.toHomeomorph hrel
  refine { toEquiv := q.toEquiv, isometry_toFun := Isometry.of_dist_eq fun u v => ?_ }
  obtain ⟨x, rfl⟩ := orbitQuotientProjection_surjective G X u
  obtain ⟨y, rfl⟩ := orbitQuotientProjection_surjective G X v
  change orbitRepresentativeDist G Y (e x) (e y) = orbitRepresentativeDist G X x y
  have hd (g : G) : dist (e x) (g • e y) = dist x (g • y) := by rw [← he g y, e.dist_eq]
  obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G X x y
  obtain ⟨k, hk⟩ := exists_orbitRepresentativeDist_eq G Y (e x) (e y)
  exact le_antisymm
    ((orbitRepresentativeDist_le G Y (e x) (e y) g).trans_eq ((hd g).trans hg.symm))
    ((orbitRepresentativeDist_le G X x y k).trans_eq ((hd k).symm.trans hk.symm))

end MinMax
