import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.TorusPolyhedralSegments

/-!
# Shortest segments in finite affine torus quotients

Every point of a flat torus has a plane lift attaining its quotient norm.
Combining these lifts with finite orbit minimization produces projected
straight segments realizing distance in every finite affine torus quotient.
-/

namespace MinMax.FlatTorus

open Function Metric Set unitInterval
open scoped NNReal

variable {basis : LatticeBasis}

/-- Every flat-torus point has a plane lift attaining its quotient norm. -/
theorem exists_plane_lift_norm_eq (q : Torus basis) :
    ∃ x : Plane, (x : Torus basis) = q ∧ ‖x‖ = ‖q‖ := by
  obtain ⟨x₀, hx₀, hx₀norm⟩ :=
    QuotientAddGroup.exists_norm_mk_lt q (by positivity : (0 : ℝ) < 1)
  let S : Set (lattice basis) :=
    {z | ‖x₀ + (z : Plane)‖ ≤ ‖q‖ + 1}
  have hSfinite : S.Finite := by
    apply (finite_lattice_inter basis
      (Metric.isBounded_closedBall (x := -x₀) (r := ‖q‖ + 1))).subset
    intro z hz
    change ‖x₀ + (z : Plane)‖ ≤ ‖q‖ + 1 at hz
    change (z : Plane) ∈ Metric.closedBall (-x₀) (‖q‖ + 1)
    change dist (z : Plane) (-x₀) ≤ ‖q‖ + 1
    simpa only [dist_eq_norm, sub_neg_eq_add, add_comm] using hz
  have hzero : (0 : lattice basis) ∈ S := by
    dsimp [S]
    simpa only [Submodule.coe_zero, add_zero] using hx₀norm.le
  obtain ⟨z, hzS, hzmin⟩ :=
    exists_min_image S (fun w : lattice basis => ‖x₀ + (w : Plane)‖)
      hSfinite ⟨0, hzero⟩
  refine ⟨x₀ + (z : Plane), ?_, le_antisymm ?_ ?_⟩
  · rw [QuotientAddGroup.mk_add]
    have hz0 : (((z : Plane) : Torus basis)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr z.property
    rw [hz0, add_zero, hx₀]
  · by_contra! hstrict
    let ε := (‖x₀ + (z : Plane)‖ - ‖q‖) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨y, hyq, hynorm⟩ := QuotientAddGroup.exists_norm_mk_lt q hε
    let w : lattice basis :=
      ⟨y - x₀, QuotientAddGroup.eq_iff_sub_mem.mp (hyq.trans hx₀.symm)⟩
    have hwval : x₀ + (w : Plane) = y := by
      dsimp [w]
      abel
    have hylt : ‖y‖ < ‖x₀ + (z : Plane)‖ := by
      dsimp [ε] at hynorm
      linarith
    have hwS : w ∈ S := by
      change ‖x₀ + (w : Plane)‖ ≤ ‖q‖ + 1
      rw [hwval]
      exact hylt.le.trans hzS
    have hmin := hzmin w hwS
    rw [hwval] at hmin
    exact (not_le_of_gt hylt) hmin
  · have hnorm : ‖((x₀ + (z : Plane) : Plane) : Torus basis)‖ ≤
        ‖x₀ + (z : Plane)‖ :=
      QuotientAddGroup.norm_mk_le_norm
    have hlift : ((x₀ + (z : Plane) : Plane) : Torus basis) = q := by
      rw [QuotientAddGroup.mk_add]
      have hz0 : (((z : Plane) : Torus basis)) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr z.property
      rw [hz0, add_zero, hx₀]
    rwa [hlift] at hnorm

/-- The distance between two flat-torus points is attained by a pair of
plane lifts. -/
theorem exists_plane_lifts_dist_eq (q r : Torus basis) :
    ∃ x y : Plane,
      (x : Torus basis) = q ∧ (y : Torus basis) = r ∧ ‖y - x‖ = dist q r := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
      obtain ⟨v, hv, hvnorm⟩ :=
        exists_plane_lift_norm_eq (basis := basis) (r - (x : Torus basis))
      refine ⟨x, x + v, rfl, ?_, ?_⟩
      · rw [QuotientAddGroup.mk_add, hv]
        abel
      · have hsub : x + v - x = v := by abel
        rw [hsub, hvnorm, dist_eq_norm, norm_sub_rev]

private theorem dist_eq_mul_of_lipschitzWith_of_endpoint_dist
    {X : Type*} [PseudoMetricSpace X] (γ : unitInterval → X) (L : ℝ≥0)
    (hγ : LipschitzWith L γ) (hend : dist (γ 0) (γ 1) = L)
    (s t : unitInterval) :
    dist (γ s) (γ t) = dist s t * L := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm (γ s) (γ t), dist_comm s t]
    exact this t s (le_of_not_ge hst)
  apply le_antisymm
  · simpa only [mul_comm] using hγ.dist_le_mul s t
  · have h0s := hγ.dist_le_mul (0 : unitInterval) s
    have ht1 := hγ.dist_le_mul t (1 : unitInterval)
    have htri :
        dist (γ 0) (γ 1) ≤
          dist (γ 0) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ 1) := by
      calc
        dist (γ 0) (γ 1) ≤ dist (γ 0) (γ s) + dist (γ s) (γ 1) :=
          dist_triangle _ _ _
        _ ≤ dist (γ 0) (γ s) +
            (dist (γ s) (γ t) + dist (γ t) (γ 1)) :=
          by
            gcongr
            exact dist_triangle _ _ _
        _ = dist (γ 0) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ 1) := by
          ring
    have hdist0s : dist (0 : unitInterval) s = (s : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |0 - (s : ℝ)| = (s : ℝ)
      rw [zero_sub, abs_neg, abs_of_nonneg s.property.1]
    have hdistt1 : dist t (1 : unitInterval) = 1 - (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - 1| = 1 - (t : ℝ)
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      ring
    have hdistst : dist s t = (t : ℝ) - (s : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hst' : (s : ℝ) ≤ (t : ℝ) := hst
      rw [abs_of_nonpos (sub_nonpos.mpr hst')]
      ring
    rw [hend] at htri
    rw [hdist0s] at h0s
    rw [hdistt1] at ht1
    rw [hdistst]
    nlinarith

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The nearest plane lift of an orbit can be chosen from any fixed plane
representative of the starting point. -/
theorem exists_affineQuotientPlaneLift_dist_eq [Finite G] (a : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ q : MulAction.orbitRel.Quotient G (Torus basis),
      ∃ b : Plane, orbitQuotientProjection G (Torus basis) (b : Torus basis) = q ∧
        dist b a = dist q (orbitQuotientProjection G (Torus basis) (a : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q
  induction q using Quotient.inductionOn' with
  | h x =>
      let y := (a : Torus basis)
      obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G (Torus basis) y x
      obtain ⟨v, hv, hNorm⟩ := exists_plane_lift_norm_eq (basis := basis) (g • x - y)
      have hEnd : ((a + v : Plane) : Torus basis) = g • x := by
        rw [QuotientAddGroup.mk_add, hv]
        change y + (g • x - y) = _
        abel
      refine ⟨a + v, ?_, ?_⟩
      · rw [hEnd]
        exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
      · rw [dist_eq_norm, show a + v - a = v by abel, hNorm, ← dist_eq_norm, dist_comm (g • x) y]
        have hQuotient : dist (orbitQuotientProjection G (Torus basis) y)
            (orbitQuotientProjection G (Torus basis) x) = dist y (g • x) := hg
        exact hQuotient.symm.trans (dist_comm _ _)

/-- The projection from a flat torus to a finite affine orbit quotient is
one-Lipschitz. -/
theorem lipschitzWith_orbitProjection [Finite G] :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzWith 1 (orbitQuotientProjection G (Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change orbitRepresentativeDist G (Torus basis) x y ≤ 1 * dist x y
  simpa only [one_mul, one_smul] using
    (orbitRepresentativeDist_le G (Torus basis) x y 1)

/-- The straight plane segment projected first to the torus and then to a
finite affine orbit quotient. -/
noncomputable def affineQuotientSegment [Finite G] (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    C(unitInterval, MulAction.orbitRel.Quotient G (Torus basis)) := by
  letI := A.torusMulAction
  letI := A.orbitMetric
  exact ⟨fun t => orbitQuotientProjection G (Torus basis)
      (torusSegmentPath basis a b t),
    A.lipschitzWith_orbitProjection.continuous.comp
      (torusSegmentPath basis a b).continuous⟩

@[simp] theorem affineQuotientSegment_zero [Finite G] (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.affineQuotientSegment a b 0 =
      orbitQuotientProjection G (Torus basis) (a : Torus basis) := by
  simp [affineQuotientSegment, torusSegmentPath]

@[simp] theorem affineQuotientSegment_one [Finite G] (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.affineQuotientSegment a b 1 =
      orbitQuotientProjection G (Torus basis) (b : Torus basis) := by
  simp [affineQuotientSegment, torusSegmentPath]

theorem lipschitzWith_affineQuotientSegment [Finite G] (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzWith ‖b - a‖₊ (A.affineQuotientSegment a b) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change LipschitzWith ‖b - a‖₊
    ((orbitQuotientProjection G (Torus basis)) ∘ torusSegmentPath basis a b)
  simpa only [one_mul] using
    A.lipschitzWith_orbitProjection.comp
      (lipschitzWith_torusSegmentPath (basis := basis) a b)

/-- Every pair of points in a finite affine torus quotient is joined by the
projection of a straight plane segment whose speed is their quotient
distance. -/
theorem exists_affineQuotientSegment_dist_eq [Finite G] :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ q r : MulAction.orbitRel.Quotient G (Torus basis),
    ∃ a b : Plane,
      A.affineQuotientSegment a b 0 = q ∧
      A.affineQuotientSegment a b 1 = r ∧
      ‖b - a‖ = dist q r ∧
      LipschitzWith (⟨dist q r, dist_nonneg⟩ : ℝ≥0)
        (A.affineQuotientSegment a b) ∧
      ∀ s t : unitInterval,
        dist (A.affineQuotientSegment a b s) (A.affineQuotientSegment a b t) =
          dist s t * dist q r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q r
  induction q using Quotient.inductionOn' with
  | h x =>
      induction r using Quotient.inductionOn' with
      | h y =>
          obtain ⟨g, hg⟩ :=
            exists_orbitRepresentativeDist_eq G (Torus basis) x y
          obtain ⟨a, b, ha, hb, hab⟩ :=
            exists_plane_lifts_dist_eq (basis := basis) x (g • y)
          have hquot :
              dist (orbitQuotientProjection G (Torus basis) x)
                  (orbitQuotientProjection G (Torus basis) y) =
                dist x (g • y) := by
            change orbitRepresentativeDist G (Torus basis) x y = dist x (g • y)
            exact hg
          have hnorm : ‖b - a‖ =
              dist (orbitQuotientProjection G (Torus basis) x)
                (orbitQuotientProjection G (Torus basis) y) :=
            hab.trans hquot.symm
          have hstart : A.affineQuotientSegment a b 0 =
              orbitQuotientProjection G (Torus basis) x := by
            rw [A.affineQuotientSegment_zero, ha]
          have hend : A.affineQuotientSegment a b 1 =
              orbitQuotientProjection G (Torus basis) y := by
            rw [A.affineQuotientSegment_one, hb]
            exact Quotient.sound' (MulAction.orbitRel_apply.mpr
              (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
          have hlip := A.lipschitzWith_affineQuotientSegment a b
          have hconst : ‖b - a‖₊ =
              (⟨dist (orbitQuotientProjection G (Torus basis) x)
                (orbitQuotientProjection G (Torus basis) y), dist_nonneg⟩ : ℝ≥0) := by
            ext
            simp only [coe_nnnorm]
            exact hnorm
          refine ⟨a, b, hstart, hend, hnorm, hconst ▸ hlip, ?_⟩
          intro s t
          have hendpoint :
              dist (A.affineQuotientSegment a b 0)
                  (A.affineQuotientSegment a b 1) = (‖b - a‖₊ : ℝ) := by
            rw [hstart, hend, coe_nnnorm, hnorm]
          have hspeed := dist_eq_mul_of_lipschitzWith_of_endpoint_dist
            (A.affineQuotientSegment a b) ‖b - a‖₊ hlip hendpoint s t
          have hmkx : orbitQuotientProjection G (Torus basis) x =
              (Quotient.mk'' x : MulAction.orbitRel.Quotient G (Torus basis)) := by
            change @Quotient.mk' (Torus basis) (MulAction.orbitRel G (Torus basis)) x =
              Quotient.mk'' x
            rw [Quotient.mk''_eq_mk]
            rfl
          have hmky : orbitQuotientProjection G (Torus basis) y =
              (Quotient.mk'' y : MulAction.orbitRel.Quotient G (Torus basis)) := by
            change @Quotient.mk' (Torus basis) (MulAction.orbitRel G (Torus basis)) y =
              Quotient.mk'' y
            rw [Quotient.mk''_eq_mk]
            rfl
          rw [← hmkx, ← hmky]
          simpa only [coe_nnnorm, hnorm] using hspeed

end AffineTorusAction

end MinMax.FlatTorus
