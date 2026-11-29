import MinMax.FlatTorus.SupportedArcPaths

/-!
# Injectivity of projection on simple lifted arcs

Subdividing a planar arc into pieces shorter than the local isometry
radius gives a finite chain of simple arcs on the torus. Inessentiality
rules out distinct endpoints with the same torus image.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal

private theorem dist_convexComb_unitInterval {a b : I} (hab : a ≤ b) (u v : I) :
    dist (Icc.convexComb a b u) (Icc.convexComb a b v) = ((b : ℝ) - a) * dist u v := by
  have h (u v : I) : ((Icc.convexComb a b u : I) : ℝ) - (Icc.convexComb a b v : I) =
      ((b : ℝ) - a) * ((u : ℝ) - v) := by
    simp only [Icc.coe_convexComb]
    ring
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, h, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]

private theorem lipschitzWith_convexComb_unitInterval {a b : I} (hab : a ≤ b) :
    LipschitzWith 1 (Icc.convexComb a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_convexComb_unitInterval hab, NNReal.coe_one, one_mul]
  exact mul_le_of_le_one_left dist_nonneg (by linarith [a.property.1, b.property.2])

private theorem convexComb_mem_inner_of_lt {a b : I} (hab : a < b) {t : I}
    (ht : 0 < t.val ∧ t.val < 1) :
    0 < (Icc.convexComb a b t : I).val ∧ (Icc.convexComb a b t : I).val < 1 := by
  have hΔ : 0 < (b : ℝ) - a := sub_pos.mpr (show (a : ℝ) < b from hab)
  simp only [Icc.coe_convexComb]
  constructor
  · nlinarith [a.property.1, mul_pos ht.1 hΔ]
  · nlinarith [b.property.2, mul_pos (sub_pos.mpr ht.2) hΔ]

variable {basis : LatticeBasis}

/-- Lattice projection is one-Lipschitz for the flat quotient metric. -/
theorem lipschitzWith_torusProjection (basis : LatticeBasis) :
    LipschitzWith 1 (fun x : Plane => (x : Torus basis)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

private noncomputable abbrev projectedPlanePath (F : C(I, Plane)) :
    Path (F 0 : Torus basis) (F 1 : Torus basis) :=
  ⟨⟨fun t => (F t : Torus basis), QuotientAddGroup.continuous_mk.comp F.continuous⟩, rfl, rfl⟩

private theorem lift_projectedPlaneSubpath_one (F : C(I, Plane)) (a b : I) (x : Plane) (hx : x = F a)
    (hx' : (x : Torus basis) = projectedPlanePath (basis := basis) F a) :
    liftTorusPath basis x ((projectedPlanePath (basis := basis) F).subpath a b) hx' 1 = F b := by
  subst x
  let G : C(I, Plane) := ⟨F ∘ Icc.convexComb a b, F.continuous.comp (Icc.continuous_convexComb a b)⟩
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  have he : G = liftTorusPath basis (F a) ((projectedPlanePath (basis := basis) F).subpath a b) hx' :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, by simp only [G, ContinuousMap.coe_mk, comp_apply, Icc.convexComb_zero]⟩
  rw [← he]
  simp only [G, ContinuousMap.coe_mk, comp_apply, Icc.convexComb_one]

set_option maxHeartbeats 550000 in
private theorem supported_projectedPlaneSubpath {H : Set (Torus basis)} {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hinj : InjOn F {t : I | 0 < t.val ∧ t.val < 1})
    (hH : range (fun t : I => (F t : Torus basis)) ⊆ H)
    {r δ : ℝ} (hπ : ∀ x y : Plane, dist x y < r → edist (x : Torus basis) (y : Torus basis) = edist x y)
    (hδ : ∀ ⦃a b : I⦄, dist a b < δ → dist (F a) (F b) < r)
    {a b : I} (hab : a < b) (hShort : dist a b < δ) :
    SupportedArcPath H ((projectedPlanePath (basis := basis) F).subpath a b) := by
  have hLip : LipschitzWith K ((projectedPlanePath (basis := basis) F).subpath a b) := by
    change LipschitzWith K ((fun x : Plane => (x : Torus basis)) ∘ (F : I → Plane) ∘ Icc.convexComb a b)
    simpa only [one_mul, mul_one] using (lipschitzWith_torusProjection basis).comp
      (hF.comp (lipschitzWith_convexComb_unitInterval hab.le))
  apply SupportedArcPath.arc hLip
  · intro s hs t ht he
    let φ := Icc.convexComb a b
    have hΦ (z : I) : φ z ∈ Icc a b := by
      rw [← uIcc_of_le hab.le, ← Path.range_subpathAux]
      exact mem_range_self z
    have hshort : dist (φ s) (φ t) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      apply (abs_le.mpr ⟨?_, ?_⟩).trans_lt hShort
      · have h := (hΦ s).1
        have h' := (hΦ t).2
        change (a : ℝ) ≤ φ s at h
        change (φ t : ℝ) ≤ b at h'
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ b from hab.le))]
        linarith
      · have h := (hΦ s).2
        have h' := (hΦ t).1
        change (φ s : ℝ) ≤ b at h
        change (a : ℝ) ≤ φ t at h'
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ b from hab.le))]
        linarith
    have heDist := hπ _ _ (hδ hshort)
    change (F (φ s) : Torus basis) = (F (φ t) : Torus basis) at he
    rw [he, edist_self] at heDist
    have hφ : φ s = φ t := hinj (convexComb_mem_inner_of_lt hab hs) (convexComb_mem_inner_of_lt hab ht)
      (edist_eq_zero.mp heDist.symm)
    have hDist := dist_convexComb_unitInterval hab.le s t
    change dist (φ s) (φ t) = _ at hDist
    rw [hφ, dist_self] at hDist
    exact dist_eq_zero.mp ((mul_eq_zero.mp hDist.symm).resolve_left (sub_ne_zero.mpr (show (b : ℝ) ≠ a from ne_of_gt hab)))
  · rintro _ ⟨t, rfl⟩
    exact hH (mem_range_self (Icc.convexComb a b t))

set_option maxHeartbeats 750000 in
/-- The quotient projection is injective on the image of a simple
Lipschitz plane path whose projection lies in an arc-inessential set. -/
theorem injOn_torusProjection_of_arcInessential {H : Set (Torus basis)}
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hinj : InjOn F {t : I | 0 < t.val ∧ t.val < 1})
    (hsupp : range (fun t : I => (F t : Torus basis)) ⊆ H) :
    InjOn (fun p : Plane => (p : Torus basis)) (range F) := by
  obtain ⟨r, hr, hπ⟩ := exists_torusProjection_edist_eq_of_lt basis
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let N := n + 1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hnN : 1 / (N : ℝ) < δ := by simpa only [N, Nat.cast_add, Nat.cast_one] using hn
  let p (j : ℕ) : I := ⟨min ((j : ℝ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hVal (j : ℕ) (hj : j ≤ N) : (p j : ℝ) = (j : ℝ) / N :=
    min_eq_left ((div_le_iff₀ hN).mpr (by simpa only [one_mul] using (show (j : ℝ) ≤ N by exact_mod_cast hj)))
  have hp₀ : p 0 = 0 := by apply Subtype.ext; simp [p]
  have hpN : p N = 1 := by apply Subtype.ext; rw [hVal N le_rfl, div_self hN.ne']; rfl
  have hStep (j : ℕ) (hj : j < N) : dist (p j) (p (j + 1)) = 1 / (N : ℝ) := by
    have hD : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, hVal _ (Nat.succ_le_of_lt hj), hVal _ hj.le,
      ← sub_div, hD, abs_of_pos (one_div_pos.mpr hN)]
  have hOrdered (a b : I) (hab : a < b) (he : (F a : Torus basis) = F b) : F a = F b := by
    let u (j : ℕ) := Icc.convexComb a b (p j)
    have hu₀ : u 0 = a := by simp only [u, hp₀, Icc.convexComb_zero]
    have huN : u N = b := by simp only [u, hpN, Icc.convexComb_one]
    have hu (j : ℕ) (hj : j < N) : u j < u (j + 1) := by
      change ((u j : I) : ℝ) < ((u (j + 1) : I) : ℝ)
      have hpj : (p j : ℝ) < p (j + 1) := by
        rw [hVal _ hj.le, hVal _ (Nat.succ_le_of_lt hj)]
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hN
      have hΔ : 0 < (b : ℝ) - a := sub_pos.mpr (show (a : ℝ) < b from hab)
      simp only [u, Icc.coe_convexComb]
      nlinarith [mul_pos (sub_pos.mpr hpj) hΔ]
    have hShort (j : ℕ) (hj : j < N) : dist (u j) (u (j + 1)) < δ := by
      change dist (Icc.convexComb a b (p j)) (Icc.convexComb a b (p (j + 1))) < δ
      rw [dist_convexComb_unitInterval hab.le, hStep j hj]
      exact (mul_le_of_le_one_left (by positivity : 0 ≤ 1 / (N : ℝ))
        (by linarith [a.property.1, b.property.2])).trans_lt hnN
    let γ := projectedPlanePath (basis := basis) F
    have hChain (j : ℕ) (hj : j ≤ N) : ∃ P : Path (F a : Torus basis) (F (u j) : Torus basis),
        SupportedArcPath H P ∧ liftTorusPath basis (F a) P rfl 1 = F (u j) := by
      induction j with
      | zero =>
        rw [hu₀]
        exact ⟨Path.refl _, .refl (hsupp (mem_range_self a)), liftTorusPath_refl_one basis (F a) rfl⟩
      | succ j ih =>
        obtain ⟨P, hP, hEnd⟩ := ih (Nat.le_of_succ_le hj)
        let Q : Path (F (u j) : Torus basis) (F (u (j + 1)) : Torus basis) := γ.subpath (u j) (u (j + 1))
        have hQ : SupportedArcPath H Q :=
          supported_projectedPlaneSubpath hF hinj hsupp hπ hnear (hu j hj) (hShort j hj)
        refine ⟨P.trans Q, hP.trans hQ, ?_⟩
        rw [liftTorusPath_trans_one basis (F a) P Q rfl]
        exact lift_projectedPlaneSubpath_one F (u j) (u (j + 1)) _ hEnd _
    obtain ⟨P, hP, hP₁⟩ := hChain N le_rfl
    have hCast : (F a : Torus basis) = (F (u N) : Torus basis) := by rw [huN]; exact he
    let Q := P.cast rfl hCast
    have hQ : SupportedArcPath H Q := hP.cast rfl hCast
    have hClose := liftTorusPath_closed_of_supportedArcPath hH hI (F a) Q rfl hQ
    have hLift : liftTorusPath basis (F a) Q rfl = liftTorusPath basis (F a) P rfl :=
      liftTorusPath_cast basis (F a) P rfl rfl hCast
    rw [liftTorusPath_zero, hLift, hP₁, huN] at hClose
    exact hClose
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hOrdered a b hab he
  · rfl
  · exact (hOrdered b a hba he.symm).symm

end MinMax.FlatTorus
