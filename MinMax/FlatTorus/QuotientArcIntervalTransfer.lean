import MinMax.FlatTorus.QuotientRegularArcMass

/-! # Transferring a closed interval of a quotient path -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A quotient arc admits a torus chain given by the measure of a Lipschitz lift. -/
def HasTorusQuotientArcLift : letI := A.torusMulAction
    C(I, TorusOrbit G basis) → TorusAmbientFlatChains basis → Prop := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ z
  exact ∃ (a b : Torus basis) (Γ : Path a b) (x : Plane) (hx : (x : Torus basis) = a) (K : ℝ≥0)
    (hArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx)),
    LipschitzWith K Γ ∧ (∀ t, torusOrbitProjection G basis (Γ t) = γ t) ∧
      z = torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩

/-- A quotient arc has an ambient transfer when some Lipschitz torus lift
has an oriented arc measure whose ambient orbit sum is the given class. -/
def HasAmbientQuotientArcTransfer : letI := A.torusMulAction
    C(I, TorusOrbit G basis) → TorusAmbientFlatChains basis → Prop := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ z
  exact ∃ (a b : Torus basis) (Γ : Path a b) (x : Plane) (hx : (x : Torus basis) = a) (K : ℝ≥0)
    (hArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx)),
    LipschitzWith K Γ ∧ (∀ t, torusOrbitProjection G basis (Γ t) = γ t) ∧
      z = A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩)

/-- A regular arc's ambient transfer is determined by the quotient path. -/
theorem HasAmbientQuotientArcTransfer.unique : letI := A.torusMulAction
    ∀ {γ : C(I, TorusOrbit G basis)} {z w : TorusAmbientFlatChains basis},
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      A.HasAmbientQuotientArcTransfer γ z → A.HasAmbientQuotientArcTransfer γ w → z = w := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ z w hReg hz hw
  obtain ⟨a, b, Γ, x, hx, _, hΓArc, _, hΓ, rfl⟩ := hz
  obtain ⟨c, d, H, y, hy, _, hHArc, hHLip, hH, rfl⟩ := hw
  exact A.orbitAmbientTransfer_eq_of_regularOrbitArcLifts Γ H x y hx hy hHLip hΓArc hHArc
    (fun t => (hΓ t).trans (hH t).symm) (fun t ht => (hH t).symm ▸ hReg t ht)

theorem HasTorusQuotientArcLift.hasAmbientQuotientArcTransfer : letI := A.torusMulAction
    ∀ {γ : C(I, TorusOrbit G basis)} {z : TorusAmbientFlatChains basis},
      A.HasTorusQuotientArcLift γ z →
        A.HasAmbientQuotientArcTransfer γ (A.orbitAmbientTransfer z) := by
  let _ := A.torusMulAction
  rintro γ z ⟨a, b, Γ, x, hx, K, hArc, hLip, hΓ, rfl⟩
  exact ⟨a, b, Γ, x, hx, K, hArc, hLip, hΓ, rfl⟩

/-- The closed subinterval of a real-parametrized quotient arc, rescaled to
the unit interval. -/
def affineRescaleArc : letI := A.torusMulAction
    C(ℝ, TorusOrbit G basis) → ℝ → ℝ → C(I, TorusOrbit G basis) := by
  let _ := A.torusMulAction
  intro f a b
  exact f.comp ⟨fun t => a + t.val * (b - a), by fun_prop⟩

/-- A simple Lipschitz arc with regular interior admits a torus lift whose
relaxed mass is at most the Hausdorff length of the closed piece. -/
theorem exists_torusLift_of_regularInterval : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f : C(ℝ, TorusOrbit G basis)) {K : ℝ≥0} {a b : ℝ},
      a < b → LipschitzWith K f → InjOn f (Ioo a b) →
      (∀ t ∈ Ioo a b, f t ∈ A.regularOrbitLocus) →
      ∃ z : TorusAmbientFlatChains basis,
        A.HasTorusQuotientArcLift (A.affineRescaleArc f a b) z ∧
        HasTorusAmbientMassBound z (μH[1] (f '' Icc a b)).toReal := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro f K a b hab hLip hInj hReg
  let c (t : I) : ℝ := a + t.val * (b - a)
  let γ := A.affineRescaleArc f a b
  have hγ (t : I) : γ t = f (c t) := rfl
  have hd : 0 < b - a := sub_pos.mpr hab
  have hc (t : I) (ht : t ∈ Ioo (0 : I) 1) : c t ∈ Ioo a b := by
    change 0 < (t : ℝ) ∧ (t : ℝ) < 1 at ht
    refine ⟨by dsimp [c]; linarith [mul_pos ht.1 hd], ?_⟩
    dsimp [c]
    linarith [mul_lt_mul_of_pos_right ht.2 hd]
  have hCLip : LipschitzWith (Real.toNNReal (b - a)) c := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hd.le, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [c]
    rw [show a + (s : ℝ) * (b - a) - (a + (t : ℝ) * (b - a)) =
      ((s : ℝ) - (t : ℝ)) * (b - a) by ring, abs_mul, abs_of_pos hd, mul_comm]
  have hγLip : LipschitzWith (K * Real.toNNReal (b - a)) γ := hLip.comp hCLip
  have hCInjective : Injective c := by
    intro t s h
    apply Subtype.ext
    dsimp [c] at h
    exact (mul_left_inj' hd.ne').mp (add_left_cancel h)
  have hγInj : InjOn γ (Ioo (0 : I) 1) :=
    fun s hs t ht he => hCInjective (hInj (hc s hs) (hc t ht) he)
  have hγReg (t : I) (ht : t ∈ Ioo (0 : I) 1) : γ t ∈ A.regularOrbitLocus := hReg (c t) (hc t ht)
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let t₁ : I := ⟨t₀.val, Ioo_subset_Icc_self t₀.property⟩
  obtain ⟨w, hw⟩ := Quotient.mk''_surjective (γ t₁)
  obtain ⟨u, v, Γ, x, hx, hΓLip, _, hΓ, hArc⟩ :=
    A.exists_arcGeneratedMeasure_lift_of_regularOrbitArc γ t₀ w hγLip hγInj hγReg hw
  let z := torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩
  refine ⟨z, ⟨u, v, Γ, x, hx, _, hArc, hΓLip, hΓ, rfl⟩, ?_⟩
  have hMono : Monotone c := by
    intro s t hst
    dsimp [c]
    linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ t from hst) hd.le]
  have hRange : c '' univ = Icc a b := by
    ext r
    constructor
    · rintro ⟨t, _, rfl⟩
      have h₁ : (0 : ℝ) ≤ t := t.property.1
      have h₂ : (t : ℝ) ≤ 1 := t.property.2
      constructor
      · dsimp [c]
        linarith [mul_nonneg h₁ hd.le]
      · dsimp [c]
        linarith [mul_le_mul_of_nonneg_right h₂ hd.le]
    · intro hr
      let t : I := ⟨(r - a) / (b - a), div_nonneg (sub_nonneg.mpr hr.1) hd.le,
        (div_le_one₀ hd).mpr (sub_le_sub_right hr.2 _)⟩
      refine ⟨t, mem_univ t, ?_⟩
      dsimp [c, t]
      rw [div_mul_cancel₀ _ hd.ne']
      ring
  have hLength : eVariationOn γ univ = μH[1] (f '' Icc a b) := by
    change eVariationOn ((f : ℝ → TorusOrbit G basis) ∘ c) univ = _
    rw [eVariationOn.comp_eq_of_monotoneOn _ c (hMono.monotoneOn _), hRange]
    exact (hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hLip hab.le hInj).symm
  rw [← hLength, ← A.eVariationOn_eq_of_regularOrbitArcLift Γ.toContinuousMap γ hΓ hγReg]
  exact hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc x Γ hx hΓLip hArc

/-- Transferring a regular piece bounds its ambient mass by its Hausdorff
length times the covering degree. -/
theorem exists_ambientTransfer_of_regularInterval : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f : C(ℝ, TorusOrbit G basis)) {K : ℝ≥0} {a b : ℝ},
      a < b → LipschitzWith K f → InjOn f (Ioo a b) →
      (∀ t ∈ Ioo a b, f t ∈ A.regularOrbitLocus) →
      ∃ z : TorusAmbientFlatChains basis,
        A.HasAmbientQuotientArcTransfer (A.affineRescaleArc f a b) z ∧
        HasTorusAmbientMassBound z ((Fintype.card G : ℝ) * (μH[1] (f '' Icc a b)).toReal) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f K a b hab hLip hInj hReg
  obtain ⟨z, hLift, hMass⟩ := A.exists_torusLift_of_regularInterval f hab hLip hInj hReg
  exact ⟨A.orbitAmbientTransfer z, hLift.hasAmbientQuotientArcTransfer A,
    A.hasTorusAmbientMassBound_orbitAmbientTransfer z hMass⟩

end MinMax.FlatTorus.AffineTorusAction
