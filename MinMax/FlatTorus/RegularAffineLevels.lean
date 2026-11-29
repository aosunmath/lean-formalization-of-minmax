import MinMax.FlatTorus.AffineCriticalValues
import MinMax.FlatTorus.RegularFourierGraphs

/-!
# Regular affine Fourier levels

An affine Fourier function on the plane need not descend to the torus, but its
value modulo integers does when the linear height has integer lattice
increments.  Its regular level modulo integers is then a compact torus set,
locally a smooth lattice graph and consequently of finite Hausdorff length.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- A linear height has integral monodromy on the lattice. -/
def IsLatticeIntegral (basis : LatticeBasis) (ℓ : Plane →L[ℝ] ℝ) : Prop :=
  ∀ z : lattice basis, ∃ n : ℤ, (n : ℝ) = ℓ (z : Plane)

/-- The value modulo integers of a lattice-integral linear height. -/
noncomputable def latticeHeightPhase (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) :
    Torus basis →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (lattice basis).toAddSubgroup
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      ℓ.toLinearMap.toAddMonoidHom) (by
        intro z hz
        rcases hℓ ⟨z, hz⟩ with ⟨n, hn⟩
        change ((ℓ z : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨n, by simpa using hn⟩)

@[simp] theorem latticeHeightPhase_coe (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) (p : Plane) :
    latticeHeightPhase ℓ hℓ (p : Torus basis) = (ℓ p : AddCircle (1 : ℝ)) :=
  rfl

theorem continuous_latticeHeightPhase (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) : Continuous (latticeHeightPhase ℓ hℓ) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp ℓ.continuous

/-- The affine Fourier value modulo integers, which is well-defined on the torus. -/
noncomputable def affineFourierPhase (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (x : Torus basis) :
    AddCircle (1 : ℝ) :=
  (f.val x : AddCircle (1 : ℝ)) + latticeHeightPhase ℓ hℓ x

@[simp] theorem affineFourierPhase_coe (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (p : Plane) :
    affineFourierPhase f ℓ hℓ (p : Torus basis) =
      (f.val (p : Torus basis) + ℓ p : AddCircle (1 : ℝ)) := by
  rfl

theorem continuous_affineFourierPhase (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) :
    Continuous (affineFourierPhase f ℓ hℓ) :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp f.val.continuous).add
    (continuous_latticeHeightPhase ℓ hℓ)

/-- The torus level of an affine Fourier function, interpreted modulo integer
translates of the planar value. -/
noncomputable def affineFourierLevel (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) :
    Set (Torus basis) :=
  {x | affineFourierPhase f ℓ hℓ x = (s : AddCircle (1 : ℝ))}

/-- A phase is regular when every planar point on any integer translate of its
affine level has nonzero differential. -/
def IsRegularAffineFourierPhase (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (s : ℝ) : Prop :=
  ∀ (n : ℤ) (p : Plane), f.val (p : Torus basis) + ℓ p = s + n →
    fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p ≠ 0

/-- The torus level condition is exactly the existence of an integer translate
for any chosen planar lift. -/
theorem mem_affineFourierLevel_coe_iff (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) (p : Plane) :
    (p : Torus basis) ∈ affineFourierLevel f ℓ hℓ s ↔
      ∃ n : ℤ, f.val (p : Torus basis) + ℓ p = s + n := by
  change (f.val (p : Torus basis) + ℓ p : AddCircle (1 : ℝ)) =
    (s : AddCircle (1 : ℝ)) ↔ _
  rw [← sub_eq_zero]
  change ((f.val (p : Torus basis) + ℓ p - s : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    norm_num at hn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    norm_num
    linarith

theorem isClosed_affineFourierLevel (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) :
    IsClosed (affineFourierLevel f ℓ hℓ s) := by
  exact isClosed_eq (continuous_affineFourierPhase f ℓ hℓ)
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_const)

theorem isCompact_affineFourierLevel (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) :
    IsCompact (affineFourierLevel f ℓ hℓ s) :=
  (isClosed_affineFourierLevel f ℓ hℓ s).isCompact

/-- All phases outside a countable set are regular affine Fourier phases. -/
theorem LatticePolygon.exists_countable_avoiding_regularAffineFourierPhases
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ s ∉ bad, IsRegularAffineFourierPhase f ℓ s := by
  obtain ⟨bad, hbad, hreg⟩ := P.exists_countable_avoiding_affineCriticalPhases f ℓ
  exact ⟨bad, hbad, hreg⟩

/-- Every point on a regular affine level is locally a smooth graph in one of
the two orders of the lattice axes. -/
theorem exists_affineFourierLevel_latticeGraph (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    {x : Torus basis} (hx : x ∈ affineFourierLevel f ℓ hℓ s)
    (hreg : IsRegularAffineFourierPhase f ℓ s) :
    ∃ (sw : Bool) (c d a : ℝ) (g : ℝ → ℝ),
      ContDiffAt ℝ 2 g a ∧ (a, g a) ∈ openLatticeCell c d ∧
      realLatticeCoordinates basis (latticeAxisOrder sw (a, g a)) = x ∧
      ∀ᶠ z in 𝓝 (a, g a),
        realLatticeCoordinates basis (latticeAxisOrder sw z) ∈
          affineFourierLevel f ℓ hℓ s ↔ z.2 = g z.1 := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x
  have hyLevel : (y : Torus basis) ∈ affineFourierLevel f ℓ hℓ s := by
    rwa [hy]
  obtain ⟨n, hyn⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s y).mp hyLevel
  let p : ℝ × ℝ := (basis.repr y 0, basis.repr y 1)
  let L := latticePlaneLift basis false
  have hp : L p = y := by
    change (basis.repr y 0 • basis 0 + basis.repr y 1 • basis 1 : Plane) = y
    rw [← Fin.sum_univ_two (fun i => basis.repr y i • basis i)]
    exact basis.sum_repr y
  let Q := realLatticeCoordinates basis
  have hQ (z : ℝ × ℝ) : Q z = (L z : Torus basis) :=
    (latticePlaneLift_coe basis false z).symm
  have hpx : Q p = x := by rw [hQ, hp, hy]
  let F : Plane → ℝ := fun q => f.val (q : Torus basis) + ℓ q
  let H : ℝ × ℝ → ℝ := F ∘ L
  have hF : ContDiff ℝ 2 F :=
    (P.contDiff_continuousRealFourierSpace_order f).add ℓ.contDiff
  have hH : ContDiff ℝ 2 H := hF.comp L.contDiff
  have hDeriv : fderiv ℝ H p = (fderiv ℝ F y).comp L := by
    have hc := ((hF.differentiable (by norm_num) (L p)).hasFDerivAt.comp p L.hasFDerivAt)
    have he : F ∘ L = H := rfl
    rw [he, hp] at hc
    exact hc.fderiv
  have hNonzero : fderiv ℝ H p (1, 0) ≠ 0 ∨ fderiv ℝ H p (0, 1) ≠ 0 := by
    rw [hDeriv]
    simp only [ContinuousLinearMap.comp_apply]
    have h0 : L (1, 0) = basis 0 := by simp [L, latticePlaneLift]
    have h1 : L (0, 1) = basis 1 := by simp [L, latticePlaneLift]
    rw [h0, h1]
    by_contra! h
    apply hreg n y hyn
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun (basis.ext fun i => by
      fin_cases i
      · exact h.1
      · exact h.2) v
  have hValue : H p = s + n := by
    change F (L p) = s + n
    rw [hp]
    exact hyn
  have hClose : ∀ᶠ z in 𝓝 p, H z ∈ Metric.ball (H p) 1 :=
    hH.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  have hLevelNear : ∀ᶠ z in 𝓝 p,
      Q z ∈ affineFourierLevel f ℓ hℓ s ↔ H z = H p := by
    filter_upwards [hClose] with z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    constructor
    · intro hLevel
      have hLevel' : (L z : Torus basis) ∈ affineFourierLevel f ℓ hℓ s := by
        rwa [← hQ z]
      obtain ⟨m, hm⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s (L z)).mp hLevel'
      have hm' : H z = s + m := hm
      have hmn_lt : (m : ℝ) < (n : ℝ) + 1 := by linarith [hz.2]
      have hnm_lt : (n : ℝ) < (m : ℝ) + 1 := by linarith [hz.1]
      have hmn_lt' : m < n + 1 := by exact_mod_cast hmn_lt
      have hnm_lt' : n < m + 1 := by exact_mod_cast hnm_lt
      have hmn : m = n := by omega
      rw [hm', hValue, hmn]
    · intro heq
      have hLevel' : (L z : Torus basis) ∈ affineFourierLevel f ℓ hℓ s :=
        (mem_affineFourierLevel_coe_iff f ℓ hℓ s (L z)).mpr ⟨n, heq.trans hValue⟩
      rwa [hQ z]
  rcases exists_graph_of_regularEquation hH.contDiffAt (by norm_num) hNonzero with h | h
  · obtain ⟨g, hg, hg₀, hnear⟩ := h
    refine ⟨false, p.1 - 1 / 2, p.2 - 1 / 2, p.1, g, hg, ?_, ?_, ?_⟩
    · rw [hg₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hg₀]
      exact hpx
    · rw [hg₀]
      filter_upwards [hnear, hLevelNear] with z hz hLevel
      simpa only [Q, latticeAxisOrder, Homeomorph.refl_apply, id_eq] using hLevel.trans hz
  · obtain ⟨g, hg, hg₀, hnear⟩ := h
    refine ⟨true, p.2 - 1 / 2, p.1 - 1 / 2, p.2, g, hg, ?_, ?_, ?_⟩
    · rw [hg₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hg₀]
      exact hpx
    · rw [hg₀]
      have ht : Tendsto Prod.swap (𝓝 p.swap) (𝓝 p) := continuous_swap.continuousAt
      filter_upwards [ht.eventually hnear, ht.eventually hLevelNear] with z hz hLevel
      change Q z.swap ∈ affineFourierLevel f ℓ hℓ s ↔ z.2 = g z.1
      simpa only [Prod.fst_swap, Prod.snd_swap] using hLevel.trans hz

private theorem finite_length_affineFourierLevel_near
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ} {x : Torus basis}
    (hx : x ∈ affineFourierLevel f ℓ hℓ s)
    (hreg : IsRegularAffineFourierPhase f ℓ s) :
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧
      (μH[1] : Measure (Torus basis)) (affineFourierLevel f ℓ hℓ s ∩ U) < ⊤ := by
  obtain ⟨sw, _, _, a, g, hg, _, hxg, hGraph⟩ :=
    exists_affineFourierLevel_latticeGraph f ℓ hℓ hx hreg
  exact finite_hausdorffMeasure_near_of_latticeGraph
    (affineFourierLevel f ℓ hℓ s) sw a g hg hxg hGraph

/-- A regular affine Fourier level has finite one-dimensional Hausdorff measure. -/
theorem measure_hausdorff_regularAffineFourierLevel_lt_top
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hreg : IsRegularAffineFourierPhase f ℓ s) :
    (μH[1] : Measure (Torus basis)) (affineFourierLevel f ℓ hℓ s) < ⊤ := by
  let H := affineFourierLevel f ℓ hℓ s
  have hK : IsCompact H := isCompact_affineFourierLevel f ℓ hℓ s
  have hLocal (x : H) := finite_length_affineFourierLevel_near f ℓ hℓ x.property hreg
  choose U hOpen hx hfin using hLocal
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hOpen
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩)
  have hCover : H ⊆ ⋃ x ∈ S, H ∩ U x := by
    intro x hx'
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hS hx')
    obtain ⟨hy', hU⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy', hx', hU⟩⟩
  exact (measure_mono hCover).trans_lt
    ((measure_biUnion_finset_le S (fun x => H ∩ U x)).trans_lt
      (ENNReal.sum_lt_top.mpr (fun x _ => hfin x)))

end MinMax.FlatTorus
