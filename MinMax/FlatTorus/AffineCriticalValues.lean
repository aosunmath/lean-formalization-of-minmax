import MinMax.FlatTorus.FourierCriticalValues

/-!
# Critical values of affine Fourier functions

Adding a continuous linear height to the planar lift of a real Fourier
polynomial preserves countability of the critical values.  The critical set is
the lift of the zero set of a real Fourier polynomial obtained by adding the
constant coordinate derivatives of the height.
-/

namespace MinMax.FlatTorus

open Filter Function Metric Set Topology

variable {basis : LatticeBasis}

private instance : Countable (lattice basis) :=
  (basis.restrictScalars ℤ).repr.injective.countable

private theorem critical_of_zero_coordinateDerivatives (L : Plane →L[ℝ] ℝ)
    (h₀ : L (coordinateVector 0) = 0) (h₁ : L (coordinateVector 1) = 0) : L = 0 := by
  ext v
  change L v = 0
  rw [oneForm_apply_eq_coordinate_sum, h₀, h₁]
  ring

private theorem latticePlaneLift_surjective (basis : LatticeBasis) (swapAxes : Bool) :
    Function.Surjective (latticePlaneLift basis swapAxes) := by
  intro p
  cases swapAxes
  · refine ⟨(basis.repr p 0, basis.repr p 1), ?_⟩
    change basis.repr p 0 • basis 0 + basis.repr p 1 • basis 1 = p
    rw [← Fin.sum_univ_two (fun i => basis.repr p i • basis i)]
    exact basis.sum_repr p
  · refine ⟨(basis.repr p 1, basis.repr p 0), ?_⟩
    change basis.repr p 1 • basis 1 + basis.repr p 0 • basis 0 = p
    rw [add_comm, ← Fin.sum_univ_two (fun i => basis.repr p i • basis i)]
    exact basis.sum_repr p

set_option maxHeartbeats 1250000 in
private theorem local_const_of_affineCriticalGraph
    (F : Plane → ℝ) (G : C(Torus basis, ℝ)) (hF : ContDiff ℝ 1 F)
    (hCrit : ∀ p : Plane, G (p : Torus basis) = 0 ↔ fderiv ℝ F p = 0)
    (p : Plane) (swapAxes : Bool) (s : ℝ) (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g s)
    (hPoint : realLatticeCoordinates basis (latticeAxisOrder swapAxes (s, g s)) =
      (p : Torus basis))
    (hNear : ∀ᶠ z in nhds (s, g s),
      G (realLatticeCoordinates basis (latticeAxisOrder swapAxes z)) = 0 ↔ z.2 = g z.1) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, G (y : Torus basis) = 0 → F y = F p := by
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  let D := latticePlaneLift basis swapAxes
  let δ := p - D (s, g s)
  let T (z : ℝ × ℝ) := δ + D z
  let γ (t : ℝ) := T (t, g t)
  let H (t : ℝ) := F (γ t)
  have hδ : (δ : Torus basis) = 0 := by
    change (p : Torus basis) - (D (s, g s) : Torus basis) = 0
    rw [latticePlaneLift_coe, hPoint, sub_self]
  have hT (z : ℝ × ℝ) : (T z : Torus basis) = q z := by
    change (δ : Torus basis) + (D z : Torus basis) = q z
    rw [hδ, zero_add, latticePlaneLift_coe]
    rfl
  have hTp : T (s, g s) = p := by
    dsimp [T, δ]
    abel
  have hH₀ : H s = F p := congrArg F hTp
  have hLocalGraph : ∀ᶠ z in nhds (s, g s), G (q z) = 0 ↔ z.2 = g z.1 := hNear
  obtain ⟨O, hO, hOpen, hIn⟩ := _root_.mem_nhds_iff.mp hLocalGraph
  have hC : ContinuousAt (fun t => (t, g t)) s := continuousAt_id.prodMk hg.continuousAt
  have hΓ : ∀ᶠ t in nhds s, (t, g t) ∈ O := hC.eventually (hOpen.mem_nhds hIn)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hΓ.and (hg.eventually (by norm_num)))
  let I := Metric.ball s ε
  have htDeriv (t : ℝ) (ht : t ∈ I) : HasDerivAt H 0 t := by
    have hData := hBall ht
    have hgD : DifferentiableAt ℝ g t := hData.2.differentiableAt (by norm_num)
    have hγD : DifferentiableAt ℝ γ t := by
      change DifferentiableAt ℝ (fun u => δ + D (u, g u)) t
      exact (differentiableAt_const_add_iff δ).mpr
        (D.differentiableAt.comp t (differentiableAt_id.prodMk hgD))
    have hZ : G (γ t : Torus basis) = 0 := by
      rw [hT]
      exact (hO hData.1).mpr rfl
    have hDeriv : fderiv ℝ F (γ t) = 0 := (hCrit (γ t)).mp hZ
    have hFd := (hF.differentiable one_ne_zero (γ t)).hasFDerivAt
    rw [hDeriv] at hFd
    have h := hFd.comp_hasDerivAt t hγD.hasDerivAt
    change HasDerivAt H ((0 : Plane →L[ℝ] ℝ) (deriv γ t)) t at h
    rw [zero_apply] at h
    exact h
  have hConst (t : ℝ) (ht : t ∈ I) : H t = H s :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
      (fun a ha => (htDeriv a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (htDeriv a ha).deriv) ht (Metric.mem_ball_self hε)
  have hOpenT : IsOpenMap T := by
    change IsOpenMap ((Homeomorph.addLeft δ) ∘ D)
    exact (Homeomorph.addLeft δ).isOpenMap.comp
      (D.isOpenMap (latticePlaneLift_surjective basis swapAxes))
  refine ⟨T '' (O ∩ Prod.fst ⁻¹' I),
    hOpenT _ (hOpen.inter (Metric.isOpen_ball.preimage continuous_fst)),
    ⟨(s, g s), ⟨hIn, Metric.mem_ball_self hε⟩, hTp⟩, ?_⟩
  rintro y ⟨z, hz, rfl⟩ hG
  have he : z.2 = g z.1 := (hO hz.1).mp (by rwa [← hT])
  have hZ' : T z = γ z.1 := congrArg T (Prod.ext rfl he)
  exact (congrArg F hZ').trans ((hConst z.1 hz.2).trans hH₀)

private theorem countable_torusFiber (x : Torus basis) :
    {p : Plane | (p : Torus basis) = x}.Countable := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have heq : {p : Plane | (p : Torus basis) = (y : Torus basis)} =
      (fun z : lattice basis => y + (z : Plane)) '' Set.univ := by
    ext p
    constructor
    · intro hp
      let z : lattice basis :=
        ⟨p - y, QuotientAddGroup.eq_iff_sub_mem.mp hp⟩
      refine ⟨z, Set.mem_univ z, ?_⟩
      change y + (p - y) = p
      abel
    · rintro ⟨z, -, rfl⟩
      change ((y + (z : Plane) : Plane) : Torus basis) = (y : Torus basis)
      rw [QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff (z : Plane)).mpr z.property, add_zero]
  rw [heq]
  exact Set.to_countable Set.univ |>.image _

set_option maxHeartbeats 1600000 in
/-- The planar lift of a real Fourier polynomial plus a continuous linear height
has countably many critical values. -/
theorem LatticePolygon.countable_affineCriticalValues (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ) :
    ((fun p : Plane => f.val (p : Torus basis) + ℓ p) ''
      {p : Plane | fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p = 0}).Countable := by
  classical
  let F (p : Plane) := f.val (p : Torus basis) + ℓ p
  let d (i : Fin 2) := P.fourierDirectionalDerivative f (coordinateVector i)
  let a (i : Fin 2) : C(Torus basis, ℝ) :=
    (d i).val + algebraMap ℝ C(Torus basis, ℝ) (ℓ (coordinateVector i))
  let G := (a 0) ^ 2 + (a 1) ^ 2
  have ha (i : Fin 2) : a i ∈ realFourierPolynomialAlgebra basis :=
    (realFourierPolynomialAlgebra basis).add_mem
      (P.mem_realFourierPolynomialAlgebra (d i))
      ((realFourierPolynomialAlgebra basis).algebraMap_mem (ℓ (coordinateVector i)))
  have hG : G ∈ realFourierPolynomialAlgebra basis :=
    (realFourierPolynomialAlgebra basis).add_mem
      ((realFourierPolynomialAlgebra basis).pow_mem (ha 0) _)
      ((realFourierPolynomialAlgebra basis).pow_mem (ha 1) _)
  have hf := P.contDiff_continuousRealFourierSpace f
  have hF : ContDiff ℝ 1 F := hf.add ℓ.contDiff
  have hFderiv (p : Plane) :
      fderiv ℝ F p = fderiv ℝ (fun q : Plane => f.val (q : Torus basis)) p + ℓ := by
    exact ((hf.differentiable one_ne_zero p).hasFDerivAt.add ℓ.hasFDerivAt).fderiv
  have hCrit (p : Plane) : G (p : Torus basis) = 0 ↔ fderiv ℝ F p = 0 := by
    change (testDerivative f.val (p : Torus basis) (coordinateVector 0) +
        ℓ (coordinateVector 0)) ^ 2 +
      (testDerivative f.val (p : Torus basis) (coordinateVector 1) +
        ℓ (coordinateVector 1)) ^ 2 = 0 ↔ _
    constructor
    · intro h
      rw [hFderiv]
      apply critical_of_zero_coordinateDerivatives
      · rw [add_apply, ← testDerivative_coe]
        nlinarith only [h,
          sq_nonneg (testDerivative f.val (p : Torus basis) (coordinateVector 0) +
            ℓ (coordinateVector 0)),
          sq_nonneg (testDerivative f.val (p : Torus basis) (coordinateVector 1) +
            ℓ (coordinateVector 1))]
      · rw [add_apply, ← testDerivative_coe]
        nlinarith only [h,
          sq_nonneg (testDerivative f.val (p : Torus basis) (coordinateVector 0) +
            ℓ (coordinateVector 0)),
          sq_nonneg (testDerivative f.val (p : Torus basis) (coordinateVector 1) +
            ℓ (coordinateVector 1))]
    · intro h
      have h₀ := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateVector 0)) h
      have h₁ := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateVector 1)) h
      rw [hFderiv, add_apply, ← testDerivative_coe, zero_apply] at h₀ h₁
      rw [h₀, h₁]
      norm_num
  obtain ⟨Q, hQ⟩ := exists_latticePolygon_of_realFourierPolynomial hG
  let H : Q.continuousRealFourierSpace := ⟨G, hQ⟩
  by_cases h0 : H = 0
  · have hZero (p : Plane) : fderiv ℝ F p = 0 := (hCrit p).mp (by
      have h := congrArg (fun b : Q.continuousRealFourierSpace => b.val (p : Torus basis)) h0
      exact h)
    have hConst (p : Plane) : F p = F 0 :=
      is_const_of_fderiv_eq_zero (hF.differentiable one_ne_zero) hZero p 0
    refine Set.Countable.mono ?_ (countable_singleton (F 0))
    rintro _ ⟨p, _, rfl⟩
    exact hConst p
  obtain ⟨bad, hBad, _, hGraph⟩ := Q.fourierRealNodal_localGraphs_realLatticeCoordinates H h0
  let S := {p : Plane | G (p : Torus basis) = 0 ∧ (p : Torus basis) ∉ bad}
  have hLocal (p : S) : ∃ U : Set Plane, IsOpen U ∧ p.val ∈ U ∧
      ∀ y ∈ U, G (y : Torus basis) = 0 → F y = F p.val := by
    obtain ⟨s, _, _, u, g, hg, _, hp, hNear⟩ :=
      hGraph (p.val : Torus basis) p.property.2 p.property.1
    exact local_const_of_affineCriticalGraph F G hF hCrit p.val s u g hg hp hNear
  choose U hOpen hMem hVal using hLocal
  have hCover : S ⊆ ⋃ p : S, U p :=
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hMem ⟨p, hp⟩⟩
  obtain ⟨J, hJ, hSub⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hOpen hCover
  have hImage : (F '' S).Countable := Set.Countable.mono (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hSub hp)
    exact ⟨i, hi, (hVal i p hpi hp.1).symm⟩) (hJ.image (fun p : S => F p.val))
  have hBadPlane : {p : Plane | (p : Torus basis) ∈ bad}.Countable := by
    refine Set.Countable.mono ?_
      ((hBad.countable.biUnion_iff).mpr (fun x hx => countable_torusFiber x))
    intro p hp
    exact mem_iUnion.mpr ⟨(p : Torus basis), mem_iUnion.mpr ⟨hp, rfl⟩⟩
  refine Set.Countable.mono ?_ (hImage.union (hBadPlane.image F))
  rintro _ ⟨p, hp, rfl⟩
  by_cases hb : (p : Torus basis) ∈ bad
  · exact Or.inr (mem_image_of_mem F hb)
  · exact Or.inl (mem_image_of_mem F ⟨(hCrit p).mpr hp, hb⟩)

/-- Allowing an arbitrary integer translate of the critical value still leaves
only countably many bad real phases. -/
theorem LatticePolygon.countable_affineCriticalPhases (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ) :
    {s : ℝ | ∃ (n : ℤ) (p : Plane),
      fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p = 0 ∧
      f.val (p : Torus basis) + ℓ p = s + n}.Countable := by
  let F (p : Plane) := f.val (p : Torus basis) + ℓ p
  let C := F '' {p : Plane | fderiv ℝ F p = 0}
  have hC : C.Countable := P.countable_affineCriticalValues f ℓ
  refine Set.Countable.mono ?_ (Set.countable_iUnion (fun n : ℤ => hC.image (fun t : ℝ => t - n)))
  rintro s ⟨n, p, hp, hps⟩
  refine mem_iUnion.mpr ⟨n, F p, ⟨p, hp, rfl⟩, ?_⟩
  dsimp [F] at hps ⊢
  linarith

/-- Outside one countable set of phases, no integer translate of an affine
Fourier level contains a critical point. -/
theorem LatticePolygon.exists_countable_avoiding_affineCriticalPhases
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ s ∉ bad, ∀ (n : ℤ) (p : Plane),
      f.val (p : Torus basis) + ℓ p = s + n →
      fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p ≠ 0 := by
  let bad := {s : ℝ | ∃ (n : ℤ) (p : Plane),
    fderiv ℝ (fun q : Plane => f.val (q : Torus basis) + ℓ q) p = 0 ∧
    f.val (p : Torus basis) + ℓ p = s + n}
  refine ⟨bad, P.countable_affineCriticalPhases f ℓ, ?_⟩
  intro s hs n p hp hcrit
  exact hs ⟨n, p, hcrit, hp⟩

end MinMax.FlatTorus
