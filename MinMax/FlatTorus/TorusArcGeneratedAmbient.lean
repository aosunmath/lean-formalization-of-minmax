import MinMax.FlatTorus.TorusAmbientArcLimit

/-! # Canonical ambient classes for finite arc-generated vector measures -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped NNReal

variable {basis : LatticeBasis}

/-- An ambient class represents an oriented measure when polygonal
approximants converge to the class with integer filling errors tending to zero. -/
def HasTorusAmbientArcApproximation (U : VectorMeasure (Torus basis) Plane) (y : TorusAmbientFlatChains basis) : Prop :=
  letI := torusAmbientPolyhedralFlatGroup basis
  ∃ (P : ℕ → torusPolyhedralOneChains basis) (u : ℕ → Lp ℝ 1 (latticeArea basis)),
    Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (P n) : TorusAmbientFlatChains basis)) atTop (𝓝 y) ∧
    Tendsto u atTop (𝓝 0) ∧
    (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u n q = k) ∧
    ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (u n) =
      vectorMeasureOneFormEval U ω.val - vectorMeasureOneFormEval (P n).val ω.val

/-- The resulting mod-two flat class depends only on the oriented vector
measure. -/
theorem HasTorusAmbientArcApproximation.unique {U : VectorMeasure (Torus basis) Plane}
    {y z : TorusAmbientFlatChains basis} (hy : HasTorusAmbientArcApproximation U y)
    (hz : HasTorusAmbientArcApproximation U z) : y = z := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨P, u, hP, hu, hIntU, hPU⟩ := hy
  obtain ⟨Q, v, hQ, hv, hIntV, hQV⟩ := hz
  have hD (n : ℕ) := dist_polyhedral_approximation_le U (P n) (Q n) (u n) (v n)
    (hIntU n) (hIntV n) (hPU n) (hQV n)
  have hZero : Tendsto (fun n => ‖u n‖ + ‖v n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hu.norm.add hv.norm
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' (hP.dist hQ) hZero hD)

theorem hasTorusAmbientArcApproximation_polyhedral (P : torusPolyhedralOneChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientArcApproximation P.val (torusPolyhedralOneChainModTwo basis P) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  refine ⟨fun _ => P, fun _ => 0, tendsto_const_nhds, tendsto_const_nhds, fun _ => ?_, fun _ ω => ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with q hq
    exact ⟨0, by simpa only [Pi.zero_apply, Int.cast_zero] using hq⟩
  · rw [map_zero, sub_self]

theorem HasTorusAmbientArcApproximation.add {U V : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] {y z : TorusAmbientFlatChains basis}
    (hU : HasTorusAmbientArcApproximation U y) (hV : HasTorusAmbientArcApproximation V z) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientArcApproximation (U + V) (y + z) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨P, u, hP, hu, hIntU, hPU⟩ := hU
  obtain ⟨Q, v, hQ, hv, hIntV, hQV⟩ := hV
  refine ⟨fun n => P n + Q n, fun n => u n + v n, ?_, ?_, fun n => ae_integerDensity_add (hIntU n) (hIntV n), ?_⟩
  · simpa only [map_add, Completion.coe_add] using hP.add hQ
  · simpa only [add_zero] using hu.add hv
  · intro n ω
    change areaDensityBoundary ω.val ω.property (u n + v n) = vectorMeasureOneFormEval (U + V) ω.val -
      vectorMeasureOneFormEval ((P n).val + (Q n).val) ω.val
    rw [map_add, hPU n ω, hQV n ω, vectorMeasureOneFormEval_add U V ω.val.continuous.measurable ω.val.norm_coe_le_norm,
      vectorMeasureOneFormEval_add (P n).val (Q n).val ω.val.continuous.measurable ω.val.norm_coe_le_norm]
    ring

theorem HasTorusAmbientArcApproximation.neg {U : VectorMeasure (Torus basis) Plane}
    {y : TorusAmbientFlatChains basis} (hU : HasTorusAmbientArcApproximation U y) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientArcApproximation (-U) (-y) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨P, u, hP, hu, hInt, hPU⟩ := hU
  refine ⟨fun n => -P n, fun n => -u n, ?_, ?_, fun n => ?_, fun n ω => ?_⟩
  · simpa only [map_neg, Completion.coe_neg] using hP.neg
  · simpa only [neg_zero] using hu.neg
  · filter_upwards [hInt n, Lp.coeFn_neg (u n)] with q ⟨k, hk⟩ hq
    exact ⟨-k, by rw [hq, Pi.neg_apply, hk, Int.cast_neg]⟩
  · change areaDensityBoundary ω.val ω.property (-u n) = vectorMeasureOneFormEval (-U) ω.val -
      vectorMeasureOneFormEval (-(P n).val) ω.val
    rw [map_neg, hPU n ω, vectorMeasureOneFormEval_neg, vectorMeasureOneFormEval_neg, neg_sub]
    ring

/-- A finite combination of oriented Lipschitz arcs has finite variation. -/
theorem ArcGeneratedMeasure.isFiniteMeasure_variation {H : Set (Torus basis)}
    {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U) : IsFiniteMeasure U.variation := by
  induction hU with
  | zero =>
    rw [VectorMeasure.variation_zero]
    infer_instance
  | @arc x a b γ hx K hγ hi _ =>
    rw [variation_torusPathVectorMeasure_eq_map_speed x γ hx hγ hi, restrict_Ioo_eq_restrict_Ioc]
    let _ := isFiniteMeasure_withDensity
      (integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)).2.ne
    exact Measure.isFiniteMeasure_map _ _
  | add hA hB ihA ihB =>
    let _ := ihA
    let _ := ihB
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  | neg hA ih =>
    rwa [VectorMeasure.variation_neg]

/-- A finite combination of oriented Lipschitz arcs determines a unique
ambient flat class, regardless of its decomposition into arcs. -/
theorem ArcGeneratedMeasure.existsUnique_ambientArcApproximation {H : Set (Torus basis)}
    {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U) :
    ∃! y : TorusAmbientFlatChains basis, HasTorusAmbientArcApproximation U y := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hExist : ∃ y : TorusAmbientFlatChains basis, HasTorusAmbientArcApproximation U y := by
    induction hU with
    | zero => exact ⟨_, hasTorusAmbientArcApproximation_polyhedral (0 : torusPolyhedralOneChains basis)⟩
    | @arc x a b γ hx K hγ _ _ =>
      obtain ⟨y, hy, _⟩ := exists_torusDyadicArcChain_ambientLimit x γ hx hγ
      choose u hInt hBound hTrace using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
      exact ⟨y, torusDyadicArcChain x γ hx, u, hy,
        squeeze_zero_norm hBound (tendsto_dyadicArcFillingBound_zero K), hInt, hTrace⟩
    | add hA hB ihA ihB =>
      let _ := hA.isFiniteMeasure_variation
      let _ := hB.isFiniteMeasure_variation
      obtain ⟨y, hy⟩ := ihA
      obtain ⟨z, hz⟩ := ihB
      exact ⟨y + z, hy.add hz⟩
    | neg hA ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨-y, hy.neg⟩
  obtain ⟨y, hy⟩ := hExist
  exact ⟨y, hy, fun z hz => hz.unique hy⟩

/-- The additive group of finite combinations of oriented Lipschitz arcs. -/
def torusArcGeneratedOneChains (basis : LatticeBasis) : AddSubgroup (VectorMeasure (Torus basis) Plane) where
  carrier := {U | ArcGeneratedMeasure Set.univ U}
  zero_mem' := ArcGeneratedMeasure.zero
  add_mem' hU hV := ArcGeneratedMeasure.add hU hV
  neg_mem' hU := ArcGeneratedMeasure.neg hU

private noncomputable def ambientArcClass (U : torusArcGeneratedOneChains basis) : TorusAmbientFlatChains basis :=
  U.property.existsUnique_ambientArcApproximation.exists.choose

private theorem ambientArcClass_spec (U : torusArcGeneratedOneChains basis) :
    HasTorusAmbientArcApproximation U.val (ambientArcClass U) :=
  U.property.existsUnique_ambientArcApproximation.exists.choose_spec

/-- Passage to the ambient flat completion is additive on finite arc chains. -/
noncomputable def torusArcGeneratedInAmbientCompletion (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusArcGeneratedOneChains basis →+ TorusAmbientFlatChains basis := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  refine ⟨⟨ambientArcClass, ?_⟩, ?_⟩
  · have h := hasTorusAmbientArcApproximation_polyhedral (0 : torusPolyhedralOneChains basis)
    rw [map_zero, Completion.coe_zero] at h
    exact (ambientArcClass_spec (0 : torusArcGeneratedOneChains basis)).unique h
  · intro U V
    let _ := U.property.isFiniteMeasure_variation
    let _ := V.property.isFiniteMeasure_variation
    exact (ambientArcClass_spec (U + V)).unique ((ambientArcClass_spec U).add (ambientArcClass_spec V))

theorem hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion
    (U : torusArcGeneratedOneChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientArcApproximation U.val (torusArcGeneratedInAmbientCompletion basis U) :=
  ambientArcClass_spec U

/-- The map from arc chains agrees with the metric completion map on
polyhedral chains. -/
theorem torusArcGeneratedInAmbientCompletion_polyhedral (P : torusPolyhedralOneChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusArcGeneratedInAmbientCompletion basis ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩ =
      (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) :=
  (ambientArcClass_spec ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩).unique
    (hasTorusAmbientArcApproximation_polyhedral P)

/-- Every element of the ambient mod-two torus completion has order dividing two. -/
theorem torusAmbientFlatChains_add_self (y : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    y + y = 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  refine Completion.induction_on y (isClosed_eq (continuous_id.add continuous_id) continuous_const) ?_
  intro v
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective v
  let F := torusPolyhedralOneChainModTwo basis
  change (F P : TorusAmbientFlatChains basis) + (F P : TorusAmbientFlatChains basis) = 0
  rw [← Completion.coe_add, ← Completion.coe_zero]
  apply congrArg (fun q : TorusPolyhedralOneChainsModTwo basis => (q : TorusAmbientFlatChains basis))
  rw [← F.map_add, ← F.map_zero]
  exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨P, sub_zero _⟩

/-- The subgroup of twice a finite arc chain. -/
noncomputable def evenTorusArcGeneratedOneChains (basis : LatticeBasis) : AddSubgroup (torusArcGeneratedOneChains basis) :=
  (nsmulAddMonoidHom (2 : ℕ) : torusArcGeneratedOneChains basis →+ torusArcGeneratedOneChains basis).range

/-- The canonical map from finite geometric arc chains with coefficients
modulo two to the ambient torus flat completion. -/
noncomputable def torusArcGeneratedModTwoInAmbientCompletion (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    (torusArcGeneratedOneChains basis ⧸ evenTorusArcGeneratedOneChains basis) →+ TorusAmbientFlatChains basis := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let F := torusArcGeneratedInAmbientCompletion basis
  refine QuotientAddGroup.lift _ F ?_
  intro U hU
  obtain ⟨V, hV⟩ : ∃ V : torusArcGeneratedOneChains basis, (2 : ℕ) • V = U := hU
  change F U = 0
  rw [← hV, two_nsmul, map_add, torusAmbientFlatChains_add_self]

end MinMax.FlatTorus
