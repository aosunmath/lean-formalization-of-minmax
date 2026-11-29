import MinMax.FlatTorus.SupportedArcPaths

/-!
# Coherent lifts across a countable family of simple loops

Two points belong to the same class when they can be joined by a finite
chain of intersecting loop images. Each class admits a lift. Agreement
along each loop makes the resulting function Borel on the union.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

set_option maxHeartbeats 850000 in
/-- On arc-inessential support, the lifts of a countable family of simple
loops can be chosen to agree at every common point. -/
theorem exists_measurable_coherent_lift_of_countable_simple_loops {basis : LatticeBasis}
    {H : Set (Torus basis)} (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {J : Type*} [Countable J] (z : J → Torus basis) (γ : ∀ j, Path (z j) (z j)) (K : J → ℝ≥0)
    (hγ : ∀ j, LipschitzWith (K j) (γ j))
    (hinj : ∀ j, InjOn (γ j) {t : I | 0 < t.val ∧ t.val < 1})
    (hsupp : ∀ j, range (γ j) ⊆ H) :
    ∃ (L : Torus basis → Plane) (x : J → Plane) (hx : ∀ j, (x j : Torus basis) = z j),
      Measurable L ∧ ∀ j, L ∘ γ j = liftTorusPath basis (x j) (γ j) (hx j) := by
  classical
  let U := ⋃ j, range (γ j)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun j =>
    (isCompact_range (γ j).continuous).isClosed.measurableSet
  have hUH : U ⊆ H := iUnion_subset hsupp
  let V := ↥U
  let P (j : J) : C(I, V) :=
    ⟨fun t => ⟨γ j t, mem_iUnion.mpr ⟨j, mem_range_self t⟩⟩, (γ j).continuous.subtype_mk _⟩
  have hPcover (v : V) : ∃ j t, P j t = v := by
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp v.property
    exact ⟨j, t, Subtype.ext ht⟩
  let r (p q : V) := ∃ (j : J) (s t : I), P j s = p ∧ P j t = q
  let E := Relation.EqvGen r
  let S : Setoid V := ⟨E, ⟨Relation.EqvGen.refl, fun h => .symm _ _ h, fun h₁ h₂ => .trans _ _ _ h₁ h₂⟩⟩
  let C (v : V) := {u : V | E v u}
  have hsame (j : J) (s t : I) : E (P j s) (P j t) := .rel _ _ ⟨j, s, t, rfl, rfl⟩
  let inClass (v : V) := {j : J | ∀ t, E v (P j t)}
  let Q (v : V) (j : inClass v) : C(I, C v) :=
    ⟨fun t => ⟨P j.val t, j.property t⟩, (P j.val).continuous.subtype_mk _⟩
  let Qpath (v : V) (j : inClass v) : Path (Q v j 0) (Q v j 1) := ⟨Q v j, rfl, rfl⟩
  let f (v : V) : C(C v, Torus basis) :=
    ⟨fun u => (u.val : Torus basis), continuous_subtype_val.comp continuous_subtype_val⟩
  have hfQ (v : V) (j : inClass v) (s t : I) :
      ((Qpath v j).subpath s t).map (f v).continuous = (γ j.val).subpath s t := by
    ext u
    rfl
  have hReach (v : V) {p q : V} (hpq : E p q) (hp : E v p) (hq : E v q) :
      ∃ δ : Path (⟨p, hp⟩ : C v) ⟨q, hq⟩, SupportedArcPath H (δ.map (f v).continuous) := by
    induction hpq with
    | rel p q hpq =>
        obtain ⟨j, s, t, rfl, rfl⟩ := hpq
        let j' : inClass v := ⟨j, fun u => .trans _ _ _ hp (hsame j s u)⟩
        refine ⟨(Qpath v j').subpath s t, ?_⟩
        rw [hfQ]
        exact SupportedArcPath.subpath (hγ j) (hinj j) (hsupp j) s t
    | refl p =>
        let a : C v := ⟨p, hp⟩
        have he : (Path.refl a).map (f v).continuous = Path.refl (f v a) := by
          ext t
          rfl
        exact ⟨Path.refl a, by rw [he]; exact .refl (hUH p.property)⟩
    | symm p q hpq ih =>
        obtain ⟨δ, hδ⟩ := ih hq hp
        exact ⟨δ.symm, by rw [← Path.map_symm]; exact .symm hδ⟩
    | trans p q w hpq _ ih₁ ih₂ =>
        have hq' : E v q := .trans _ _ _ hp hpq
        obtain ⟨δ₁, h₁⟩ := ih₁ hp hq'
        obtain ⟨δ₂, h₂⟩ := ih₂ hq' hq
        exact ⟨δ₁.trans δ₂, by rw [Path.map_trans]; exact .trans h₁ h₂⟩
  have hLift (v : V) : ∃ F : C v → Plane,
      (∀ u : C v, (F u : Torus basis) = f v u) ∧ ∀ j : inClass v, Continuous (F ∘ Q v j) := by
    let a₀ : C v := ⟨v, .refl v⟩
    obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f v a₀)
    have hcov (u : C v) : ∃ j : inClass v, ∃ t, Qpath v j t = u := by
      obtain ⟨j, t, ht⟩ := hPcover u.val
      let j' : inClass v := ⟨j, fun s => .trans _ _ _ (ht ▸ u.property) (hsame j t s)⟩
      exact ⟨j', t, Subtype.ext ht⟩
    have hpre (j : inClass v) (t : I) :
        SupportedArcPath H ((((Qpath v j).subpath 0 t).cast (Qpath v j).source.symm rfl).map (f v).continuous) := by
      have he : (((Qpath v j).subpath 0 t).cast (Qpath v j).source.symm rfl).map (f v).continuous =
          (γ j.val).subpath 0 t := by
        ext u
        rfl
      rw [he]
      exact SupportedArcPath.subpath (hγ j.val) (hinj j.val) (hsupp j.val) 0 t
    obtain ⟨F, _, _, hproj, hcont⟩ := exists_measurable_coherent_torus_pathLift_of_arcInessential
      (Qpath v) hcov (f v) a₀ e₀ he₀ hH hI (fun u => hReach v u.property (.refl v) u.property) hpre
    refine ⟨F, congrFun hproj, fun j => hcont j⟩
  choose F hFproj hFcont using hLift
  let q (v : V) : Quotient S := Quotient.mk S v
  let root (v : V) := (q v).out
  have hroot (v : V) : E (root v) v := Quotient.exact (Quotient.out_eq (q v))
  let eval (v u : V) : Plane := if h : E v u then F v ⟨u, h⟩ else 0
  let A (u : V) := eval (root u) u
  have hAproj (u : V) : (A u : Torus basis) = u.val := by
    simp only [A, eval, dite_eq_left (hroot u)]
    exact hFproj _ _
  have hAcont (j : J) : Continuous (A ∘ P j) := by
    let v := root (P j 0)
    let j' : inClass v := ⟨j, fun t => .trans _ _ _ (hroot (P j 0)) (hsame j 0 t)⟩
    have he : A ∘ P j = F v ∘ Q v j' := by
      funext t
      have hq : q (P j t) = q (P j 0) := Quotient.sound (hsame j t 0)
      have hv : root (P j t) = v := congrArg Quotient.out hq
      change eval (root (P j t)) (P j t) = F v (Q v j' t)
      rw [hv]
      have ht : E v (P j t) := j'.property t
      simp only [eval, dite_eq_left ht, Q, ContinuousMap.coe_mk]
      rfl
    rw [he]
    exact hFcont v j'
  have hAm : Measurable A := measurable_of_continuous_comp_countable_paths P hPcover A hAcont
  obtain ⟨L, hLm, hL⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hAm (fun _ => ⟨0⟩)
  let x (j : J) := L (z j)
  have hLpath (j : J) : L ∘ γ j = A ∘ P j := funext fun t => congrFun hL (P j t)
  have hLproj (j : J) (t : I) : (L (γ j t) : Torus basis) = γ j t := by
    have he := congrFun (hLpath j) t
    change L (γ j t) = A (P j t) at he
    rw [he]
    exact hAproj (P j t)
  have hx (j : J) : (x j : Torus basis) = z j := by simpa only [(γ j).source] using hLproj j 0
  refine ⟨L, x, hx, hLm, ?_⟩
  intro j
  let Γ : C(I, Plane) := ⟨L ∘ γ j, (hLpath j).symm ▸ hAcont j⟩
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  have he : Γ = liftTorusPath basis (x j) (γ j) (hx j) := by
    apply (cov.eq_liftPath_iff' _).mpr
    exact ⟨funext (hLproj j), congrArg L (γ j).source⟩
  exact congrArg DFunLike.coe he

set_option maxHeartbeats 650000 in
/-- Coherent lifts and cancellation of their projected integer fillings
follow from arc-inessentiality and the mass-summability hypotheses. -/
theorem exists_coherent_lifts_and_cancelling_fillings {basis : LatticeBasis}
    {H : Set (Torus basis)} (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {J : Type*} [Countable J] (z : J → Torus basis) (γ : ∀ j, Path (z j) (z j)) (K : J → ℝ≥0)
    (hγ : ∀ j, LipschitzWith (K j) (γ j))
    (hinj : ∀ j, InjOn (γ j) {t : I | 0 < t.val ∧ t.val < 1}) (hsupp : ∀ j, range (γ j) ⊆ H)
    (c : J → ℝ) (hLength : Summable fun j => |c j| * (eVariationOn (γ j) univ).toReal)
    (hLipschitz : Summable fun j => |c j| * (K j : ℝ)^2) (x₀ : J → Plane)
    (hx₀ : ∀ j, (x₀ j : Torus basis) = z j)
    (hZero : ∀ s : Set (Torus basis), MeasurableSet s →
      HasSum (fun j => (c j • torusPathVectorMeasure (x₀ j) (γ j) (hx₀ j)) s) 0) :
    ∃ (L : Torus basis → Plane) (x : J → Plane) (hx : ∀ j, (x j : Torus basis) = z j)
      (u : J → Lp ℝ 1 (volume : Measure Plane)),
      Measurable L ∧ (∀ j, L ∘ γ j = liftTorusPath basis (x j) (γ j) (hx j)) ∧
      (∀ j, ∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, u j p = k) ∧
      (∀ j, ‖u j‖ ≤ (K j : ℝ)^2 / (4 * Real.pi)) ∧
      (∀ j ω, ContDiff ℝ 1 ω → (∫ p, u j p * planarExteriorDerivativeCoefficient ω p) =
        planePathOneFormEval (liftTorusPath basis (x j) (γ j) (hx j)) ω) ∧
      HasSum (fun j => c j • projectPlanarDensityL1 basis (u j)) 0 := by
  obtain ⟨L, x, hx, hL, hcoh⟩ := exists_measurable_coherent_lift_of_countable_simple_loops hH hI z γ K hγ hinj hsupp
  let β (j : J) : Path (x j : Torus basis) (x j : Torus basis) := (γ j).cast (hx j) (hx j)
  have hβ (j : J) : LipschitzWith (K j) (β j) := hγ j
  have hSameLift (j : J) : liftTorusLoop basis (x j) (β j) = liftTorusPath basis (x j) (γ j) (hx j) :=
    liftTorusPath_cast basis (x j) (γ j) (hx j) (hx j) (hx j)
  have hSameMeasure (j : J) : torusLoopVectorMeasure (x j) (β j) = torusPathVectorMeasure (x₀ j) (γ j) (hx₀ j) :=
    (torusPathVectorMeasure_cast (x j) (γ j) (hx j) (hx j) (hx j)).trans
      (torusPathVectorMeasure_eq_of_same_source (x j) (x₀ j) (γ j) (hx j) (hx₀ j))
  have hCoherent (j : J) : L ∘ β j = liftTorusLoop basis (x j) (β j) := by
    rw [hSameLift]
    exact hcoh j
  have hCancel (s : Set (Torus basis)) (hs : MeasurableSet s) :
      HasSum (fun j => (c j • torusLoopVectorMeasure (x j) (β j)) s) 0 := by
    simpa only [hSameMeasure] using hZero s hs
  obtain ⟨u, hu, hm, hbd, hsum⟩ :=
    exists_integer_fillings_of_coherent_torus_cancellation x β K hβ c hLength hLipschitz hL hCoherent hCancel
  refine ⟨L, x, hx, u, hL, hcoh, hu, hm, ?_, hsum⟩
  simpa only [hSameLift] using hbd

end MinMax.FlatTorus
