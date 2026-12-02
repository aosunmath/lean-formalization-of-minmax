import MinMax.FlatTorus.QuotientLocalRelativeFilling
import MinMax.VolumeSpectrum.ConnectedLength
import Mathlib.Topology.MetricSpace.Bounded

/-! # A uniform local filling radius for short relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem hausdorffMeasure_range_affineQuotientSegment_le (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (μH[1] : Measure (TorusOrbit G basis)) (range (A.affineQuotientSegment a b)) ≤ ENNReal.ofReal ‖b - a‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have hI : (μH[1] : Measure I) univ = 1 := by
    have h := (isometry_subtype_coe (s := Icc (0 : ℝ) 1)).hausdorffMeasure_image
      (d := 1) (Or.inl zero_le_one) (univ : Set I)
    rw [image_univ, Subtype.range_coe, hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
    exact h.symm
  have h := (A.lipschitzWith_affineQuotientSegment a b).hausdorffMeasure_image_le
    (d := 1) zero_le_one univ
  rw [image_univ, hI, mul_one, ENNReal.rpow_one] at h
  rw [ofReal_norm]
  exact h

/-- A finite relative cycle whose projected segment carrier is connected
and whose total length is sufficiently small has a relative polyhedral filling. -/
theorem exists_relativePolyhedralFilling_of_short_connectedSegments
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ δ > (0 : ℝ), ∀ {ι : Type} (s : Finset ι) (a b : ι → Plane),
      (∑ i ∈ s, ‖b i - a i‖) < δ →
      IsPreconnected (⋃ i ∈ s, range (A.affineQuotientSegment (a i) (b i))) →
      let z := ∑ i ∈ s, A.relativePolyhedralSegment (a i) (b i)
      A.relativePolyhedralBoundaryOne z = 0 → z ∈ range A.relativePolyhedralBoundaryTwo := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  choose r hr hFill using A.exists_relativePolyhedralCone_on_plane_ball hEffective
  let V (o : Plane) := ball (q (o : Torus basis)) (r o / 2)
  have hVOpen (o : Plane) : IsOpen (V o) := isOpen_ball
  have hCover : (univ : Set (TorusOrbit G basis)) ⊆ ⋃ o, V o := by
    intro z _
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective z
    obtain ⟨o, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨o, mem_ball_self (half_pos (hr o))⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover V hVOpen hCover
  have hKNonempty : K.Nonempty := by
    obtain ⟨o, ho, _⟩ := mem_iUnion₂.mp (hK (mem_univ (q ((0 : Plane) : Torus basis))))
    exact ⟨o, ho⟩
  have hCovered : (⋃ o : K, V o.val) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨o, ho, hz⟩ := mem_iUnion₂.mp (hK (mem_univ z))
    exact mem_iUnion.mpr ⟨⟨o, ho⟩, hz⟩
  obtain ⟨ε, hε, hLebesgue⟩ := CompactSpace.lebesgue_number_lemma
    (fun o : K => V o.val) (fun o => hVOpen o.val) hCovered
  let C := K.image (fun o => r o / 2)
  let hC : C.Nonempty := hKNonempty.image _
  let m := C.min' hC
  have hm : 0 < m := by
    obtain ⟨o, _, ho⟩ := Finset.mem_image.mp (C.min'_mem hC)
    change 0 < C.min' hC
    rw [← ho]
    exact half_pos (hr o)
  refine ⟨min ε m, lt_min hε hm, ?_⟩
  intro ι s a b hLen hConnected z hz
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, ?_⟩
    simp [z, hs]
  let S := ⋃ i ∈ s, range (A.affineQuotientSegment (a i) (b i))
  have hS : S.Nonempty := ⟨_, mem_iUnion₂.mpr ⟨hs.choose, hs.choose_spec, mem_range_self (0 : I)⟩⟩
  let L : ℝ := ∑ i ∈ s, ‖b i - a i‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSLength : (μH[1] : Measure (TorusOrbit G basis)) S ≤ ENNReal.ofReal L := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      A.hausdorffMeasure_range_affineQuotientSegment_le (a i) (b i)).trans_eq ?_)
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm
  have hDiam : diam S ≤ L := diam_le_of_forall_dist_le hL fun x hx y hy => by
    have h := (MinMax.edist_le_hausdorffMeasure_of_isPreconnected hConnected hx hy).trans hSLength
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hL] at h
  obtain ⟨o, ho⟩ := hLebesgue S hS (hDiam.trans (hLen.le.trans (min_le_left _ _)))
  have hPieces (i : s) : ∃ p v : Plane, p ∈ ball o.val (r o.val) ∧ v ∈ ball o.val (r o.val) ∧
      A.relativePolyhedralSegment p v = A.relativePolyhedralSegment (a i.val) (b i.val) := by
    have hStart : q (a i.val : Torus basis) ∈ S := by
      refine mem_iUnion₂.mpr ⟨i.val, i.property, 0, ?_⟩
      exact A.affineQuotientSegment_zero _ _
    have hM : m ≤ r o.val / 2 := C.min'_le _ (Finset.mem_image_of_mem _ o.property)
    have hi : ‖b i.val - a i.val‖ < r o.val / 2 :=
      (Finset.single_le_sum (f := fun i => ‖b i - a i‖) (fun _ _ => norm_nonneg _) i.property).trans_lt
        (hLen.trans_le ((min_le_right _ _).trans hM))
    obtain ⟨p, v, hp, hv, _, he⟩ := A.exists_relativePolyhedralSegment_lift_in_plane_ball
      o.val (a i.val) (b i.val) (mem_ball.mp (ho hStart)) hi
    exact ⟨p, v, hp, hv, he⟩
  choose p v hp hv he using hPieces
  have hZ : (∑ i : s, A.relativePolyhedralSegment (p i) (v i)) = z := by
    simpa only [he, z] using Finset.sum_coe_sort s (fun i => A.relativePolyhedralSegment (a i) (b i))
  have hZero : A.relativePolyhedralBoundaryOne (∑ i : s, A.relativePolyhedralSegment (p i) (v i)) = 0 :=
    hZ.symm ▸ hz
  obtain ⟨w, hw, _⟩ := hFill o.val Finset.univ p v (fun i _ => hp i) (fun i _ => hv i) hZero
  exact ⟨A.projectRelativePolyhedralTwo w, hw.trans hZ⟩

/-- A finite relative cycle of sufficiently short total segment length
bounds. The components of the intersection graph can be filled separately. -/
theorem exists_relativePolyhedralFilling_of_shortSegments
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∃ δ > (0 : ℝ), ∀ {ι : Type} (s : Finset ι) (a b : ι → Plane),
      (∑ i ∈ s, ‖b i - a i‖) < δ →
      let z := ∑ i ∈ s, A.relativePolyhedralSegment (a i) (b i)
      A.relativePolyhedralBoundaryOne z = 0 → z ∈ range A.relativePolyhedralBoundaryTwo := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨δ, hδ, hConnectedFill⟩ := A.exists_relativePolyhedralFilling_of_short_connectedSegments hEffective
  refine ⟨δ, hδ, ?_⟩
  intro ι s a b hLen z hz
  let W (i : s) := A.relativePolyhedralSegment (a i.val) (b i.val)
  let C (i : s) := range (A.affineQuotientSegment (a i.val) (b i.val))
  let R (i j : s) := (C i ∩ C j).Nonempty
  let _ : Std.Symm R := ⟨fun _ _ ⟨x, hx, hy⟩ => ⟨x, hy, hx⟩⟩
  let E : Setoid s := ⟨Relation.ReflTransGen R, ⟨fun _ => .refl, fun h => symm h, fun h h' => h.trans h'⟩⟩
  let e : s → Quotient E := Quotient.mk E
  let _ : Fintype (Quotient E) := Fintype.ofFinite _
  let K (t : Quotient E) : Finset s := Finset.univ.filter (fun i => e i = t)
  have hK {t : Quotient E} {i : s} : i ∈ K t ↔ e i = t := by simp [K]
  have hZ : (∑ i : s, W i) = z :=
    Finset.sum_coe_sort s (fun i => A.relativePolyhedralSegment (a i) (b i))
  have hClass (i j : s) (h : R i j) : e i = e j :=
    Quotient.sound (Relation.ReflTransGen.single h)
  have hCarrier (t : Quotient E) : IsPreconnected (⋃ i ∈ K t, C i) := by
    apply IsPreconnected.biUnion_of_reflTransGen
    · intro i _
      exact isPreconnected_range (A.affineQuotientSegment (a i.val) (b i.val)).continuous
    · intro i hi j hj
      have h : Relation.ReflTransGen R i j := Quotient.exact ((hK.mp hi).trans (hK.mp hj).symm)
      induction h with
      | refl => exact .refl
      | @tail k l h₀ h₁ ih =>
          have hk : k ∈ K t := hK.mpr ((Quotient.sound h₀ : e i = e k).symm.trans (hK.mp hi))
          exact (ih hk).tail ⟨h₁, hk⟩
  have hCycle (t : Quotient E) : A.relativePolyhedralBoundaryOne (∑ i ∈ K t, W i) = 0 := by
    ext y
    let D := (Finsupp.applyAddHom (M := ZMod 2) y).comp A.relativePolyhedralBoundaryOne
    let B (i : s) := D (W i)
    have hSum (l : Finset s) : D (∑ i ∈ l, W i) = ∑ i ∈ l, B i := map_sum D W l
    have hGlobal : (∑ i : s, B i) = 0 := by
      rw [← hSum Finset.univ, hZ]
      change A.relativePolyhedralBoundaryOne z y = 0
      rw [hz, Finsupp.zero_apply]
    have hZero (i : s) (hi : y.val ∉ C i) : B i = 0 := by
      let q := torusOrbitProjection G basis
      have ha' : q (a i.val : Torus basis) ≠ y.val := fun h => hi ⟨0, (A.affineQuotientSegment_zero _ _).trans h⟩
      have hb' : q (b i.val : Torus basis) ≠ y.val := fun h => hi ⟨1, (A.affineQuotientSegment_one _ _).trans h⟩
      change A.relativePolyhedralBoundaryOne (W i) y = 0
      dsimp only [W]
      rw [A.relativePolyhedralBoundaryOne_segment, Finsupp.sub_apply,
        A.relativeEndpointPoint_apply, A.relativeEndpointPoint_apply,
        Finsupp.single_eq_of_ne' ha', Finsupp.single_eq_of_ne' hb', sub_zero]
    change D (∑ i ∈ K t, W i) = 0
    rw [hSum]
    by_cases h : y.val ∈ ⋃ i ∈ K t, C i
    · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp h
      refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hZero j fun hyj => ?_)).trans hGlobal
      exact hj (hK.mpr ((hClass i j ⟨y.val, hy, hyj⟩).symm.trans (hK.mp hi)))
    · exact Finset.sum_eq_zero fun i hi => hZero i fun hy => h (mem_iUnion₂.mpr ⟨i, hi, hy⟩)
  have hLength (t : Quotient E) : (∑ i ∈ K t, ‖b i.val - a i.val‖) < δ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)).trans_lt ?_
    exact (Finset.sum_coe_sort s (fun i => ‖b i - a i‖)).trans_lt hLen
  have hFills (t : Quotient E) : (∑ i ∈ K t, W i) ∈ range A.relativePolyhedralBoundaryTwo :=
    hConnectedFill (K t) (a ∘ Subtype.val) (b ∘ Subtype.val) (hLength t) (hCarrier t) (hCycle t)
  choose v hv using hFills
  refine ⟨∑ t, v t, ?_⟩
  rw [map_sum, Finset.sum_congr rfl (fun t _ => hv t)]
  exact (Finset.sum_fiberwise Finset.univ e W).trans hZ

end MinMax.FlatTorus.AffineTorusAction
