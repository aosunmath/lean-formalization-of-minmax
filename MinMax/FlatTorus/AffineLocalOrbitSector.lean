import MinMax.FlatTorus.LiftedBoundaryLength
import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.PlanarInvariantBox
import MinMax.FlatTorus.PlanarLinearOrbitSector
import MinMax.FlatTorus.QuotientFilling
import MinMax.FlatTorus.TorusPlanarDensityCharts

/-!
# A fundamental sector near an affine orbit

A small sheet around a torus point carries its linear stabilizer action.
The strict sector of that stabilizer projects to a patch whose full affine
orbit is disjoint and covers the sheets up to area zero.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Finite G] in
/-- For an effective affine action, the linear representation of a point
stabilizer is faithful. -/
theorem injective_linear_stabilizer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (x : Torus basis) :
    letI := A.torusMulAction
    Injective (A.linear.comp (MulAction.stabilizer G x).subtype) := by
  let _ := A.torusMulAction
  intro g h he
  let k := g * h⁻¹
  have hL : A.linear k.val = 1 := by
    change A.linear (g.val * h.val⁻¹) = 1
    change A.linear g.val = A.linear h.val at he
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have hLin : A.linearTorus k.val x = x := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ((A.linear k.val u : Plane) : Torus basis) = (u : Torus basis)
    rw [hL]
    rfl
  have hFix : A.linearTorus k.val x + A.translation k.val = x := k.property
  rw [hLin] at hFix
  have hTr := add_left_cancel (hFix.trans (add_zero _).symm)
  exact mul_inv_eq_one.mp (show g * h⁻¹ = 1 from Subtype.ext (hEffective k.val hL hTr))

omit [Finite G] in
private theorem smul_project_translate_of_mem_stabilizer (o u : Plane)
    (g : G) (hg : letI := A.torusMulAction; g • (o : Torus basis) = (o : Torus basis)) :
    letI := A.torusMulAction
    g • ((o + u : Plane) : Torus basis) = ((o + A.linear g u : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  change A.linearTorus g (o : Torus basis) + A.translation g = (o : Torus basis) at hg
  change A.linearTorus g ((o + u : Plane) : Torus basis) + A.translation g = _
  rw [QuotientAddGroup.mk_add, map_add, QuotientAddGroup.mk_add]
  have hL : A.linearTorus g (u : Torus basis) = ((A.linear g u : Plane) : Torus basis) := rfl
  rw [← hL]
  calc
    _ = (A.linearTorus g (o : Torus basis) + A.translation g) + A.linearTorus g (u : Torus basis) := by abel
    _ = _ := congrArg (· + A.linearTorus g (u : Torus basis)) hg

set_option maxHeartbeats 1300000 in
/-- A stabilizer sector in a sufficiently small invariant planar region
projects to disjoint affine translates covering the orbit of that region
up to flat-area null sets. -/
theorem exists_local_affineOrbitSector
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (o : Plane) :
    letI := A.torusMulAction
    let H := MulAction.stabilizer G (o : Torus basis)
    ∃ R > 0, ∃ ξ : H → Plane →L[ℝ] ℝ, (∀ g, g ≠ 1 → ξ g ≠ 0) ∧
      ∀ (B : Set Plane), MeasurableSet B → B ⊆ ball 0 R →
        (∀ g : H, ∀ x, A.linear g.val x ∈ B ↔ x ∈ B) →
        let D := B ∩ ⋂ g : {g : H // g ≠ 1}, {x | 0 < ξ g.val x}
        let p := fun x : Plane => ((o + x : Plane) : Torus basis)
        let S := p '' D
        MeasurableSet D ∧ MeasurableSet S ∧
          Pairwise (fun g h : G => Disjoint (g • S) (h • S)) ∧
          (⋃ g : G, g • S) =ᵐ[latticeArea basis] ⋃ g : G, g • (p '' B) := by
  classical
  let _ := A.torusMulAction
  let x : Torus basis := o
  let H := MulAction.stabilizer G x
  let L := A.linear.comp H.subtype
  let p := fun v : Plane => ((o + v : Plane) : Torus basis)
  obtain ⟨r₁, hr₁, hChart⟩ := exists_uniform_torusProjection_injOn_ball basis
  obtain ⟨r₂, hr₂, hCenters⟩ := exists_radius_of_orbit_separation G (Torus basis) x
  let R := min r₁ r₂
  have hR₁ : R ≤ r₁ := min_le_left _ _
  have hR₂ : R ≤ r₂ := min_le_right _ _
  obtain ⟨ξ, hξ, hSector⟩ := exists_planarLinearOrbitSector L (A.injective_linear_stabilizer hEffective x)
  refine ⟨R, lt_min hr₁ hr₂, ξ, hξ, fun B hB hBR hInv => ?_⟩
  dsimp only
  let D := B ∩ ⋂ g : {g : H // g ≠ 1}, {x | 0 < ξ g.val x}
  let S := p '' D
  have hDB : D ⊆ B := inter_subset_left
  obtain ⟨hD, hPair, hCover⟩ := hSector B hB hInv
  have hTranslatePreimage (U : Set Plane) :
      (fun v : Plane => o + v) '' U = (fun v : Plane => -o + v) ⁻¹' U := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_preimage, neg_add_cancel_left] using hu
    · intro hv
      exact ⟨-o + v, hv, add_neg_cancel_left _ _⟩
  have hPImage (U : Set Plane) :
      p '' U = (fun v : Plane => (v : Torus basis)) '' ((fun v : Plane => o + v) '' U) := by
    rw [image_image]
  have hTransBall {u : Plane} (hu : u ∈ ball (0 : Plane) R) : o + u ∈ ball o r₁ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < R).trans_le hR₁
  have hPInj : InjOn p (ball (0 : Plane) R) := by
    intro u hu v hv e
    exact add_left_cancel (hChart o (hTransBall hu) (hTransBall hv) e)
  have hPNull {U : Set Plane} (hUM : MeasurableSet U) (hUB : U ⊆ ball 0 R)
      (hU0 : (volume : Measure Plane) U = 0) : latticeArea basis (p '' U) = 0 := by
    let E := (fun v : Plane => o + v) '' U
    have hEM : MeasurableSet E := by
      change MeasurableSet ((fun v : Plane => o + v) '' U)
      rw [hTranslatePreimage]
      exact hUM.preimage (measurePreserving_add_left (volume : Measure Plane) (-o)).measurable
    have hE0 : (volume : Measure Plane) E = 0 := by
      change volume ((fun v : Plane => o + v) '' U) = 0
      rw [hTranslatePreimage,
        (measurePreserving_add_left (volume : Measure Plane) (-o)).measure_preimage hUM.nullMeasurableSet, hU0]
    have hEB : E ⊆ ball o r₁ := by
      rintro v ⟨u, hu, rfl⟩
      exact hTransBall (hUB hu)
    have hMap := map_volume_restrict_torusProjection_of_injOn E hEM
      (by rw [hE0]; exact ENNReal.zero_ne_top) ((hChart o).mono hEB)
    have hEq := congrArg (fun m : Measure (Torus basis) => m univ) hMap
    have hπ : Measurable (fun v : Plane => (v : Torus basis)) := QuotientAddGroup.continuous_mk.measurable
    change ((volume.restrict E).map (fun v : Plane => (v : Torus basis))) univ =
      (latticeArea basis).restrict ((fun v : Plane => (v : Torus basis)) ''
        ((fun v : Plane => o + v) '' U)) univ at hEq
    rw [← hPImage U] at hEq
    rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, hE0] at hEq
    exact hEq.symm
  have hS : MeasurableSet S := by
    rw [show S = p '' D from rfl, hPImage, hTranslatePreimage]
    exact measurableSet_image_torusProjection
      (hD.preimage (measurePreserving_add_left (volume : Measure Plane) (-o)).measurable)
  have hNear {u : Plane} (hu : u ∈ B) : dist (p u) x < R := by
    have h := hBR hu
    change dist u 0 < R at h
    change dist ((o + u : Plane) : Torus basis) (o : Torus basis) < R
    rw [QuotientAddGroup.mk_add, dist_eq_norm, add_sub_cancel_left]
    rw [dist_zero_right] at h
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt h
  refine ⟨hD, hS, ?_, ?_⟩
  · intro g h hne
    apply disjoint_left.mpr
    intro q hqg hqh
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hqg
    obtain ⟨_, ⟨v, hv, rfl⟩, hEq⟩ := hqh
    change h • p v = g • p u at hEq
    let k := g⁻¹ * h
    have hku : k • p v = p u := by rw [show k = g⁻¹ * h from rfl, mul_smul, hEq, inv_smul_smul]
    have hkfix : k • x = x := by
      by_contra hk
      have hS := hCenters k hk
      have hTriangle := dist_triangle (k • x) (k • p v) x
      rw [(A.isometry_smul k).dist_eq, hku, dist_comm x (p v)] at hTriangle
      linarith [hNear (hDB hu), hNear (hDB hv)]
    let j : H := ⟨k, hkfix⟩
    have he : p (L j v) = p u :=
      (A.smul_project_translate_of_mem_stabilizer o v k hkfix).symm.trans hku
    have hLv : L j v ∈ B := (hInv j v).mpr (hDB hv)
    have huv := hPInj (hBR hLv) (hBR (hDB hu)) he
    have hOne : L 1 u = u := by rw [map_one]; rfl
    have hNot : (1 : H) ≠ j := by
      intro he
      exact hne (inv_mul_eq_one.mp (congrArg Subtype.val he).symm)
    exact disjoint_left.mp (hPair hNot) ⟨u, hu, hOne⟩ ⟨v, hv, huv⟩
  · let T := ⋃ g : G, g • (p '' B)
    let V := ⋃ g : G, g • S
    have hVT : V ⊆ T := iUnion_mono fun g => by
      rintro y ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨p u, ⟨u, hDB hu, rfl⟩, rfl⟩
    apply ae_eq_set.mpr
    refine ⟨by rw [sdiff_eq_empty.mpr hVT, measure_empty], ?_⟩
    let B' := ⋃ j : H, L j '' D
    let U := B ∩ toMeasurable (volume : Measure Plane) (B \ B')
    have hU0 : (volume : Measure Plane) U = 0 :=
      measure_mono_null inter_subset_right (by rw [measure_toMeasurable]; exact (ae_eq_set.mp hCover).2)
    have hUM : MeasurableSet U := hB.inter (measurableSet_toMeasurable _ _)
    have hPB' : p '' B' ⊆ V := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨j.val, p u, ⟨u, hu, rfl⟩,
        A.smul_project_translate_of_mem_stabilizer o u j.val j.property⟩
    have hVI (g : G) {y : Torus basis} (hy : y ∈ V) : g • y ∈ V := by
      obtain ⟨h, z, hz, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨g * h, z, hz, mul_smul _ _ _⟩
    have hSub : T \ V ⊆ ⋃ g : G, g • (p '' U) := by
      rintro q ⟨hq, hNot⟩
      obtain ⟨g, y, ⟨v, hv, rfl⟩, rfl⟩ := mem_iUnion.mp hq
      have hv' : v ∉ B' := fun h => hNot (hVI g (hPB' ⟨v, h, rfl⟩))
      exact mem_iUnion.mpr ⟨g, p v, ⟨v, ⟨hv, subset_toMeasurable _ _ ⟨hv, hv'⟩⟩, rfl⟩, rfl⟩
    have hNull : latticeArea basis (p '' U) = 0 := hPNull hUM (inter_subset_left.trans hBR) hU0
    refine measure_mono_null hSub (measure_iUnion_null fun g => ?_)
    have hImage : g • (p '' U) = (fun q : Torus basis => g⁻¹ • q) ⁻¹' (p '' U) := by
      ext q
      exact mem_smul_set_iff_inv_smul_mem
    rw [hImage]
    exact (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.preimage_null hNull

/-- Every sufficiently small invariant box around a point admits a
polyhedral fundamental sector for the affine orbit of the box. -/
theorem exists_local_affineOrbitBoxSector
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (o : Plane) :
    letI := A.torusMulAction
    let H := MulAction.stabilizer G (o : Torus basis)
    ∃ R > 0, ∃ ξ : H → Plane →L[ℝ] ℝ, (∀ g, g ≠ 1 → ξ g ≠ 0) ∧
      ∀ r : ℝ, 2 * r < R →
        let B := planarInvariantBox (A.linear.comp H.subtype) r
        let D := B ∩ ⋂ g : {g : H // g ≠ 1}, {x | 0 < ξ g.val x}
        let p := fun x : Plane => ((o + x : Plane) : Torus basis)
        let S := p '' D
        MeasurableSet D ∧ MeasurableSet S ∧
          Pairwise (fun g h : G => Disjoint (g • S) (h • S)) ∧
          (⋃ g : G, g • S) =ᵐ[latticeArea basis] ⋃ g : G, g • (p '' B) := by
  let _ := A.torusMulAction
  let H := MulAction.stabilizer G (o : Torus basis)
  let L := A.linear.comp H.subtype
  obtain ⟨R, hR, ξ, hξ, hSector⟩ := A.exists_local_affineOrbitSector hEffective o
  refine ⟨R, hR, ξ, hξ, fun r hr => ?_⟩
  exact hSector (planarInvariantBox L r) (measurableSet_planarInvariantBox L r)
    ((planarInvariantBox_subset_ball L r).trans (ball_subset_ball hr.le))
    (fun g => mem_planarInvariantBox_linear_iff L r g)

end MinMax.FlatTorus.AffineTorusAction
