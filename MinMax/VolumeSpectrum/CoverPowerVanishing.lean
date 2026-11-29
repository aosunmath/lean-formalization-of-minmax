import MinMax.VolumeSpectrum.ProjectiveChambers
import MinMax.VolumeSpectrum.ProjectiveCoordinateSections
import MinMax.VolumeSpectrum.SmallSingularChains

/-!
# Vanishing of a double-cover cup power

If a double cover has continuous sections on `n + 1` open sets covering
the base, the degree `n + 1` power of its displacement cocycle is exact.
In the lower-width argument the required cover comes from the coordinate
charts of projective space and the odd sphere map.
-/

namespace MinMax.SingularCoverCocycle

open Set

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [AddAction (ZMod 2) E]
  {π : E → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2))

private theorem coboundary_add {d : ℕ} (φ ψ : Cochain X d) (σ : C(Simplex (d + 1), X)) :
    coboundary (fun τ => φ τ + ψ τ) σ = coboundary φ σ + coboundary ψ σ := by
  simp only [coboundary, Finset.sum_add_distrib]

private theorem add_self_eq_zero_mod_two (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = -a + a := congrArg (· + a) (ZMod.neg_eq_self_mod_two a).symm
    _ = 0 := neg_add_cancel a

/-- A closed power is exact if a cohomologous cochain vanishes on all
singular simplices small for an open cover. -/
theorem edgePower_eq_coboundary_of_local_representative {n : ℕ} {ι : Type*}
    (g : X → E) (hg : ∀ x, π (g x) = x) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) (u : Cochain X (n + 1)) (q : Cochain X n)
    (hq : ∀ σ, edgePower hπ g hg σ + u σ = coboundary q σ)
    (hu : ∀ σ : C(Simplex (n + 1), X), (∃ i, range σ ⊆ U i) → u σ = 0) :
    ∃ φ : Cochain X n, ∀ σ, edgePower hπ g hg σ = coboundary φ σ := by
  have hclosed (σ : C(Simplex (n + 2), X)) : coboundary u σ = 0 := by
    have h := congrArg (fun φ : Cochain X (n + 1) => coboundary φ σ) (funext hq)
    change coboundary (fun τ => edgePower hπ g hg τ + u τ) σ = coboundary (coboundary q) σ at h
    rw [coboundary_add, SingularSubdivision.coboundary_coboundary] at h
    have hzero : coboundary (edgePower hπ g hg) σ = 0 :=
      sum_edgePower_faces_eq_zero hπ g hg (n + 1) σ
    simpa only [hzero, zero_add] using h
  obtain ⟨p, hp⟩ := SingularSubdivision.exists_coboundary_of_vanishing_in_cover U hU hcover u hclosed hu
  refine ⟨fun σ => q σ + p σ, fun σ => ?_⟩
  rw [coboundary_add, ← hq σ, ← hp σ, add_assoc, add_self_eq_zero_mod_two, add_zero]

/-- The cover power is zero in singular cohomology in degree `n + 1`
when the base has a trivializing open cover with `n + 1` members. -/
theorem edgePower_eq_coboundary_of_local_sections {n : ℕ}
    (g : X → E) (hg : ∀ x, π (g x) = x) (U : Fin (n + 1) → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) (s : ∀ i, C(U i, E)) (hs : ∀ i (x : U i), π (s i x) = x.val) :
    ∃ φ : Cochain X n, ∀ σ, edgePower hπ g hg σ = coboundary φ σ := by
  classical
  let lift (i : Fin (n + 1)) (x : X) := if hx : x ∈ U i then s i ⟨x, hx⟩ else g x
  have hlift (i : Fin (n + 1)) (x : X) : π (lift i x) = x := by
    dsimp [lift]
    split_ifs with hx
    · exact hs i ⟨x, hx⟩
    · exact hg x
  let u := mixedEdgePower (n + 1) (fun j => edgeCochain hπ (lift j) (hlift j))
  obtain ⟨q, hq⟩ := exists_coboundary_of_mixed_section_choices hπ n g hg lift hlift
  apply edgePower_eq_coboundary_of_local_representative hπ g hg U hU hcover u q hq
  rintro σ ⟨i, hi⟩
  simp only [u, mixedEdgePower_eq_prod]
  exact prod_edgeCochains_eq_zero_of_localSection hπ lift hlift σ (s i) (hs i)
    (fun t => hi (mem_range_self t)) i (fun x => dite_eq_left x.property)

end MinMax.SingularCoverCocycle

namespace MinMax.EquivariantSphere

open Set Function SingularCoverCocycle

/-- The degree `n + 1` antipodal cup power on real projective `n`-space
is a coboundary on all singular simplices. -/
theorem projective_power_eq_coboundary (n : ℕ)
    (s : AntipodalQuotient (EuclideanSpace ℝ (Fin (n + 1))) → UnitSphere (EuclideanSpace ℝ (Fin (n + 1))))
    (hs : ∀ x, projectivize (s x) = x) :
    ∃ φ : Cochain (AntipodalQuotient (EuclideanSpace ℝ (Fin (n + 1)))) n,
      ∀ σ, edgePower isAddQuotientCoveringMap_projectivize s hs σ = coboundary φ σ := by
  obtain ⟨u, q, hq, hu⟩ := exists_projective_power_representative_vanishing_in_charts n s hs
  exact edgePower_eq_coboundary_of_local_representative isAddQuotientCoveringMap_projectivize
    s hs projectiveCoordinateChart isOpen_projectiveCoordinateChart (iUnion_projectiveCoordinateChart (n + 1))
    u q hq (fun σ ⟨i, hi⟩ => hu σ ⟨i, fun t => hi (mem_range_self t)⟩)

/-- An odd map from a compact double cover into the sphere of real
dimension `n` forces its degree `n + 1` cover power to vanish. -/
theorem coverPower_eq_coboundary_of_odd_unit_map {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [AddAction (ZMod 2) Y]
    {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (g : X → Y) (hg : ∀ x, π (g x) = x)
    {F : Y → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : Continuous F) (hunit : ∀ y, ‖F y‖ = 1) (hodd : ∀ y, F ((1 : ZMod 2) +ᵥ y) = -F y) :
    ∃ φ : Cochain X n, ∀ σ, edgePower hπ g hg σ = coboundary φ σ := by
  have hfiber {y z : Y} (h : π y = π z) : y = z ∨ y = (1 : ZMod 2) +ᵥ z := by
    obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp h
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · exact Or.inl (by simpa only [zero_vadd] using ha.symm)
    · exact Or.inr ha.symm
  obtain ⟨b, e, he, _⟩ := exists_projective_pullback hπ.toIsQuotientMap
    (fun _ => hπ.map_vadd (1 : ZMod 2)) hfiber hF hunit hodd
  let U (i : Fin (n + 1)) := b ⁻¹' projectiveCoordinateChart i
  have hU (i : Fin (n + 1)) : IsOpen (U i) := (isOpen_projectiveCoordinateChart i).preimage b.continuous
  have hcover : ⋃ i, U i = univ := by rw [← preimage_iUnion, iUnion_projectiveCoordinateChart, preimage_univ]
  let chartMap (i : Fin (n + 1)) : C(U i, projectiveCoordinateChart i) :=
    ⟨fun x => ⟨b x.val, x.property⟩, (b.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let point (i : Fin (n + 1)) : C(U i, X × UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨fun x => (x.val, projectiveCoordinateSection i (chartMap i x)),
      continuous_subtype_val.prodMk ((projectiveCoordinateSection i).continuous.comp (chartMap i).continuous)⟩
  have hpro (i : Fin (n + 1)) (x : U i) : b (point i x).1 = projectivize (point i x).2 :=
    (projectivize_coordinateSection i (chartMap i x)).symm
  let s (i : Fin (n + 1)) : C(U i, Y) :=
    ⟨fun x => e.symm ⟨point i x, hpro i x⟩,
      e.symm.continuous.comp ((point i).continuous.subtype_mk (hpro i))⟩
  refine edgePower_eq_coboundary_of_local_sections hπ g hg U hU hcover s (fun i x => ?_)
  have h := he (s i x)
  change (e (e.symm ⟨point i x, hpro i x⟩)).val.1 = π (s i x) at h
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- No family into the base of a compact double cover with an odd
sphere map can detect the cover power in degree `n + 1`. -/
theorem not_detectsCoverPower_of_odd_unit_map {X Y W : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [AddAction (ZMod 2) Y]
    [TopologicalSpace W] {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    {F : Y → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : Continuous F) (hunit : ∀ y, ‖F y‖ = 1) (hodd : ∀ y, F ((1 : ZMod 2) +ᵥ y) = -F y)
    (b : C(W, X)) : ¬ ProjectiveSignSimplices.DetectsCoverPower hπ n b := by
  classical
  intro hd
  choose g hg using hπ.surjective
  obtain ⟨φ, hφ⟩ := coverPower_eq_coboundary_of_odd_unit_map hπ n g hg hF hunit hodd
  apply (hd g hg).2
  refine ⟨fun τ => φ (b.comp τ), ?_⟩
  funext σ
  rw [hφ (b.comp σ)]
  simp only [coboundary, ContinuousMap.comp_assoc]

end MinMax.EquivariantSphere
