import MinMax.FlatTorus.Winding
import MinMax.VolumeSpectrum.CoherentPathLifts

/-!
# Coherent lifts of torus paths

Vanishing winding for the based loops of a path-connected space gives
compatible continuous lifts of all its paths to the covering plane.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology unitInterval

/-- A family of allowed paths with zero winding on its closed chains
has compatible plane lifts along paths whose prefixes are allowed. -/
theorem exists_coherent_torus_pathLift_of_allowed {A : Type*} [TopologicalSpace A]
    {basis : LatticeBasis} (f : C(A, Torus basis)) (a₀ : A) (e₀ : Plane)
    (he : (e₀ : Torus basis) = f a₀) (allowed : ∀ {a b : A}, Path a b → Prop)
    (hReach : ∀ b, ∃ γ : Path a₀ b, allowed γ)
    (hTrans : ∀ {a b c : A} {γ : Path a b} {δ : Path b c}, allowed γ → allowed δ → allowed (γ.trans δ))
    (hSymm : ∀ {a b : A} {γ : Path a b}, allowed γ → allowed γ.symm)
    (hzero : ∀ γ : Path a₀ a₀, allowed γ →
      torusLoopWinding basis e₀ ((γ.map f.continuous).cast he he) = 0) :
    ∃ F : A → Plane, F a₀ = e₀ ∧ (fun x => (F x : Torus basis)) = f ∧
      ∀ {a b : A} (γ : Path a b), (∀ t : I, allowed ((γ.subpath 0 t).cast γ.source.symm rfl)) →
        Continuous (F ∘ γ) := by
  let p : Plane → Torus basis := fun x => (x : Torus basis)
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let e : p ⁻¹' {f a₀} := ⟨e₀, he⟩
  apply exists_coherent_pathLift_of_allowed (p := p) cov f a₀ e allowed hReach hTrans hSymm
  intro γ hγ
  apply Subtype.ext
  have h := congrArg Subtype.val (hzero γ hγ)
  change liftTorusLoop basis e₀ ((γ.map f.continuous).cast he he) 1 - e₀ = 0 at h
  exact sub_eq_zero.mp h

/-- A countable covering by paths with allowed prefixes makes the
corresponding coherent lift Borel. -/
theorem exists_measurable_coherent_torus_pathLift_of_allowed {A : Type*} [TopologicalSpace A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A]
    {J : Type*} [Countable J] {a b : J → A} (paths : ∀ j, Path (a j) (b j))
    (hcover : ∀ x : A, ∃ j t, paths j t = x)
    {basis : LatticeBasis} (f : C(A, Torus basis)) (a₀ : A) (e₀ : Plane)
    (he : (e₀ : Torus basis) = f a₀) (allowed : ∀ {a b : A}, Path a b → Prop)
    (hReach : ∀ b, ∃ γ : Path a₀ b, allowed γ)
    (hTrans : ∀ {a b c : A} {γ : Path a b} {δ : Path b c}, allowed γ → allowed δ → allowed (γ.trans δ))
    (hSymm : ∀ {a b : A} {γ : Path a b}, allowed γ → allowed γ.symm)
    (hPrefix : ∀ (j : J) (t : I), allowed (((paths j).subpath 0 t).cast (paths j).source.symm rfl))
    (hzero : ∀ γ : Path a₀ a₀, allowed γ →
      torusLoopWinding basis e₀ ((γ.map f.continuous).cast he he) = 0) :
    ∃ F : A → Plane, Measurable F ∧ F a₀ = e₀ ∧ (fun x => (F x : Torus basis)) = f ∧
      ∀ j, Continuous (F ∘ paths j) := by
  obtain ⟨F, h₀, hproj, hpath⟩ := exists_coherent_torus_pathLift_of_allowed f a₀ e₀ he allowed hReach hTrans hSymm hzero
  have hcont (j : J) : Continuous (F ∘ paths j) := hpath (paths j) (hPrefix j)
  exact ⟨F, measurable_of_continuous_comp_countable_paths (fun j => (paths j).toContinuousMap) hcover F hcont,
    h₀, hproj, hcont⟩

/-- Zero winding on based loops makes plane lifts coherent on a
path-connected domain. The lifted paths agree at every common domain point. -/
theorem exists_coherent_torus_pathLift {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    {basis : LatticeBasis} (f : C(A, Torus basis)) (a₀ : A) (e₀ : Plane)
    (he : (e₀ : Torus basis) = f a₀)
    (hzero : ∀ γ : Path a₀ a₀,
      torusLoopWinding basis e₀ ((γ.map f.continuous).cast he he) = 0) :
    ∃ F : A → Plane, F a₀ = e₀ ∧ (fun x => (F x : Torus basis)) = f ∧
      ∀ {a b : A} (γ : Path a b), Continuous (F ∘ γ) := by
  let p : Plane → Torus basis := fun x => (x : Torus basis)
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let e : p ⁻¹' {f a₀} := ⟨e₀, he⟩
  apply exists_coherent_pathLift (p := p) cov f a₀ e
  intro γ
  apply Subtype.ext
  have h := congrArg Subtype.val (hzero γ)
  change liftTorusLoop basis e₀ ((γ.map f.continuous).cast he he) 1 - e₀ = 0 at h
  exact sub_eq_zero.mp h

/-- The coherent plane lift is Borel on a domain covered by countably
many paths. This applies in particular to a connected union of loop images. -/
theorem exists_measurable_coherent_torus_pathLift {A : Type*} [TopologicalSpace A]
    [T2Space A] [PathConnectedSpace A] [MeasurableSpace A] [BorelSpace A]
    {J : Type*} [Countable J] (paths : J → C(I, A)) (hcover : ∀ x : A, ∃ j t, paths j t = x)
    {basis : LatticeBasis} (f : C(A, Torus basis)) (a₀ : A) (e₀ : Plane)
    (he : (e₀ : Torus basis) = f a₀)
    (hzero : ∀ γ : Path a₀ a₀,
      torusLoopWinding basis e₀ ((γ.map f.continuous).cast he he) = 0) :
    ∃ F : A → Plane, Measurable F ∧ F a₀ = e₀ ∧ (fun x => (F x : Torus basis)) = f ∧
      ∀ {a b : A} (γ : Path a b), Continuous (F ∘ γ) := by
  obtain ⟨F, hF, hproj, hpath⟩ := exists_coherent_torus_pathLift f a₀ e₀ he hzero
  refine ⟨F, measurable_of_continuous_comp_countable_paths paths hcover F ?_, hF, hproj, hpath⟩
  intro j
  let γ : Path (paths j 0) (paths j 1) := ⟨paths j, rfl, rfl⟩
  exact hpath γ

end MinMax.FlatTorus
