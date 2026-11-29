import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Coherent lifts along paths

Trivial monodromy at a chosen lift makes the lifts of paths compatible
at every intersection. The resulting section is continuous along each
path, even when the domain is only path connected.
-/

namespace MinMax

open Function PathConnectedSpace Set Topology unitInterval

variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]

/-- Vanishing monodromy along an allowed family of paths gives a coherent
lift along every path whose prefixes are allowed. The allowed paths may
be a proper subfamily of all paths of the domain. -/
theorem exists_coherent_pathLift_of_allowed {p : E → X} (cov : IsCoveringMap p)
    (f : C(A, X)) (a₀ : A) (e₀ : p ⁻¹' {f a₀})
    (allowed : ∀ {a b : A}, Path a b → Prop)
    (hReach : ∀ b, ∃ γ : Path a₀ b, allowed γ)
    (hTrans : ∀ {a b c : A} {γ : Path a b} {δ : Path b c}, allowed γ → allowed δ → allowed (γ.trans δ))
    (hSymm : ∀ {a b : A} {γ : Path a b}, allowed γ → allowed γ.symm)
    (hLoop : ∀ γ : Path a₀ a₀, allowed γ →
      cov.monodromy (Path.Homotopic.Quotient.mk (γ.map f.continuous)) e₀ = e₀) :
    ∃ F : A → E, F a₀ = e₀.val ∧ p ∘ F = f ∧ ∀ {a b : A} (γ : Path a b),
      (∀ t : I, allowed ((γ.subpath 0 t).cast γ.source.symm rfl)) → Continuous (F ∘ γ) := by
  choose route hRoute using hReach
  let Q {a b : A} (γ : Path a b) := Path.Homotopic.Quotient.mk (γ.map f.continuous)
  have hQ {a b c : A} (γ : Path a b) (δ : Path b c) : Q (γ.trans δ) = (Q γ).trans (Q δ) := by
    dsimp only [Q]
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
  have hind {b : A} {γ δ : Path a₀ b} (hγ : allowed γ) (hδ : allowed δ) :
      cov.monodromy (Q γ) e₀ = cov.monodromy (Q δ) e₀ := by
    apply (cov.monodromy_bijective (Q δ.symm)).injective
    rw [← cov.monodromy_trans_apply, ← cov.monodromy_trans_apply, ← hQ, ← hQ]
    exact (hLoop _ (hTrans hγ (hSymm hδ))).trans (hLoop _ (hTrans hδ (hSymm hδ))).symm
  let L (a : A) : p ⁻¹' {f a} := cov.monodromy (Q (route a)) e₀
  have hL {a b : A} (γ : Path a b) (hγ : allowed γ) : L b = cov.monodromy (Q γ) (L a) := by
    change cov.monodromy (Q (route b)) e₀ = cov.monodromy (Q γ) (cov.monodromy (Q (route a)) e₀)
    rw [← cov.monodromy_trans_apply, ← hQ]
    exact hind (hRoute b) (hTrans (hRoute a) hγ)
  let F (a : A) := (L a).val
  refine ⟨F, congrArg Subtype.val (hLoop (route a₀) (hRoute a₀)), funext fun a => (L a).property, ?_⟩
  intro a b γ hPrefix
  let γ' := γ.map f.continuous
  let Γ := cov.liftPath γ' (L a).val (γ'.source.trans (L a).property.symm)
  let Γp : Path (L a).val (Γ 1) := ⟨Γ, cov.liftPath_zero _ _ _, rfl⟩
  have hΓ : p ∘ Γ = γ' := cov.liftPath_lifts _ _ _
  have he : F ∘ γ = Γ := by
    funext t
    let δ : Path a (γ t) := (γ.subpath 0 t).cast γ.source.symm rfl
    let δ' := δ.map f.continuous
    let Γs := (Γp.subpath 0 t).toContinuousMap
    have hs : Γs = cov.liftPath δ' (L a).val (δ'.source.trans (L a).property.symm) := by
      apply (cov.eq_liftPath_iff' _).mpr
      constructor
      · funext s
        change p (Γ (Icc.convexComb 0 t s)) = f (γ (Icc.convexComb 0 t s))
        exact congrFun hΓ (Icc.convexComb 0 t s)
      · change Γp (Icc.convexComb 0 t 0) = (L a).val
        exact (congrArg Γp (Icc.convexComb_zero 0 t)).trans Γp.source
    have hLt : (L (γ t)).val = cov.liftPath δ' (L a).val (δ'.source.trans (L a).property.symm) 1 :=
      congrArg Subtype.val (hL δ (hPrefix t))
    change (L (γ t)).val = Γ t
    rw [hLt, ← hs]
    exact (Γp.subpath 0 t).target
  rw [he]
  exact Γ.continuous

/-- A map from a path-connected space with trivial monodromy at one
lift has a lift that is continuous along every path. -/
theorem exists_coherent_pathLift [PathConnectedSpace A] {p : E → X} (cov : IsCoveringMap p)
    (f : C(A, X)) (a₀ : A) (e₀ : p ⁻¹' {f a₀})
    (hLoop : ∀ γ : Path a₀ a₀,
      cov.monodromy (Path.Homotopic.Quotient.mk (γ.map f.continuous)) e₀ = e₀) :
    ∃ F : A → E, F a₀ = e₀.val ∧ p ∘ F = f ∧ ∀ {a b : A} (γ : Path a b), Continuous (F ∘ γ) := by
  let allowed : ∀ {a b : A}, Path a b → Prop := fun _ => True
  obtain ⟨F, h₀, he, hpath⟩ := exists_coherent_pathLift_of_allowed cov f a₀ e₀ allowed
    (fun b => ⟨somePath a₀ b, trivial⟩) (fun _ _ => trivial) (fun _ => trivial) (fun γ _ => hLoop γ)
  exact ⟨F, h₀, he, fun γ => hpath γ (fun _ => trivial)⟩

/-- A function continuous along a countable cover by compact paths is
Borel measurable. -/
theorem measurable_of_continuous_comp_countable_paths [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace E] [BorelSpace E]
    {J : Type*} [Countable J] (paths : J → C(I, A))
    (hcover : ∀ x : A, ∃ j t, paths j t = x) (F : A → E)
    (hF : ∀ j, Continuous (F ∘ paths j)) : Measurable F := by
  intro s hs
  let S (j : J) := range (paths j)
  let R (j : J) := ((fun x : S j => F x.val) ⁻¹' s)
  have hS (j : J) : MeasurableSet (S j) := (isCompact_range (paths j).continuous).isClosed.measurableSet
  have hR (j : J) : MeasurableSet (R j) := by
    have hq : IsQuotientMap (rangeFactorization (paths j)) := .of_surjective_continuous
      rangeFactorization_surjective ((paths j).continuous.subtype_mk _)
    have hc : Continuous (fun x : S j => F x.val) := hq.continuous_iff.mpr (hF j)
    exact hc.measurable hs
  have hEq : F ⁻¹' s = ⋃ j, Subtype.val '' R j := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, t, ht⟩ := hcover x
      exact mem_iUnion.mpr ⟨j, ⟨⟨x, ⟨t, ht⟩⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [hEq]
  exact MeasurableSet.iUnion fun j => (MeasurableEmbedding.subtype_coe (hS j)).measurableSet_image' (hR j)

end MinMax
