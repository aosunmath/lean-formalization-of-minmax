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

/-- A map from a path-connected space with trivial monodromy at one
lift has a lift that is continuous along every path. -/
theorem exists_coherent_pathLift [PathConnectedSpace A] {p : E → X} (cov : IsCoveringMap p)
    (f : C(A, X)) (a₀ : A) (e₀ : p ⁻¹' {f a₀})
    (hLoop : ∀ γ : Path a₀ a₀,
      cov.monodromy (Path.Homotopic.Quotient.mk (γ.map f.continuous)) e₀ = e₀) :
    ∃ F : A → E, F a₀ = e₀.val ∧ p ∘ F = f ∧ ∀ {a b : A} (γ : Path a b), Continuous (F ∘ γ) := by
  let Q {a b : A} (γ : Path a b) := Path.Homotopic.Quotient.mk (γ.map f.continuous)
  have hQ {a b c : A} (γ : Path a b) (δ : Path b c) : Q (γ.trans δ) = (Q γ).trans (Q δ) := by
    dsimp only [Q]
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
  have hind {b : A} (γ δ : Path a₀ b) : cov.monodromy (Q γ) e₀ = cov.monodromy (Q δ) e₀ := by
    apply (cov.monodromy_bijective (Q δ.symm)).injective
    rw [← cov.monodromy_trans_apply, ← cov.monodromy_trans_apply, ← hQ, ← hQ]
    exact (hLoop (γ.trans δ.symm)).trans (hLoop (δ.trans δ.symm)).symm
  let L (a : A) : p ⁻¹' {f a} := cov.monodromy (Q (somePath a₀ a)) e₀
  have hL {a b : A} (γ : Path a b) : L b = cov.monodromy (Q γ) (L a) := by
    change cov.monodromy (Q (somePath a₀ b)) e₀ = cov.monodromy (Q γ) (cov.monodromy (Q (somePath a₀ a)) e₀)
    rw [← cov.monodromy_trans_apply, ← hQ]
    exact hind _ _
  let F (a : A) := (L a).val
  refine ⟨F, congrArg Subtype.val (hLoop (somePath a₀ a₀)), funext fun a => (L a).property, ?_⟩
  intro a b γ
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
      congrArg Subtype.val (hL δ)
    change (L (γ t)).val = Γ t
    rw [hLt, ← hs]
    exact (Γp.subpath 0 t).target
  rw [he]
  exact Γ.continuous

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
