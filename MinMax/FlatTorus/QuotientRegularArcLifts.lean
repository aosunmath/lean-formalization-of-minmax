import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints
import Mathlib.Topology.Order.DenselyOrdered

/-! # Uniqueness of lifts of arcs with regular interiors -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set Topology unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Continuous lifts of the same quotient arc differ by one affine group
element if the interior lies in the free locus. Its endpoints may be singular. -/
theorem existsUnique_affine_smul_of_arc_lifts {γ η : C(I, Torus basis)}
    (hFree : ∀ t ∈ Ioo (0 : I) 1, ∀ g : G, A.smulHomeomorph g (η t) = η t → g = 1) :
    letI := A.torusMulAction
    (∀ t, torusOrbitProjection G basis (γ t) = torusOrbitProjection G basis (η t)) →
    ∃! g : G, ∀ t, γ t = A.smulHomeomorph g (η t) := by
  let _ := A.torusMulAction
  intro hOrbit
  let D := Ioo (0 : I) 1
  let S (g : G) : Set I := {t | γ t = g • η t}
  have hClosed (g : G) : IsClosed (S g) :=
    isClosed_eq γ.continuous ((A.smulHomeomorph g).continuous.comp η.continuous)
  have hCover (t : I) : ∃ g, t ∈ S g := by
    have h : MulAction.orbitRel G (Torus basis) (γ t) (η t) := Quotient.exact' (hOrbit t)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact ⟨g, hg.symm⟩
  have hUnique {t : I} (ht : t ∈ D) {g k : G} (hg : t ∈ S g) (hk : t ∈ S k) : g = k := by
    change γ t = g • η t at hg
    change γ t = k • η t at hk
    have h : (k⁻¹ * g) • η t = η t := by rw [mul_smul, ← hg, hk, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hFree t ht (k⁻¹ * g) h)).symm
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm : m ∈ D := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  obtain ⟨g, hg⟩ := hCover m
  let T := ⋃ k : {k : G // k ≠ g}, S k.val
  have hT : IsClosed T := isClosed_iUnion_of_finite fun k => hClosed k.val
  have hDT : D ⊆ S g ∪ T := by
    intro t _
    obtain ⟨k, hk⟩ := hCover t
    by_cases he : k = g
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, he⟩, hk⟩)
  have hSep : D ∩ (S g ∩ T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht, htG, htT⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp htT
    exact k.property (hUnique ht hk htG)
  have hPre : IsPreconnected D := isPreconnected_Ioo
  have hDS : D ⊆ S g := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre) _ _ (hClosed g) hT hDT hSep with h | h
    · exact h
    · have he : m ∈ D ∩ (S g ∩ T) := ⟨hm, hg, h hm⟩
      rw [hSep] at he
      exact (notMem_empty _ he).elim
  have hCl : closure D = (univ : Set I) := by
    rw [show D = Ioo (0 : I) 1 from rfl, closure_Ioo zero_ne_one]
    apply eq_univ_of_forall
    intro t
    change 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1
    exact t.property
  have hAll : (univ : Set I) ⊆ S g := hCl ▸ closure_minimal hDS (hClosed g)
  refine ⟨g, fun t => hAll (mem_univ t), fun k hk => ?_⟩
  exact hUnique hm (hk m) hg

end MinMax.FlatTorus.AffineTorusAction
