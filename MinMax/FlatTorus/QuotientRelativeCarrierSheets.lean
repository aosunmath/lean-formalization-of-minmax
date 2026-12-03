import MinMax.FlatTorus.QuotientRelativeMeasurableArc
import MinMax.FlatTorus.TorusCountableCarrierParity

/-! # Independence of the representative sheet of a rectifiable carrier -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Two finite-length rectifiable carriers which each choose one point per
orbit over the same regular quotient set give the same relative flat class. -/
theorem projectRelativeCarrier_eq_of_regular_sheet_choices {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hLS : (μH[1] : Measure (Torus basis)) S < ∞) (hLT : (μH[1] : Measure (Torus basis)) T < ∞)
    {z w : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z)
    (hw : HasTorusRectifiableCarrierClass T w) :
    letI := A.torusMulAction
    Set.InjOn (torusOrbitProjection G basis) S → Set.InjOn (torusOrbitProjection G basis) T →
    torusOrbitProjection G basis '' S = torusOrbitProjection G basis '' T →
    torusOrbitProjection G basis '' S ⊆ A.regularOrbitLocus →
    A.projectRelativePolyhedralOneCompletion z = A.projectRelativePolyhedralOneCompletion w := by
  let _ := A.torusMulAction
  intro hInjS hInjT hImage hRegular
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let e (g : G) := A.smulHomeomorph g
  let P (g : G) := S ∩ e g ⁻¹' T
  let Q (g : G) := e g '' P g
  have hP (g : G) : MeasurableSet (P g) := hS.inter (hT.preimage (e g).continuous.measurable)
  have hQ (g : G) : MeasurableSet (Q g) := (e g).toMeasurableEquiv.measurableSet_image.mpr (hP g)
  have hPS (g : G) : P g ⊆ S := inter_subset_left
  have hQT (g : G) : Q g ⊆ T := by rintro y ⟨x, hx, rfl⟩; exact hx.2
  have hOrbit (g : G) (x : Torus basis) : q (e g x) = q x := A.torusOrbitProjection_affine g x
  have hDisP : Pairwise (Disjoint on P) := by
    intro g h hne
    apply disjoint_left.mpr
    intro x hx hy
    have hEq := hInjT hx.2 hy.2 ((hOrbit g x).trans (hOrbit h x).symm)
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x (hRegular (mem_image_of_mem q hx.1))
    have hFix : h⁻¹ * g ∈ MulAction.stabilizer G x := by
      change (h⁻¹ * g) • x = x
      rw [mul_smul, show g • x = h • x from hEq, inv_smul_smul]
    rw [hStab, Subgroup.mem_bot] at hFix
    exact hne (inv_mul_eq_one.mp hFix).symm
  have hDisQ : Pairwise (Disjoint on Q) := by
    intro g h hne
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hEq : q x = q y := (hOrbit g x).symm.trans ((congrArg q he).symm.trans (hOrbit h y))
    obtain rfl := hInjS hx.1 hy.1 hEq
    exact disjoint_left.mp (hDisP hne) hx hy
  have hLift (x : Torus basis) (hx : x ∈ S) : ∃ g, e g x ∈ T := by
    have hqx : q x ∈ q '' T := hImage ▸ mem_image_of_mem q hx
    obtain ⟨y, hy, he⟩ := hqx
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • x = y at hg
    exact ⟨g, show g • x ∈ T by rwa [hg]⟩
  have hUC : (⋃ g, P g) = S := by
    apply subset_antisymm (iUnion_subset hPS)
    intro x hx
    obtain ⟨g, hg⟩ := hLift x hx
    exact mem_iUnion.mpr ⟨g, hx, hg⟩
  have hUQ : (⋃ g, Q g) = T := by
    apply subset_antisymm (iUnion_subset hQT)
    intro y hy
    have hqy : q y ∈ q '' S := hImage.symm ▸ mem_image_of_mem q hy
    obtain ⟨x, hx, he⟩ := hqy
    obtain ⟨g, hg⟩ := Quotient.exact he.symm
    change g • x = y at hg
    exact mem_iUnion.mpr ⟨g, x, ⟨hx, show g • x ∈ T by rwa [hg]⟩, hg⟩
  have hPL (g : G) : μ (P g) < ∞ := (measure_mono (hPS g)).trans_lt hLS
  have hQL (g : G) : μ (Q g) < ∞ := (measure_mono (hQT g)).trans_lt hLT
  choose u hu _ using fun g => (hz.arcRectifiableCarrier.mono (hPS g)).exists_hasTorusRectifiableCarrierClass
    (hP g) (hPL g)
  let v (g : G) := A.pushAmbientFlatChain g (u g)
  have hv (g : G) : HasTorusRectifiableCarrierClass (Q g) (v g) := A.hasTorusRectifiableCarrierClass_push g (hu g)
  have hSum (B : G → Set (Torus basis)) (h : ∀ g, μ (B g) < ∞) : (∑' g, μ (B g)) < ∞ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun g _ => h g
  have hAEDis (B : G → Set (Torus basis)) (h : Pairwise (Disjoint on B)) : Pairwise (AEDisjoint μ on B) := by
    intro g k hne
    change μ (B g ∩ B k) = 0
    rw [disjoint_iff_inter_eq_empty.mp (h hne), measure_empty]
  have hClassS := hasTorusRectifiableCarrierClass_iUnion_of_pairwise P hP u hu (hSum P hPL) (hAEDis P hDisP)
  have hClassT := hasTorusRectifiableCarrierClass_iUnion_of_pairwise Q hQ v hv (hSum Q hQL) (hAEDis Q hDisQ)
  rw [hUC, tsum_fintype] at hClassS
  rw [hUQ, tsum_fintype] at hClassT
  rw [hz.unique hLS hClassS, hw.unique hLT hClassT, map_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ => (A.projectRelativePolyhedralOneCompletion_push g (u g)).symm

end MinMax.FlatTorus.AffineTorusAction
