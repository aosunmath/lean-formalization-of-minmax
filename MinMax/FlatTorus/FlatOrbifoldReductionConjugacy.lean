import MinMax.FlatTorus.FlatOrbifoldConjugacy
import MinMax.FlatTorus.TranslationQuotient

/-! # Independence of the basis of the translation lattice -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function

variable {G : Type*} [Group G] {basis b c : LatticeBasis} (A : AffineTorusAction G basis)

/-- Two choices of basis for the translation lattice give conjugate reduced
actions through the identity map of the covering plane. -/
noncomputable def translationBasisConjugacy
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hc : lattice c = translationPreimage basis A.translationSubgroup) :
    AffineTorusConjugacy (A.pointGroupAction hb) (A.pointGroupAction hc) := by
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  let C := A.pointGroupAction hc
  let _ := B.torusMulAction
  let _ := C.torusMulAction
  have hL : (lattice b).toAddSubgroup = (lattice c).toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (hb.trans hc.symm)
  let e : Torus b ≃+ Torus c := QuotientAddGroup.quotientAddEquivOfEq hL
  have he (x : Plane) : e (x : Torus b) = (x : Torus c) :=
    QuotientAddGroup.quotientAddEquivOfEq_mk hL x
  have heInv (x : Plane) : e.symm (x : Torus c) = (x : Torus b) := by
    rw [← he x, AddEquiv.symm_apply_apply]
  let H : Torus b ≃ₜ Torus c :=
    { toEquiv := e.toEquiv
      continuous_toFun := (QuotientAddGroup.isQuotientMap_mk (lattice b).toAddSubgroup).continuous_iff.mpr
        (show Continuous ((e : Torus b → Torus c) ∘ (fun x : Plane => (x : Torus b))) from by
          simp only [comp_def, he, QuotientAddGroup.continuous_mk])
      continuous_invFun := (QuotientAddGroup.isQuotientMap_mk (lattice c).toAddSubgroup).continuous_iff.mpr
        (show Continuous ((e.symm : Torus c → Torus b) ∘ (fun x : Plane => (x : Torus c))) from by
          simp only [comp_def, heInv, QuotientAddGroup.continuous_mk]) }
  have hReduce (q : Torus basis) : H (A.translationReductionMap hb q) = A.translationReductionMap hc q := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact he x
  refine ⟨MulEquiv.refl _, H, LinearEquiv.refl ℝ Plane, 0, ?_, ?_⟩
  · intro x
    change e (x : Torus b) = ((x + 0 : Plane) : Torus c)
    rw [add_zero]
    exact he x
  · intro L q
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    obtain ⟨z, rfl⟩ := A.surjective_translationReductionMap hb q
    change H ((A.linear.rangeRestrict g) • A.translationReductionMap hb z) =
      (A.linear.rangeRestrict g) • H (A.translationReductionMap hb z)
    rw [← A.translationReductionMap_smul hb g z, hReduce, hReduce, A.translationReductionMap_smul hc]

end MinMax.FlatTorus.AffineTorusAction
