import MinMax.FlatTorus.EuclideanTranslationLattice
import MinMax.FlatTorus.QuotientFilling

/-! # Passing from a plane isometry group to its affine torus quotient -/

namespace MinMax.FlatTorus

open Function Set Topology

variable (Γ : Subgroup EuclideanPlaneIsometry)

/-- The evaluation action of a planar Euclidean isometry subgroup. -/
@[instance_reducible]
def euclideanPlaneMulAction : MulAction Γ Plane where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {b : LatticeBasis} (hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Γ)

include hb in
private theorem torusTranslation_eq_of_euclideanLinearRepresentation_eq {g h : Γ}
    (he : euclideanLinearRepresentation Γ g = euclideanLinearRepresentation Γ h) :
    (g.val 0 : Torus b) = (h.val 0 : Torus b) := by
  let k := g * h⁻¹
  have hk : k ∈ euclideanTranslationSubgroup Γ := by
    change euclideanLinearRepresentation Γ (g * h⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have hTrans := (mem_euclideanTranslationSubgroup_iff Γ k).mp hk
  have hv : k.val 0 ∈ (lattice b).toAddSubgroup := by
    rw [hb, mem_euclideanTranslationVectors, ← hTrans]
    exact k.property
  have hEval : g.val 0 = k.val 0 + h.val 0 := by
    calc
      g.val 0 = k.val (h.val 0) := congrArg (fun a : Γ => a.val 0) (show k * h = g by simp [k]).symm
      _ = k.val 0 + h.val 0 := congrArg (fun a : EuclideanPlaneIsometry => a (h.val 0)) hTrans
  rw [hEval, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hv, zero_add]

include hb in
private theorem euclideanPointGroup_lattice_mem
    (L : (euclideanLinearRepresentation Γ).range) (v : lattice b) : L.val (v : Plane) ∈ lattice b := by
  obtain ⟨g, hg⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective L
  have hL : euclideanLinearRepresentation Γ g = L.val := congrArg Subtype.val hg
  change L.val (v : Plane) ∈ (lattice b).toAddSubgroup
  have hv : (v : Plane) ∈ euclideanTranslationVectors Γ := hb ▸ v.property
  rw [hb, ← hL]
  exact euclideanLinearRepresentation_mem_translationVectors Γ g hv

include hb in
/-- The point group acts affinely on the torus of the translation lattice. -/
noncomputable def euclideanPointGroupTorusAction :
    AffineTorusAction (euclideanLinearRepresentation Γ).range b := by
  let L := euclideanLinearRepresentation Γ
  choose rep hRep using L.rangeRestrict_surjective
  have hLinear (a : L.range) : L (rep a) = a.val := congrArg Subtype.val (hRep a)
  refine
    { linear := L.range.subtype
      lattice_mem := euclideanPointGroup_lattice_mem Γ hb
      translation := fun a => ((rep a).val 0 : Torus b)
      translation_mul := ?_ }
  intro a d
  have he : L (rep (a * d)) = L (rep a * rep d) := by
    rw [map_mul, hLinear (a * d), hLinear a, hLinear d]
    rfl
  rw [torusTranslation_eq_of_euclideanLinearRepresentation_eq Γ hb he]
  change ((rep a * rep d).val 0 : Torus b) =
    mapTorus b a.val.toLinearMap (euclideanPointGroup_lattice_mem Γ hb a) ((rep d).val 0 : Torus b) +
      ((rep a).val 0 : Torus b)
  rw [mapTorus_coe]
  change ((rep a).val ((rep d).val 0) : Torus b) = (a.val ((rep d).val 0) : Torus b) + ((rep a).val 0 : Torus b)
  have h := (rep a).val.map_vadd (0 : Plane) ((rep d).val 0)
  change (rep a).val ((rep d).val 0 + 0) = L (rep a) ((rep d).val 0) + (rep a).val 0 at h
  rw [add_zero, hLinear a] at h
  rw [h, QuotientAddGroup.mk_add]

theorem euclideanPointGroupTorusAction_smul (g : Γ) (x : Plane) :
    letI := (euclideanPointGroupTorusAction Γ hb).torusMulAction
    (euclideanLinearRepresentation Γ).rangeRestrict g • (x : Torus b) = (g.val x : Torus b) := by
  let L := euclideanLinearRepresentation Γ
  let A := euclideanPointGroupTorusAction Γ hb
  let _ := A.torusMulAction
  change A.linearTorus (L.rangeRestrict g) (x : Torus b) + A.translation (L.rangeRestrict g) = (g.val x : Torus b)
  have ht : A.translation (L.rangeRestrict g) = (g.val 0 : Torus b) := by
    exact torusTranslation_eq_of_euclideanLinearRepresentation_eq Γ hb
      (congrArg Subtype.val (L.rangeRestrict_surjective (L.rangeRestrict g)).choose_spec)
  have h := g.val.map_vadd (0 : Plane) x
  change g.val (x + 0) = L g x + g.val 0 at h
  rw [add_zero] at h
  rw [ht, AffineTorusAction.linearTorus, mapTorus_coe, h, QuotientAddGroup.mk_add]
  rfl

/-- Projecting to the translation torus identifies precisely the orbits of the
original plane group with orbits of its affine point group. -/
theorem euclideanPointGroupTorusAction_orbitRel_iff (x y : Plane) :
    letI := euclideanPlaneMulAction Γ
    letI := (euclideanPointGroupTorusAction Γ hb).torusMulAction
    MulAction.orbitRel Γ Plane x y ↔
      MulAction.orbitRel (euclideanLinearRepresentation Γ).range (Torus b) (x : Torus b) (y : Torus b) := by
  let _ := euclideanPlaneMulAction Γ
  let A := euclideanPointGroupTorusAction Γ hb
  let _ := A.torusMulAction
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(euclideanLinearRepresentation Γ).rangeRestrict g,
      (euclideanPointGroupTorusAction_smul Γ hb g y).trans (congrArg (fun z : Plane => (z : Torus b)) hg)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective a
    change (euclideanLinearRepresentation Γ).rangeRestrict g • (y : Torus b) = (x : Torus b) at ha
    rw [euclideanPointGroupTorusAction_smul Γ hb] at ha
    have hLat : x - g.val y ∈ (lattice b).toAddSubgroup := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      rw [QuotientAddGroup.mk_sub, ha, sub_self]
    rw [hb, mem_euclideanTranslationVectors] at hLat
    let k : Γ := ⟨euclideanTranslation (x - g.val y), hLat⟩
    refine ⟨k * g, ?_⟩
    change euclideanTranslation (x - g.val y) (g.val y) = x
    rw [euclideanTranslation_apply, sub_add_cancel]

/-- The orbit space of the plane group is the orbit space of the induced
point group on the translation torus. -/
noncomputable def euclideanPlaneOrbitHomeomorphPointGroupTorusOrbit :
    letI := euclideanPlaneMulAction Γ
    letI := (euclideanPointGroupTorusAction Γ hb).torusMulAction
    MulAction.orbitRel.Quotient Γ Plane ≃ₜ TorusOrbit (euclideanLinearRepresentation Γ).range b := by
  let _ := euclideanPlaneMulAction Γ
  let A := euclideanPointGroupTorusAction Γ hb
  let _ := A.torusMulAction
  let p : Plane → Torus b := fun x => x
  let source := MulAction.orbitRel.Quotient Γ Plane
  let target := TorusOrbit (euclideanLinearRepresentation Γ).range b
  let f : source → target := Quotient.map' p (fun x y =>
    (euclideanPointGroupTorusAction_orbitRel_iff Γ hb x y).mp)
  have hInjective : Injective f := by
    intro u v h
    induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y =>
        exact Quotient.sound ((euclideanPointGroupTorusAction_orbitRel_iff Γ hb x y).mpr (Quotient.exact h))
  have hp := QuotientAddGroup.isQuotientMap_mk (lattice b).toAddSubgroup
  have hSurjective : Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x, rfl⟩ := hp.surjective y
      exact ⟨Quotient.mk'' x, rfl⟩
  let e : source ≃ target := Equiv.ofBijective f ⟨hInjective, hSurjective⟩
  have hContinuous : Continuous f := continuous_quot_map
    (fun x y => (euclideanPointGroupTorusAction_orbitRel_iff Γ hb x y).mp) hp.continuous
  refine ⟨e, hContinuous, ?_⟩
  have hTarget : IsQuotientMap (f ∘ (Quotient.mk'' : Plane → source)) :=
    isQuotientMap_quotient_mk'.comp hp
  apply hTarget.continuous_iff.mpr
  have hComp : e.symm ∘ (f ∘ (Quotient.mk'' : Plane → source)) = Quotient.mk'' :=
    funext fun x => e.symm_apply_apply (Quotient.mk'' x)
  change Continuous (e.symm ∘ (f ∘ (Quotient.mk'' : Plane → source)))
  rw [hComp]
  exact continuous_quot_mk

end MinMax.FlatTorus
