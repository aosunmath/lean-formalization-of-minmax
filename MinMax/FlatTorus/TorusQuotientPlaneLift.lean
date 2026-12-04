import MinMax.FlatTorus.EuclideanCrystallographicTheorem
import MinMax.FlatTorus.EuclideanOrbitDistance
import MinMax.FlatTorus.TorusIsometryAffine

/-! # Lifting finite isometric torus quotients to discrete cocompact plane groups -/

namespace MinMax.FlatTorus

open Function Metric Set Topology

variable {G : Type*} [Group G] {basis : LatticeBasis} [MulAction G (Torus basis)]

/-- The plane affine isometries that lift some element of the torus action. -/
def torusPlaneLiftGroup : Subgroup EuclideanPlaneIsometry where
  carrier := {F | ∃ g : G, ∀ x : Plane, (F x : Torus basis) = g • (x : Torus basis)}
  one_mem' := ⟨1, fun x => (one_smul G (x : Torus basis)).symm⟩
  mul_mem' := by
    rintro F H ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g * h, fun x => ?_⟩
    change (F (H x) : Torus basis) = (g * h) • (x : Torus basis)
    rw [hg, hh, mul_smul]
  inv_mem' := by
    rintro F ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    have h := congrArg (fun q : Torus basis => g⁻¹ • q) (hg (F.symm x))
    rw [F.apply_symm_apply, inv_smul_smul] at h
    exact h.symm

/-- The projected plane lift group has the given torus orbit relation. -/
theorem torusPlaneLiftGroup_orbitRel_iff
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) (x y : Plane) :
    letI := euclideanPlaneMulAction (torusPlaneLiftGroup (G := G) (basis := basis))
    MulAction.orbitRel (torusPlaneLiftGroup (G := G) (basis := basis)) Plane x y ↔
      MulAction.orbitRel G (Torus basis) (x : Torus basis) (y : Torus basis) := by
  let Γ := torusPlaneLiftGroup (G := G) (basis := basis)
  let _ := euclideanPlaneMulAction Γ
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨g, hg⟩ := F.property
    exact ⟨g, (hg y).symm.trans (congrArg (fun v : Plane => (v : Torus basis)) hF)⟩
  · rintro ⟨g, hg⟩
    let f : Torus basis ≃ᵢ Torus basis := ⟨MulAction.toPerm g, hIso g⟩
    obtain ⟨F, hF, hLift⟩ := exists_affineIsometry_lift_torusIsometry f y x hg.symm
    exact ⟨⟨F, g, hLift⟩, hF⟩

/-- The topological orbit quotient is unchanged under lifting the action to the plane. -/
noncomputable def torusPlaneLiftGroupOrbitHomeomorph
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) :
    letI := euclideanPlaneMulAction (torusPlaneLiftGroup (G := G) (basis := basis))
    MulAction.orbitRel.Quotient (torusPlaneLiftGroup (G := G) (basis := basis)) Plane ≃ₜ TorusOrbit G basis := by
  let Γ := torusPlaneLiftGroup (G := G) (basis := basis)
  let _ := euclideanPlaneMulAction Γ
  let p : Plane → Torus basis := fun x => x
  let source := MulAction.orbitRel.Quotient Γ Plane
  let target := TorusOrbit G basis
  let f : source → target := Quotient.map' p (fun x y => (torusPlaneLiftGroup_orbitRel_iff hIso x y).mp)
  have hInjective : Injective f := by
    intro u v h
    induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y =>
        exact Quotient.sound ((torusPlaneLiftGroup_orbitRel_iff hIso x y).mpr (Quotient.exact h))
  have hp := QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup
  have hSurjective : Surjective f := by
    intro v
    induction v using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x, rfl⟩ := hp.surjective y
      exact ⟨Quotient.mk'' x, rfl⟩
  let e : source ≃ target := Equiv.ofBijective f ⟨hInjective, hSurjective⟩
  have hContinuous : Continuous f := continuous_quot_map
    (fun x y => (torusPlaneLiftGroup_orbitRel_iff hIso x y).mp) hp.continuous
  refine ⟨e, hContinuous, ?_⟩
  have hTarget : IsQuotientMap (f ∘ (Quotient.mk'' : Plane → source)) := isQuotientMap_quotient_mk'.comp hp
  apply hTarget.continuous_iff.mpr
  have hComp : e.symm ∘ (f ∘ (Quotient.mk'' : Plane → source)) = Quotient.mk'' :=
    funext fun x => e.symm_apply_apply (Quotient.mk'' x)
  change Continuous (e.symm ∘ (f ∘ (Quotient.mk'' : Plane → source)))
  rw [hComp]
  exact continuous_quot_mk

/-- The plane lift group of a finite torus action is discrete. -/
theorem isDiscrete_torusPlaneLiftGroup_frameImages [Finite G] :
    IsDiscrete (range fun g : torusPlaneLiftGroup (G := G) (basis := basis) => euclideanPlaneFrameImages g.val) := by
  let p : (Fin 3 → Plane) → Fin 3 → Torus basis := fun x i => x i
  let S : Set (Fin 3 → Torus basis) := range fun g : G => fun i => g • (euclideanPlaneFrame i : Torus basis)
  have hCont : Continuous p := continuous_pi fun i =>
    (QuotientAddGroup.continuous_mk : Continuous (fun x : Plane => (x : Torus basis))).comp (continuous_apply i)
  obtain ⟨r, hr, hLocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  have hDiscrete (z : Fin 3 → Torus basis) : IsDiscrete (p ⁻¹' {z}) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro u hu
    refine ⟨ball u r, isOpen_ball, ?_⟩
    ext v
    constructor
    · rintro ⟨hvBall, hv⟩
      apply mem_singleton_iff.mpr
      funext i
      have hNear := (dist_pi_lt_iff hr).mp (mem_ball.mp hvBall) i
      have hEq : (v i : Torus basis) = (u i : Torus basis) :=
        congrFun ((mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hu).symm) i
      apply edist_eq_zero.mp
      rw [← hLocal _ _ hNear, hEq, edist_self]
    · rintro rfl
      exact ⟨mem_ball_self hr, hu⟩
  have hPreimage : IsDiscrete (p ⁻¹' S) :=
    (Set.finite_range _).isDiscrete.preimage' hCont.continuousOn hDiscrete
  refine hPreimage.mono ?_
  rintro _ ⟨F, rfl⟩
  obtain ⟨g, hg⟩ := F.property
  exact ⟨g, funext fun i => (hg (euclideanPlaneFrame i)).symm⟩

/-- Every finite isometric torus quotient is the quotient of the plane by a discrete
cocompact subgroup of Euclidean isometries. -/
theorem exists_discrete_cocompact_euclideanPlaneGroup_of_finite_torusAction [Finite G]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) :
    ∃ Γ : Subgroup EuclideanPlaneIsometry,
      IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val) ∧
      letI := euclideanPlaneMulAction Γ
      CompactSpace (MulAction.orbitRel.Quotient Γ Plane) ∧
        Nonempty (MulAction.orbitRel.Quotient Γ Plane ≃ₜ TorusOrbit G basis) := by
  let Γ := torusPlaneLiftGroup (G := G) (basis := basis)
  let _ := euclideanPlaneMulAction Γ
  let e := torusPlaneLiftGroupOrbitHomeomorph hIso
  refine ⟨Γ, isDiscrete_torusPlaneLiftGroup_frameImages, ?_, ⟨e⟩⟩
  exact ⟨by simpa only [image_univ, e.symm.surjective.range_eq] using isCompact_univ.image e.symm.continuous⟩

/-- The finite torus quotient metric is the minimum orbit distance for its plane lift group. -/
theorem isLeast_torusPlaneLiftGroup_orbitDistance [Finite G]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) (x y : Plane) :
    let Γ := torusPlaneLiftGroup (G := G) (basis := basis)
    let A := affineTorusActionOfIsometricMulAction G basis hIso
    letI := A.torusMulAction
    letI := A.orbitMetric
    IsLeast (range fun g : Γ => dist (g.val x) y)
      (dist (torusOrbitProjection G basis (x : Torus basis)) (torusOrbitProjection G basis (y : Torus basis))) := by
  let Γ := torusPlaneLiftGroup (G := G) (basis := basis)
  let A := affineTorusActionOfIsometricMulAction G basis hIso
  let _ := euclideanPlaneMulAction Γ
  have hOriginal := torusPlaneLiftGroup_orbitRel_iff hIso
  have hAction := affineTorusActionOfIsometricMulAction_smul hIso
  exact isLeast_planeOrbitDistances_of_affineProjection Γ A (fun u v => (hOriginal u v).trans (by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, (hAction g (v : Torus basis)).trans hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, (hAction g (v : Torus basis)).symm.trans hg⟩)) x y

end MinMax.FlatTorus
