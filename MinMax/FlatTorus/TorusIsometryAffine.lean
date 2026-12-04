import MinMax.FlatTorus.AffineFourier
import MinMax.FlatTorus.TorusPolyhedralSegments
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! # Isometries of flat tori lift to affine isometries -/

namespace MinMax.FlatTorus

open Function unitInterval
open scoped NNReal

private theorem lipschitzWith_planeLift_of_torusIsometry {b c : LatticeBasis}
    (f : Torus b ≃ᵢ Torus c) (F : C(Plane, Plane))
    (hF : ∀ x, (F x : Torus c) = f (x : Torus b)) : LipschitzWith 1 F := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let γ := Path.segment x y
  let U := F.comp γ.toContinuousMap
  have hProjection : LipschitzWith ‖y - x‖₊ (fun t : I => (U t : Torus c)) := by
    have h := f.isometry.lipschitzWith.comp (lipschitzWith_torusSegmentPath (basis := b) x y)
    rw [one_mul] at h
    convert h using 1
    funext t
    exact hF (γ t)
  have h := (lipschitzWith_of_projectedPath c U hProjection).dist_le_mul (0 : I) 1
  have hLength : dist (0 : I) 1 = 1 := by norm_num [Subtype.dist_eq, Real.dist_eq]
  simpa [U, γ, hLength, dist_eq_norm, norm_sub_rev] using h

/-- A flat-torus isometry lifts, with prescribed basepoint lift, to an affine Euclidean
isometry of the universal covering planes. -/
theorem exists_affineIsometry_lift_torusIsometry {b c : LatticeBasis}
    (f : Torus b ≃ᵢ Torus c) (a d : Plane) (h : (d : Torus c) = f (a : Torus b)) :
    ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F a = d ∧ ∀ x, (F x : Torus c) = f (x : Torus b) := by
  let p : Plane → Torus b := fun x => x
  let q : Plane → Torus c := fun x => x
  let covP := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap
  let covQ := (torusProjection_isAddQuotientCoveringMap c).isCoveringMap
  let fP : C(Plane, Torus c) := ⟨f ∘ p, f.isometry.continuous.comp covP.continuous⟩
  let gQ : C(Plane, Torus b) := ⟨f.symm ∘ q, f.symm.isometry.continuous.comp covQ.continuous⟩
  obtain ⟨F, ⟨hFa, hF⟩, _⟩ := covQ.existsUnique_continuousMap_lifts fP a d h
  have hInvBase : p a = gQ d := by
    change p a = f.symm (q d)
    rw [show q d = f (p a) from h, f.symm_apply_apply]
  obtain ⟨H, ⟨hHd, hH⟩, _⟩ := covP.existsUnique_continuousMap_lifts gQ d a hInvBase
  have hFp (x : Plane) : q (F x) = f (p x) := congrFun hF x
  have hHq (x : Plane) : p (H x) = f.symm (q x) := congrFun hH x
  have hHF : LeftInverse H F := by
    have hh : p ∘ (H ∘ F) = p ∘ id := by
      funext x
      simp only [comp_apply, hHq, hFp, f.symm_apply_apply, id_eq]
    have := covP.eq_of_comp_eq (H.continuous.comp F.continuous) continuous_id hh a
      (show H (F a) = a by rw [hFa, hHd])
    exact congrFun this
  have hFH : RightInverse H F := by
    have hh : q ∘ (F ∘ H) = q ∘ id := by
      funext x
      simp only [comp_apply, hFp, hHq, f.apply_symm_apply, id_eq]
    have := covQ.eq_of_comp_eq (F.continuous.comp H.continuous) continuous_id hh d
      (show F (H d) = d by rw [hHd, hFa])
    exact congrFun this
  have hLF := lipschitzWith_planeLift_of_torusIsometry f F hFp
  have hLH := lipschitzWith_planeLift_of_torusIsometry f.symm H hHq
  let E : Plane ≃ᵢ Plane :=
    { toEquiv := ⟨F, H, hHF, hFH⟩
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        have upper := hLF.dist_le_mul x y
        have lower := hLH.dist_le_mul (F x) (F y)
        rw [hHF x, hHF y] at lower
        simp only [NNReal.coe_one, one_mul] at upper lower
        exact le_antisymm upper lower }
  exact ⟨E.toRealAffineIsometryEquiv, hFa, hFp⟩

/-- The linear part of a torus isometry is independent of the plane lift. -/
theorem existsUnique_linearPart_torusIsometry {b c : LatticeBasis}
    (f : Torus b ≃ᵢ Torus c) : ∃! L : Plane ≃ₗᵢ[ℝ] Plane,
      ∀ x : Plane, (L x : Torus c) + f 0 = f (x : Torus b) := by
  obtain ⟨d, hd⟩ := (torusProjection_isAddQuotientCoveringMap c).isOpenQuotientMap.surjective (f 0)
  obtain ⟨F, hF₀, hF⟩ := exists_affineIsometry_lift_torusIsometry f 0 d hd
  have hLinear (x : Plane) : (F.linearIsometryEquiv x : Torus c) + f 0 = f (x : Torus b) := by
    have h := F.map_vadd (0 : Plane) x
    change F (x + 0) = F.linearIsometryEquiv x + F 0 at h
    simpa only [add_zero, hF₀, QuotientAddGroup.mk_add, hd] using
      (congrArg (fun u : Plane => (u : Torus c)) h).symm.trans (hF (x + 0))
  refine ⟨F.linearIsometryEquiv, hLinear, fun M hM => ?_⟩
  let p : Plane → Torus c := fun u => u
  have hEq : p ∘ M = p ∘ F.linearIsometryEquiv := by
    funext x
    exact add_right_cancel ((hM x).trans (hLinear x).symm)
  have he := (torusProjection_isAddQuotientCoveringMap c).isCoveringMap.eq_of_comp_eq
    M.continuous F.linearIsometryEquiv.continuous hEq 0 (by rw [map_zero, map_zero])
  exact LinearIsometryEquiv.ext (congrFun he)

private noncomputable def affineTorusActionWithSmul (G : Type*) [Group G]
    (basis : LatticeBasis) [MulAction G (Torus basis)]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) :
    {A : AffineTorusAction G basis // ∀ g q, A.torusMulAction.smul g q = g • q} := by
  let f (g : G) : Torus basis ≃ᵢ Torus basis :=
    { toEquiv := MulAction.toPerm g
      isometry_toFun := hIso g }
  let L (g : G) := (existsUnique_linearPart_torusIsometry (f g)).exists.choose
  have hL (g : G) (x : Plane) : (L g x : Torus basis) + g • (0 : Torus basis) =
      g • (x : Torus basis) := (existsUnique_linearPart_torusIsometry (f g)).exists.choose_spec x
  have hUnique (g : G) (M : Plane ≃ₗᵢ[ℝ] Plane)
      (hM : ∀ x : Plane, (M x : Torus basis) + g • (0 : Torus basis) = g • (x : Torus basis)) :
      M = L g := (existsUnique_linearPart_torusIsometry (f g)).unique hM (hL g)
  have hMem (g : G) (z : lattice basis) : L g (z : Plane) ∈ lattice basis := by
    have hz := (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) (z : Plane)).mpr z.property
    have h := hL g z
    rw [hz] at h
    exact (QuotientAddGroup.eq_zero_iff _).mp (add_right_cancel (h.trans (zero_add _).symm))
  have hAction (g : G) (q : Torus basis) : mapTorus basis (L g).toLinearMap (hMem g) q +
      g • (0 : Torus basis) = g • q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact hL g x
  let linear : G →* (Plane ≃ₗᵢ[ℝ] Plane) :=
    { toFun := L
      map_one' := (hUnique 1 1 (fun x => by simp)).symm
      map_mul' := by
        intro g k
        symm
        apply hUnique (g * k)
        intro x
        change (L g (L k x) : Torus basis) + (g * k) • (0 : Torus basis) = (g * k) • (x : Torus basis)
        rw [mul_smul, mul_smul]
        calc
          _ = mapTorus basis (L g).toLinearMap (hMem g) ((L k x : Plane) : Torus basis) +
              (mapTorus basis (L g).toLinearMap (hMem g) (k • 0) + g • 0) := by
            rw [hAction g, mapTorus_coe]
            rfl
          _ = _ := by rw [← add_assoc, ← map_add, hL k, hAction g] }
  let A : AffineTorusAction G basis :=
    { linear := linear
      lattice_mem := hMem
      translation := fun g => g • 0
      translation_mul := fun g k => (mul_smul g k (0 : Torus basis)).trans (hAction g (k • 0)).symm }
  exact ⟨A, hAction⟩

/-- An arbitrary isometric action on a flat torus has the affine action model
used in the quotient width formula. -/
noncomputable def affineTorusActionOfIsometricMulAction (G : Type*) [Group G]
    (basis : LatticeBasis) [MulAction G (Torus basis)]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) : AffineTorusAction G basis :=
  (affineTorusActionWithSmul G basis hIso).val

/-- The affine presentation induces the original action on the torus. -/
theorem affineTorusActionOfIsometricMulAction_smul {G : Type*} [Group G]
    {basis : LatticeBasis} [MulAction G (Torus basis)]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) (g : G) (q : Torus basis) :
    (affineTorusActionOfIsometricMulAction G basis hIso).torusMulAction.smul g q = g • q :=
  (affineTorusActionWithSmul G basis hIso).property g q

/-- The affine presentation of a faithful torus action is effective. -/
theorem effective_affineTorusActionOfIsometricMulAction {G : Type*} [Group G]
    {basis : LatticeBasis} [MulAction G (Torus basis)] [FaithfulSMul G (Torus basis)]
    (hIso : ∀ g : G, Isometry (fun x : Torus basis => g • x)) :
    let A := affineTorusActionOfIsometricMulAction G basis hIso
    ∀ g, A.linear g = 1 → A.translation g = 0 → g = 1 := by
  intro A g hL ht
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Torus basis)
  intro q
  rw [one_smul, ← affineTorusActionOfIsometricMulAction_smul hIso g q]
  change A.linearTorus g q + A.translation g = q
  rw [ht, add_zero]
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rw [AffineTorusAction.linearTorus, mapTorus_coe, hL]
    rfl

end MinMax.FlatTorus
