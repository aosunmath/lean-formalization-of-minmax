import MinMax.VolumeSpectrum.EquivariantSphere
import MinMax.VolumeSpectrum.StratifiedCover
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sphere map for ordered strata

A rank and a block dimension assign consecutive coordinates to each stratum.
A rank drop along strict comparisons makes the blocks orthogonal on overlaps.
-/

namespace MinMax.EquivariantSphere

open Set Function
open scoped BigOperators RealInnerProductSpace

variable {p q d : ℕ}

/-- The coordinates numbered from q - d through q - 1, with zero-based indexing. -/
private def blockIndex (hqd : d ≤ q) (hqp : q ≤ p) : Fin d ↪ Fin p where
  toFun j := ⟨q - d + j.val, by have := j.isLt; omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private def blockValue (v : EuclideanSpace ℝ (Fin d)) (k : Fin p) (q : ℕ) : ℝ :=
  if hk : q - d ≤ k.val ∧ k.val < q then v ⟨k.val - (q - d), by omega⟩ else 0

private def blockLinearMap (p q d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun v := WithLp.toLp 2 fun k => blockValue v k q
  map_add' v w := by
    ext k
    change blockValue (v + w) k q = blockValue v k q + blockValue w k q
    unfold blockValue
    split_ifs <;> simp
  map_smul' r v := by
    ext k
    change blockValue (r • v) k q = r * blockValue v k q
    unfold blockValue
    split_ifs <;> simp

private theorem blockValue_at_index (hqd : d ≤ q) (hqp : q ≤ p)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    blockValue v (blockIndex hqd hqp j) q = v j := by
  have hj : q - d ≤ (blockIndex hqd hqp j).val ∧ (blockIndex hqd hqp j).val < q := by
    change q - d ≤ q - d + j.val ∧ q - d + j.val < q
    have := j.isLt
    omega
  unfold blockValue
  rw [dite_eq_left hj]
  exact congrArg (fun i : Fin d => v i) (Fin.ext (by
    change q - d + j.val - (q - d) = j.val
    omega))

private noncomputable def blockIsometry (hqd : d ≤ q) (hqp : q ≤ p) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) := by
  refine (blockLinearMap p q d).isometryOfInner fun v w => ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (∑ k : Fin p, ⟪blockValue v k q, blockValue w k q⟫) = ∑ j : Fin d, ⟪v j, w j⟫
  let e := blockIndex hqd hqp
  calc
    _ = ∑ k ∈ Finset.univ.map e, ⟪blockValue v k q, blockValue w k q⟫ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hnot : ¬ (q - d ≤ k.val ∧ k.val < q) := by
        intro h
        let j : Fin d := ⟨k.val - (q - d), by omega⟩
        apply hk
        refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change q - d + (k.val - (q - d)) = k.val
        omega
      rw [blockValue, dite_eq_right hnot, inner_zero_left]
    _ = ∑ j : Fin d, ⟪v j, w j⟫ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => by
        change ⟪blockValue v (blockIndex hqd hqp j) q,
          blockValue w (blockIndex hqd hqp j) q⟫ = _
        rw [blockValue_at_index, blockValue_at_index]

private theorem blockIsometry_apply_eq_zero (hqd : d ≤ q) (hqp : q ≤ p)
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin p) (hk : ¬ (q - d ≤ k.val ∧ k.val < q)) :
    blockIsometry hqd hqp v k = 0 := by
  change blockValue v k q = 0
  rw [blockValue, dite_eq_right hk]

private theorem inner_blockIsometry_of_le {q' d' : ℕ}
    (hd : d ≤ q) (hp : q ≤ p) (hd' : d' ≤ q') (hp' : q' ≤ p) (hsep : q + d' ≤ q')
    (v : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d')) :
    ⟪blockIsometry hd hp v, blockIsometry hd' hp' w⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < q
  · rw [blockIsometry_apply_eq_zero hd' hp' w k (by omega), inner_zero_right]
  · rw [blockIsometry_apply_eq_zero hd hp v k (by omega), inner_zero_left]

universe u

/-- Given odd unit maps on closed pieces of a finite ordered stratification,
assemble a global odd map to the unit sphere in p coordinates. Strict label
comparisons must free at least the dimension of the higher block. -/
theorem exists_odd_unit_map_of_strata {X I : Type*} {Y : Type u}
    [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    [Fintype I] [PartialOrder I] {π : Y → X} {τ : Y → Y}
    (hπ : Continuous π) (hπclosed : IsClosedMap π)
    (hτ : Continuous τ) (hinv : Involutive τ) (hproj : ∀ y, π (τ y) = π y)
    (label : X → I) (hclosed : ∀ i, IsClosed {x | i ≤ label x})
    (rank dim : I → ℕ) (hdim : ∀ i, dim i ≤ rank i) (hrank : ∀ i, rank i ≤ p)
    (hdrop : ∀ i j, i < j → rank i + dim j ≤ rank j)
    (hlocal : ∀ i (K : Set X), IsClosed K → (∀ x ∈ K, label x = i) →
      ∃ f : C(π ⁻¹' K, EuclideanSpace ℝ (Fin (dim i))), (∀ y, ‖f y‖ = 1) ∧
        ∀ y : π ⁻¹' K, f ⟨τ y.val, by
          change π (τ y.val) ∈ K
          rw [hproj]
          exact y.property⟩ = -f y) :
    ∃ F : Y → EuclideanSpace ℝ (Fin p), Continuous F ∧
      (∀ y, ‖F y‖ = 1) ∧ ∀ y, F (τ y) = -F y := by
  classical
  let hasMap (i : I) (U : Set X) : Prop :=
    ∃ f : Y → EuclideanSpace ℝ (Fin (dim i)), ContinuousOn f (π ⁻¹' U) ∧
      (∀ y, π y ∈ U → ‖f y‖ = 1) ∧ ∀ y, f (τ y) = -f y
  have hempty (i : I) : hasMap i ∅ :=
    ⟨fun _ => 0, continuous_const.continuousOn, fun _ h => h.elim, fun _ => neg_zero.symm⟩
  have hmono (i : I) {U V : Set X} (hUV : U ⊆ V) (hV : hasMap i V) : hasMap i U := by
    obtain ⟨f, hcont, hunit, hodd⟩ := hV
    exact ⟨f, hcont.mono (preimage_mono hUV), fun y hy => hunit y (hUV hy), hodd⟩
  have hneighborhood (i : I) (K : Set X) (hK : IsClosed K) (hKl : ∀ x ∈ K, label x = i) :
      ∃ V, IsOpen V ∧ K ⊆ V ∧ hasMap i V := by
    obtain ⟨f, hunit, hodd⟩ := hlocal i K hK hKl
    let : TietzeExtension.{u, 0} (EuclideanSpace ℝ (Fin (dim i))) :=
      TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin (dim i) => ℝ))
    obtain ⟨U, hUo, hKU, g, hgc, hgu, hgo, _⟩ :=
      exists_odd_unit_extension hπ hπclosed hτ hinv hproj hK f hunit hodd
    exact ⟨U, hUo, hKU, g, hgc, hgu, hgo⟩
  obtain ⟨U, hU, _, hdisj, hcover⟩ :=
    exists_stratified_openCover label hclosed hasMap hempty hmono hneighborhood
  choose f hfcont hfunit hfodd using fun i => (hU i).2
  let incl (i : I) := blockIsometry (hdim i) (hrank i)
  refine exists_odd_unit_map_of_local hπ hproj U (fun i => (hU i).1) hcover
    (fun i y => incl i (f i y))
    (fun i => (incl i).continuous.comp_continuousOn (hfcont i))
    (fun i y hy => ((incl i).norm_map _).trans (hfunit i y hy)) ?_ ?_
  · intro i y _
    rw [hfodd i y, map_neg]
  · intro i j hne y hi hj
    have hcomp : i ≤ j ∨ j ≤ i := by
      by_contra! h
      exact (Set.disjoint_left.mp (hdisj i j h.1 h.2)) (subset_closure hi) (subset_closure hj)
    rcases hcomp with hij | hji
    · exact inner_blockIsometry_of_le (hdim i) (hrank i) (hdim j) (hrank j)
        (hdrop i j (hij.lt_of_ne hne)) (f i y) (f j y)
    · rw [real_inner_comm]
      exact inner_blockIsometry_of_le (hdim j) (hrank j) (hdim i) (hrank i)
        (hdrop j i (hji.lt_of_ne hne.symm)) (f j y) (f i y)

end MinMax.EquivariantSphere
