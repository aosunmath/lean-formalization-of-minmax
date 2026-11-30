import MinMax.FlatTorus.TorusMassAddGroup

/-!
# Combining an orbit of mass-continuous modifications

Summing the orbit of a path makes it invariant and bounds its perimeter by
the sum of the perimeters of its translates.
-/

namespace MinMax.FlatTorus

open Set
open scoped BigOperators

variable {basis : LatticeBasis} {G : Type*} [Group G] [Fintype G]

/-- Summing the translates of a mass path gives an invariant path. Its
perimeter bound is multiplied by the number of translates. -/
theorem exists_torusMass_orbitSum_path
    (ρ : G → FinitePerimeterIndicatorClass basis →+ FinitePerimeterIndicatorClass basis)
    (hMul : ∀ g h z, ρ g (ρ h z) = ρ (g * h) z) (b : FinitePerimeterIndicatorClass basis) (M : ℝ) :
    letI := torusIndicatorMassMetric (basis := basis)
    (∀ g, Isometry (ρ g)) →
    ∀ γ : Path 0 b, (∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤ M) →
      ∃ p : Path 0 (∑ g : G, ρ g b), (∀ g t, ρ g (p t) = p t) ∧
        ∀ t, torusFinitePerimeterClassPerimeter (p t) ≤ (Fintype.card G : ℝ) * M := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  intro hIso γ hγ
  let σ (a : FinitePerimeterIndicatorClass basis) := ∑ g : G, ρ g a
  have hContinuous : Continuous σ := continuous_finsetSum _ (fun g _ => (hIso g).continuous)
  have hZero : σ 0 = 0 := by simp [σ]
  have hInvariant (h : G) (a : FinitePerimeterIndicatorClass basis) : ρ h (σ a) = σ a := by
    change ρ h (∑ g : G, ρ g a) = ∑ g : G, ρ g a
    rw [map_sum]
    simp_rw [hMul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  let p := (γ.map hContinuous).cast hZero.symm rfl
  refine ⟨p, fun g t => hInvariant g (γ t), fun t => ?_⟩
  have hPerimeter (g : G) : torusFinitePerimeterClassPerimeter (ρ g (γ t)) =
      torusFinitePerimeterClassPerimeter (γ t) := by
    rw [torusFinitePerimeterClassPerimeter_eq_dist_zero, torusFinitePerimeterClassPerimeter_eq_dist_zero]
    have h := (hIso g).dist_eq 0 (γ t)
    rwa [(ρ g).map_zero] at h
  change torusFinitePerimeterClassPerimeter (∑ g : G, ρ g (γ t)) ≤ _
  refine (torusFinitePerimeterClassPerimeter_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : G, M := Finset.sum_le_sum (fun g _ => (hPerimeter g).trans_le (hγ t))
    _ = _ := by simp [nsmul_eq_mul]

end MinMax.FlatTorus
