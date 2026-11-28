import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension of a conjugation-fixed real form

An antilinear involution splits the underlying real vector space into its
fixed and skew-fixed subspaces. Multiplication by the imaginary unit
identifies the two subspaces.
-/

namespace MinMax

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

private noncomputable def skewAdjointEquivSelfAdjoint : skewAdjoint V ≃ₗ[ℝ] selfAdjoint V := by
  apply LinearEquiv.ofBijective skewAdjoint.negISMul
  constructor
  · intro x y h
    apply Subtype.ext
    simpa only [skewAdjoint.I_smul_neg_I] using
      congrArg (fun a : selfAdjoint V => Complex.I • a.val) h
  · intro x
    refine ⟨⟨Complex.I • x.val, Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr x.property⟩, ?_⟩
    apply Subtype.ext
    change (-Complex.I) • (Complex.I • x.val) = x.val
    simp [smul_smul]

/-- The real dimension of the conjugation-fixed subspace equals the complex
dimension of the original vector space. -/
theorem finrank_selfAdjoint_eq_complex [Module.Finite ℂ V] :
    Module.finrank ℝ (selfAdjoint.submodule ℝ V) = Module.finrank ℂ V := by
  let : Module.Finite ℝ (selfAdjoint V) :=
    inferInstanceAs (Module.Finite ℝ (selfAdjoint.submodule ℝ V))
  let : Module.Finite ℝ (skewAdjoint V) :=
    inferInstanceAs (Module.Finite ℝ (skewAdjoint.submodule ℝ V))
  have h := (StarModule.decomposeProdAdjoint ℝ V).finrank_eq
  rw [Module.finrank_prod, (skewAdjointEquivSelfAdjoint V).finrank_eq, finrank_real_of_complex] at h
  change Module.finrank ℝ (selfAdjoint V) = Module.finrank ℂ V
  omega

end MinMax
