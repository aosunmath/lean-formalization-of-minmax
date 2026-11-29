import MinMax.FlatTorus.Fourier
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Pi

/-!
# Integral coordinates along a primitive lattice vector

Bézout's identity makes a primitive vector the horizontal unit vector
under a linear change of coordinates preserving the integer grid. Its
second coordinate is the lattice determinant against the primitive vector.
-/

namespace MinMax.FlatTorus

open Set

variable {basis : LatticeBasis}

/-- Integer lattice coordinates have greatest common divisor one. -/
def IsPrimitiveLatticeVector (z : lattice basis) : Prop :=
  ((basis.restrictScalars ℤ).repr z 0).natAbs.Coprime ((basis.restrictScalars ℤ).repr z 1).natAbs

private theorem mem_lattice_iff_integer_repr (p : Plane) : p ∈ lattice basis ↔
    ∃ k l : ℤ, basis.repr p 0 = k ∧ basis.repr p 1 = l := by
  rw [lattice, basis.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    exact ⟨k, l, hk.symm, hl.symm⟩
  · rintro ⟨k, l, hk, hl⟩ i
    fin_cases i
    · exact ⟨k, hk.symm⟩
    · exact ⟨l, hl.symm⟩

/-- Bézout coordinates send the primitive vector to `(1,0)` and the lattice
onto the integer grid. -/
theorem exists_primitive_latticeCoordinates (z : lattice basis) (hz : IsPrimitiveLatticeVector z) :
    ∃ L : Plane ≃ₗ[ℝ] (ℝ × ℝ), L (z : Plane) = (1, 0) ∧
      (∀ p : Plane, (L p).2 = detInBasis basis (z : Plane) p) ∧
      ∀ p : Plane, p ∈ lattice basis ↔ ∃ i j : ℤ, L p = ((i : ℝ), (j : ℝ)) := by
  let m := (basis.restrictScalars ℤ).repr z 0
  let n := (basis.restrictScalars ℤ).repr z 1
  let a := Int.gcdA m n
  let b := Int.gcdB m n
  have hGcd : Int.gcd m n = 1 := hz
  have hBez : m * a + n * b = 1 := by
    have h := Int.gcd_eq_gcd_ab m n
    simpa [hGcd, a, b] using h.symm
  have hBezR : (m : ℝ) * a + (n : ℝ) * b = 1 := by exact_mod_cast hBez
  let D : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((a : ℝ) * p.1 + (b : ℝ) * p.2, (m : ℝ) * p.2 - (n : ℝ) * p.1)
      invFun := fun p => ((m : ℝ) * p.1 - (b : ℝ) * p.2, (n : ℝ) * p.1 + (a : ℝ) * p.2)
      left_inv := fun p => by
        apply Prod.ext
        · change (m : ℝ) * ((a : ℝ) * p.1 + (b : ℝ) * p.2) -
            (b : ℝ) * ((m : ℝ) * p.2 - (n : ℝ) * p.1) = p.1
          calc
            _ = ((m : ℝ) * a + (n : ℝ) * b) * p.1 := by ring
            _ = _ := by rw [hBezR, one_mul]
        · change (n : ℝ) * ((a : ℝ) * p.1 + (b : ℝ) * p.2) +
            (a : ℝ) * ((m : ℝ) * p.2 - (n : ℝ) * p.1) = p.2
          calc
            _ = ((m : ℝ) * a + (n : ℝ) * b) * p.2 := by ring
            _ = _ := by rw [hBezR, one_mul]
      right_inv := fun p => by
        apply Prod.ext
        · change (a : ℝ) * ((m : ℝ) * p.1 - (b : ℝ) * p.2) +
            (b : ℝ) * ((n : ℝ) * p.1 + (a : ℝ) * p.2) = p.1
          calc
            _ = ((m : ℝ) * a + (n : ℝ) * b) * p.1 := by ring
            _ = _ := by rw [hBezR, one_mul]
        · change (m : ℝ) * ((n : ℝ) * p.1 + (a : ℝ) * p.2) -
            (n : ℝ) * ((m : ℝ) * p.1 - (b : ℝ) * p.2) = p.2
          calc
            _ = ((m : ℝ) * a + (n : ℝ) * b) * p.2 := by ring
            _ = _ := by rw [hBezR, one_mul]
      map_add' := by
        intro p q
        ext <;> simp <;> ring
      map_smul' := by
        intro r p
        ext <;> simp <;> ring }
  let E := basis.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let L := E.trans D
  have hL (p : Plane) : L p = ((a : ℝ) * basis.repr p 0 + (b : ℝ) * basis.repr p 1,
      (m : ℝ) * basis.repr p 1 - (n : ℝ) * basis.repr p 0) := rfl
  have hm : (m : ℝ) = basis.repr (z : Plane) 0 := basis.restrictScalars_repr_apply ℤ z 0
  have hn : (n : ℝ) = basis.repr (z : Plane) 1 := basis.restrictScalars_repr_apply ℤ z 1
  refine ⟨L, ?_, ?_, fun p => ?_⟩
  · rw [hL, ← hm, ← hn]
    exact Prod.ext (by linarith [mul_comm (a : ℝ) m, mul_comm (b : ℝ) n]) (by ring)
  · intro p
    rw [hL, detInBasis_apply, ← hm, ← hn]
  · constructor
    · intro hp
      obtain ⟨i, j, hi, hj⟩ := (mem_lattice_iff_integer_repr p).mp hp
      exact ⟨a * i + b * j, m * j - n * i, by rw [hL, hi, hj]; push_cast; rfl⟩
    · rintro ⟨i, j, h⟩
      have he : E p = D.symm ((i : ℝ), (j : ℝ)) := by rw [← h]; exact (D.symm_apply_apply (E p)).symm
      apply (mem_lattice_iff_integer_repr p).mpr
      refine ⟨m * i - b * j, n * i + a * j, ?_, ?_⟩
      · have hh := congrArg Prod.fst he
        change basis.repr p 0 = (m : ℝ) * i - (b : ℝ) * j at hh
        push_cast
        exact hh
      · have hh := congrArg Prod.snd he
        change basis.repr p 1 = (n : ℝ) * i + (a : ℝ) * j at hh
        push_cast
        exact hh

end MinMax.FlatTorus
