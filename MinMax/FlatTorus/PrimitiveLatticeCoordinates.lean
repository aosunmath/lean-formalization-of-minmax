import MinMax.FlatTorus.Fourier
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Basis.Fin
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

/-- Every nonzero lattice vector is a positive integer multiple of a primitive vector. -/
theorem exists_pos_integer_smul_primitive {z : lattice basis} (hz : z ≠ 0) :
    ∃ (d : ℕ) (e : lattice basis), 0 < d ∧ IsPrimitiveLatticeVector e ∧ (d : ℤ) • e = z := by
  let E : lattice basis ≃ₗ[ℤ] (Fin 2 →₀ ℤ) := (basis.restrictScalars ℤ).repr
  let m := E z 0
  let n := E z 1
  let d := Int.gcd m n
  have hd : 0 < d := by
    by_contra! hd
    have hZero : d = 0 := Nat.eq_zero_of_le_zero hd
    have h := Int.gcd_eq_zero_iff.mp hZero
    apply hz
    apply E.injective
    rw [map_zero]
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left m n
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right m n
  have hGcd : d = d * Int.gcd a b := by
    calc
      d = Int.gcd ((d : ℤ) * a) ((d : ℤ) * b) := congrArg₂ Int.gcd ha hb
      _ = _ := by simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
  have hPrim : Int.gcd a b = 1 := Nat.eq_of_mul_eq_mul_left hd (hGcd.symm.trans (Nat.mul_one d).symm)
  let e := E.symm (Finsupp.single 0 a + Finsupp.single 1 b)
  have hE : E e = Finsupp.single 0 a + Finsupp.single 1 b := E.apply_symm_apply _
  have he₀ : E e 0 = a := by rw [hE]; simp
  have he₁ : E e 1 = b := by rw [hE]; simp
  refine ⟨d, e, hd, ?_, ?_⟩
  · change (E e 0).natAbs.Coprime (E e 1).natAbs
    rw [he₀, he₁]
    exact hPrim
  · apply E.injective
    rw [map_smul]
    ext i
    fin_cases i
    · change (d : ℤ) * E e 0 = m
      rw [he₀, ← ha]
    · change (d : ℤ) * E e 1 = n
      rw [he₁, ← hb]

/-- A primitive lattice vector extends to an ordered basis presenting the
same lattice, with determinant one in the original coordinates. -/
theorem exists_same_lattice_basis_of_primitive (z : lattice basis) (hz : IsPrimitiveLatticeVector z) :
    ∃ B : LatticeBasis, lattice B = lattice basis ∧ B 0 = (z : Plane) ∧ detInBasis basis z (B 1) = 1 := by
  obtain ⟨L, hLz, hDet, hGrid⟩ := exists_primitive_latticeCoordinates z hz
  let B := (Module.Basis.finTwoProd ℝ).map L.symm
  have hB₀ : B 0 = L.symm (1, 0) := by simp [B]
  have hB₁ : B 1 = L.symm (0, 1) := by simp [B]
  have hRepr₀ (p : Plane) : B.repr p 0 = (L p).1 := rfl
  have hRepr₁ (p : Plane) : B.repr p 1 = (L p).2 := rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · ext p
    rw [mem_lattice_iff_integer_repr (basis := B), hGrid, hRepr₀, hRepr₁]
    exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨i, j, Prod.ext hi hj⟩,
      fun ⟨i, j, h⟩ => ⟨i, j, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  · rw [hB₀, ← hLz, LinearEquiv.symm_apply_apply]
  · rw [hB₁, ← hDet, LinearEquiv.apply_symm_apply]

end MinMax.FlatTorus
