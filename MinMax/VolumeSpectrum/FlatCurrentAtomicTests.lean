import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Testing finite atomic currents by relative Lipschitz functions -/

namespace MinMax

open Set

variable {X : Type*} [MetricSpace X]

/-- A unit-Lipschitz scalar test can isolate a point from a closed set. -/
theorem exists_lipschitzTest_vanishing_on_closed (S : Set X) (hS : IsClosed S)
    (a : X) (ha : a ∉ S) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ 0 < f a ∧ ∀ x ∈ S, f x = 0 := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hS.isOpen_compl a ha
  let f (x : X) := max (r - dist x a) 0
  have hSub : LipschitzWith 1 (fun x : X => r - dist x a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show r - dist x a - (r - dist y a) = dist y a - dist x a by ring,
      abs_sub_comm]
    simpa only [Real.dist_eq] using (LipschitzWith.dist_left a).dist_le_mul x y
  refine ⟨f, hSub.max_const 0, by simpa [f, hr.le] using hr, ?_⟩
  intro x hx
  have hDist : r ≤ dist x a := le_of_not_gt fun h => hBall h hx
  exact max_eq_right (sub_nonpos.mpr hDist)

/-- The action of a finite integer zero-current on a scalar test. -/
noncomputable def flatCurrentAtomEval (f : X → ℝ) : (X →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun x =>
    { toFun := fun n => n • f x
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }

/-- A finite atomic current vanishes on the Lipschitz tests vanishing on
the relative set exactly when its atoms are supported there. -/
theorem flatCurrentAtomEval_vanishing_iff (S : Set X) (hS : IsClosed S) (d : X →₀ ℤ) :
    (∀ f : X → ℝ, LipschitzWith 1 f → (∀ x ∈ S, f x = 0) → flatCurrentAtomEval f d = 0) ↔
      ∀ a ∉ S, d a = 0 := by
  classical
  constructor
  · intro h a ha
    let T : Set X := S ∪ ↑(d.support.erase a)
    have hT : IsClosed T := hS.union (d.support.erase a).finite_toSet.isClosed
    have haT : a ∉ T := by simp [T, ha]
    obtain ⟨f, hf, hfa, hfT⟩ := exists_lipschitzTest_vanishing_on_closed T hT a haT
    have he := h f hf fun x hx => hfT x (Or.inl hx)
    change (∑ x ∈ d.support, d x • f x) = 0 at he
    rw [Finset.sum_eq_single a ?_ (fun hn => by rw [Finsupp.notMem_support_iff.mp hn, zero_zsmul]),
      zsmul_eq_mul] at he
    · have hd : (d a : ℝ) = 0 := (mul_eq_zero.mp he).resolve_right hfa.ne'
      exact_mod_cast hd
    · exact fun x hx hxa => by rw [hfT x (Or.inr (Finset.mem_erase.mpr ⟨hxa, hx⟩)), zsmul_zero]
  · intro h f _ hf
    change (∑ x ∈ d.support, d x • f x) = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ S
    · rw [hf x hx, zsmul_zero]
    · rw [h x hx, zero_zsmul]

/-- The relative mod-two endpoint equation can be tested using real
Lipschitz functions after subtracting twice a single finite integer current. -/
theorem flatCurrentAtomEval_even_iff (S : Set X) (hS : IsClosed S) (d : X →₀ ℤ) :
    (∃ e : X →₀ ℤ, ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x ∈ S, f x = 0) →
      flatCurrentAtomEval f d = flatCurrentAtomEval f (2 • e)) ↔
      ∀ x ∉ S, (d x : ZMod 2) = 0 := by
  classical
  constructor
  · rintro ⟨e, he⟩ x hx
    have h : (d - 2 • e) x = 0 := (flatCurrentAtomEval_vanishing_iff S hS _).mp
      (fun f hLip hVanish => by rw [map_sub, he f hLip hVanish, sub_self]) x hx
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have heq : d x = e x + e x := by
      simpa only [Finsupp.sub_apply, two_nsmul, Finsupp.add_apply, sub_eq_zero] using h
    exact ⟨e x, by omega⟩
  · intro h
    let e := d.mapRange (fun n : ℤ => n / 2) (by simp)
    refine ⟨e, fun f hLip hVanish => ?_⟩
    have hz := (flatCurrentAtomEval_vanishing_iff S hS (d - 2 • e)).mpr (fun x hx => by
      have hEven : (2 : ℤ) ∣ d x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h x hx)
      change d x - 2 • (d x / 2) = 0
      rw [two_nsmul]
      obtain ⟨n, hn⟩ := hEven
      omega) f hLip hVanish
    rwa [map_sub, sub_eq_zero] at hz

end MinMax
