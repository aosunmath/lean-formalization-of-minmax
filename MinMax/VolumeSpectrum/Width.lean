import Mathlib.Basic.ENNReal.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# The order-theoretic definition of a width

The geometric realization of a sweepout system supplies the cycle mass, the
parameter spaces, and admissibility. For the Almgren–Pitts widths, admissibility
includes continuity, no concentration of mass, and cup-power detection.
-/

namespace MinMax

open scoped ENNReal

universe u v w

/-- Families of cycles with a mass and an admissibility predicate for each index. -/
structure SweepoutSystem (Cycle : Type u) where
  Family : Type v
  Parameter : Family → Type w
  slice (family : Family) : Parameter family → Cycle
  mass : Cycle → ℝ≥0∞
  admissible : ℕ → Family → Prop

namespace SweepoutSystem

variable {Cycle : Type u} (S : SweepoutSystem.{u, v, w} Cycle)

/-- The supremum of the masses of the slices in a family. -/
noncomputable def maxMass (family : S.Family) : ℝ≥0∞ :=
  ⨆ x : S.Parameter family, S.mass (S.slice family x)

/-- The infimum of maximal masses of admissible families at index `p`. -/
noncomputable def width (p : ℕ) : ℝ≥0∞ :=
  ⨅ family : {family // S.admissible p family}, S.maxMass family

theorem maxMass_le_iff {family : S.Family} {bound : ℝ≥0∞} :
    S.maxMass family ≤ bound ↔ ∀ x, S.mass (S.slice family x) ≤ bound :=
  iSup_le_iff

theorem width_le_of_admissible {p : ℕ} {family : S.Family}
    (h : S.admissible p family) : S.width p ≤ S.maxMass family :=
  iInf_le (fun f : {f // S.admissible p f} => S.maxMass f) ⟨family, h⟩

theorem le_width {p : ℕ} {bound : ℝ≥0∞}
    (h : ∀ family, S.admissible p family → bound ≤ S.maxMass family) :
    bound ≤ S.width p :=
  le_iInf fun family => h family family.property

theorem width_le_width {p q : ℕ}
    (h : ∀ family, S.admissible q family → S.admissible p family) :
    S.width p ≤ S.width q :=
  S.le_width fun family hq => S.width_le_of_admissible (h family hq)

/-- Compare widths to a second variational problem. Each competitor gives an
upper-bound family, and each admissible family yields a lower-bound competitor. -/
theorem width_eq_iInf_of_competitors {p : ℕ} {Competitor : Type*}
    (cost : Competitor → ℝ≥0∞)
    (upper : ∀ c, ∃ family, S.admissible p family ∧ S.maxMass family ≤ cost c)
    (lower : ∀ family, S.admissible p family → ∃ c, cost c ≤ S.maxMass family) :
    S.width p = ⨅ c, cost c := by
  apply le_antisymm
  · apply le_iInf
    intro c
    obtain ⟨family, hadm, hmass⟩ := upper c
    exact (S.width_le_of_admissible hadm).trans hmass
  · apply S.le_width
    intro family hadm
    obtain ⟨c, hcost⟩ := lower family hadm
    exact (iInf_le cost c).trans hcost

end SweepoutSystem
end MinMax
