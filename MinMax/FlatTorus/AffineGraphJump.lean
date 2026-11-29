import MinMax.FlatTorus.FourierGraphBoundary
import MinMax.FlatTorus.TorusAffineThreshold

/-!
# Local jump of an affine Fourier threshold

The affine threshold is a constant minus the affine height on either side of
one of its regular graphs. Its distributional boundary acquires the local
graph jump after the normalized constant-form correction cancels that height.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- Near the integer translate `s + k`, the rounded affine lift is a constant
minus the affine height and the strict-sublevel indicator. The level itself
belongs to the upper value because the indicator is strict. -/
theorem affineThresholdValue_coe_eq_sublevel (z : lattice basis)
    (f : C(Torus basis, ℝ)) (s : ℝ) (p : Plane) (k : ℤ)
    (hlower : (k : ℝ) - 1 < f (p : Torus basis) + latticeHeight z p - s)
    (hupper : f (p : Torus basis) + latticeHeight z p - s < (k : ℝ) + 1) :
    affineThresholdValue z f s (p : Torus basis) =
      (k : ℝ) + 1 - latticeHeight z p -
        if f (p : Torus basis) + latticeHeight z p < s + k then 1 else 0 := by
  rw [affineThresholdValue_coe]
  by_cases hlt : f (p : Torus basis) + latticeHeight z p < s + k
  · have hfloor : ⌊f (p : Torus basis) + latticeHeight z p - s⌋ = k - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hfloor, Int.cast_sub, Int.cast_one]
    simp only [hlt, ↓reduceIte]
    ring
  · have hfloor : ⌊f (p : Torus basis) + latticeHeight z p - s⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [hfloor]
    simp only [hlt, ↓reduceIte, sub_zero]

/-- Distributional boundary of the affine threshold, corrected by the
normalized constant tangent density in its winding direction. -/
noncomputable def correctedAffineThresholdTrace (z : lattice basis)
    (f : C(Torus basis, ℝ)) (s : ℝ) (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) : ℝ :=
  areaDensityBoundary ω hω (affineThresholdDensity z f s) +
    ∫ q, ω q (z : Plane) ∂latticeProbability basis

/-- On a graph box around the integer affine level `s + k`, the corrected
threshold trace is the graph integral with sign opposite to the strict
sublevel indicator. -/
theorem correctedAffineThresholdTrace_eq_localGraphIntegral (z : lattice basis)
    (f : C(Torus basis, ℝ)) (s : ℝ) (k : ℤ) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {a b u v t : ℝ}
    (huv : u ≤ v) (ht : 0 ≤ t) (hg : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 g x)
    (hCell : graphShear g hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b)
    (hRange : ∀ p ∈ Icc (u, -t) (v, t),
      (k : ℝ) - 1 <
          f (latticeGraphChart basis swapAxes g p) +
            latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) - s ∧
        f (latticeGraphChart basis swapAxes g p) +
            latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) - s <
          (k : ℝ) + 1)
    (above below : Bool)
    (hAbove : ∀ p ∈ Icc (u, 0) (v, t), 0 < p.2 →
      (f (latticeGraphChart basis swapAxes g p) +
          latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) < s + k ↔
        above = true))
    (hBelow : ∀ p ∈ Icc (u, -t) (v, 0), p.2 < 0 →
      (f (latticeGraphChart basis swapAxes g p) +
          latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) < s + k ↔
        below = true))
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)))
    (hsupp : tsupport (fun q => ω q) ⊆
      latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) :
    correctedAffineThresholdTrace z f s ω hω =
      -latticeChartOrientation basis swapAxes *
          ((above.toNat : ℝ) - below.toNat) * ∫ x in u..v,
        ω (latticeGraphChart basis swapAxes g (x, 0))
          (latticePlaneLift basis swapAxes (1, deriv g x)) := by
  let L := latticePlaneLift basis swapAxes
  let e := graphShear g hgm
  let H := L ∘ e
  let Q := latticeGraphChart basis swapAxes g
  let S : Set (ℝ × ℝ) := Icc (u, -t) (v, t)
  have hQS (p : ℝ × ℝ) : Q p = (H p : Torus basis) := rfl
  have hAboveValue (p : ℝ × ℝ) (hp : p ∈ Icc (u, 0) (v, t)) (hpos : 0 < p.2) :
      affineThresholdValue z f s (Q p) =
        ((k : ℝ) + 1 - above.toNat) - latticeHeight z (H p) := by
    have hpS : p ∈ S :=
      ⟨⟨hp.1.1, (neg_nonpos.mpr ht).trans hp.1.2⟩, hp.2⟩
    have hExact := affineThresholdValue_coe_eq_sublevel z f s (H p) k
      (by
        have hr := (hRange p hpS).1
        change (k : ℝ) - 1 < f (Q p) + latticeHeight z (H p) - s at hr
        rw [hQS] at hr
        exact hr)
      (by
        have hr := (hRange p hpS).2
        change f (Q p) + latticeHeight z (H p) - s < (k : ℝ) + 1 at hr
        rw [hQS] at hr
        exact hr)
    rw [← hQS] at hExact
    rw [hExact]
    have hInd :
        (if f (Q p) + latticeHeight z (H p) < s + k then (1 : ℝ) else 0) =
          (above.toNat : ℝ) := by
      have hs : f (Q p) + latticeHeight z (H p) < s + k ↔ above = true := by
        simpa only [Q, H, L, e, Function.comp_apply] using hAbove p hp hpos
      cases above <;> simp_all
    rw [hInd]
    ring
  have hBelowValue (p : ℝ × ℝ) (hp : p ∈ Icc (u, -t) (v, 0)) (hneg : p.2 < 0) :
      affineThresholdValue z f s (Q p) =
        ((k : ℝ) + 1 - below.toNat) - latticeHeight z (H p) := by
    have hpS : p ∈ S := ⟨hp.1, ⟨hp.2.1, hp.2.2.trans ht⟩⟩
    have hExact := affineThresholdValue_coe_eq_sublevel z f s (H p) k
      (by
        have hr := (hRange p hpS).1
        change (k : ℝ) - 1 < f (Q p) + latticeHeight z (H p) - s at hr
        rw [hQS] at hr
        exact hr)
      (by
        have hr := (hRange p hpS).2
        change f (Q p) + latticeHeight z (H p) - s < (k : ℝ) + 1 at hr
        rw [hQS] at hr
        exact hr)
    rw [← hQS] at hExact
    rw [hExact]
    have hInd :
        (if f (Q p) + latticeHeight z (H p) < s + k then (1 : ℝ) else 0) =
          (below.toNat : ℝ) := by
      have hs : f (Q p) + latticeHeight z (H p) < s + k ↔ below = true := by
        simpa only [Q, H, L, e, Function.comp_apply] using hBelow p hp hneg
      cases below <;> simp_all
    rw [hInd]
    ring
  have hLocal := integral_affineWeight_mul_exteriorDerivative_eq_localGraphIntegral
    swapAxes hgm huv ht hg hCell z (affineThresholdValue z f s)
    (measurable_affineThresholdValue z f s)
    ((k : ℝ) + 1 - above.toNat) ((k : ℝ) + 1 - below.toNat)
    (fun p hp hpos => by
      simpa only [H, L, e, Q, Function.comp_apply] using hAboveValue p hp hpos)
    (fun p hp hneg => by
      simpa only [H, L, e, Q, Function.comp_apply] using hBelowValue p hp hneg)
    ω hω hsupp
  rw [correctedAffineThresholdTrace, areaDensityBoundary_apply]
  rw [integral_congr_ae ((ae_affineThresholdDensity z f s).mono fun q hq =>
    congrArg (fun r => r * exteriorDerivativeCoefficient ω q) hq)]
  calc
    (∫ q, affineThresholdValue z f s q * exteriorDerivativeCoefficient ω q
        ∂latticeArea basis) + (∫ q, ω q (z : Plane) ∂latticeProbability basis) =
      latticeChartOrientation basis swapAxes *
          (((k : ℝ) + 1 - above.toNat) - ((k : ℝ) + 1 - below.toNat)) *
        ∫ x in u..v, ω (Q (x, 0)) (L (1, deriv g x)) := hLocal
    _ = _ := by
      dsimp only [Q, L]
      ring

/-- If a graph box misses the integer affine level, the strict-sublevel value
is constant there and the corrected trace vanishes on tests supported in the
box. -/
theorem correctedAffineThresholdTrace_eq_zero_of_offLevel (z : lattice basis)
    (f : C(Torus basis, ℝ)) (s : ℝ) (k : ℤ) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {a b u v t : ℝ}
    (huv : u ≤ v) (ht : 0 ≤ t) (hg : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 g x)
    (hCell : graphShear g hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b)
    (hRange : ∀ p ∈ Icc (u, -t) (v, t),
      (k : ℝ) - 1 <
          f (latticeGraphChart basis swapAxes g p) +
            latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) - s ∧
        f (latticeGraphChart basis swapAxes g p) +
            latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) - s <
          (k : ℝ) + 1)
    (side : Bool)
    (hSide : ∀ p ∈ Icc (u, -t) (v, t),
      (f (latticeGraphChart basis swapAxes g p) +
          latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)) < s + k ↔
        side = true))
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)))
    (hsupp : tsupport (fun q => ω q) ⊆
      latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) :
    correctedAffineThresholdTrace z f s ω hω = 0 := by
  rw [correctedAffineThresholdTrace_eq_localGraphIntegral z f s k swapAxes hgm huv ht hg
    hCell hRange side side
    (fun p hp _ => hSide p ⟨⟨hp.1.1, (neg_nonpos.mpr ht).trans hp.1.2⟩, hp.2⟩)
    (fun p hp _ => hSide p ⟨hp.1, ⟨hp.2.1, hp.2.2.trans ht⟩⟩)
    ω hω hsupp]
  simp

end MinMax.FlatTorus
