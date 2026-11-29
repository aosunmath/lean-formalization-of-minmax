import MinMax.VolumeSpectrum.AntipodalCover
import MinMax.VolumeSpectrum.ProjectiveSignSimplices
import MinMax.VolumeSpectrum.SingularCoverCocycle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Convex.ConvexSpace.Topology

/-!
# Projective cross-polytope chambers as singular simplices

Normalizing the signed barycentric coordinates gives simplices on the unit
sphere. Their projections agree on paired codimension-one faces, so the
mod-two sum of projected chambers is a singular cycle.
-/

namespace MinMax.ProjectiveSignSimplices

open Convexity EquivariantSphere SingularCoverCocycle
open scoped BigOperators

abbrev ParameterSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private def realSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem realSign_ne_zero (a : ZMod 2) : realSign a ≠ 0 := by
  by_cases h : a = 0 <;> simp [realSign, h]

private theorem realSign_add_one (a : ZMod 2) : realSign (a + 1) = -realSign a := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> simp [realSign, h₂]

private noncomputable def signedWeights {n : ℕ} (s : Fin (n + 1) → ZMod 2)
    (w : Simplex n) : ParameterSpace n :=
  WithLp.toLp 2 fun i => realSign (s i) * w.weights i

private theorem signedWeights_ne_zero {n : ℕ} (s : Fin (n + 1) → ZMod 2)
    (w : Simplex n) : signedWeights s w ≠ 0 := by
  intro h
  apply w.weights_ne_zero
  ext i
  have hi := congrArg (fun v : ParameterSpace n => v i) h
  change realSign (s i) * w.weights i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (realSign_ne_zero _)

/-- The signed barycentric chamber lifted to the unit sphere. -/
noncomputable def chamberLift {n : ℕ} (s : Fin (n + 1) → ZMod 2) :
    C(Simplex n, UnitSphere (ParameterSpace n)) := by
  let v := signedWeights s
  have hv : Continuous v :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      continuous_const.mul (StdSimplex.continuous_weights_apply ℝ i))
  have hpos (w : Simplex n) : ‖v w‖ ≠ 0 := norm_ne_zero_iff.mpr (signedWeights_ne_zero s w)
  let N : Simplex n → ParameterSpace n := fun w => NormedSpace.normalize (v w)
  have hN : Continuous N := (hv.norm.inv₀ hpos).smul hv
  have hunit (w : Simplex n) : ‖N w‖ = 1 :=
    NormedSpace.norm_normalize (signedWeights_ne_zero s w)
  exact ⟨fun w => ⟨N w, hunit w⟩, hN.subtype_mk hunit⟩

/-- The chamber projected to the antipodal quotient. -/
noncomputable def chamber {n : ℕ} (s : Fin (n + 1) → ZMod 2) :
    C(Simplex n, AntipodalQuotient (ParameterSpace n)) :=
  ⟨fun w => projectivize (chamberLift s w),
    isOpenQuotientMap_projectivize.continuous.comp (chamberLift s).continuous⟩

theorem chamber_add_one {n : ℕ} (s : Fin (n + 1) → ZMod 2) :
    chamber (fun i => s i + 1) = chamber s := by
  ext w
  apply projectivize_eq_iff.mpr
  right
  apply Subtype.ext
  have hneg : signedWeights (fun i => s i + 1) w = -signedWeights s w := by
    ext i
    change realSign (s i + 1) * w.weights i = -(realSign (s i) * w.weights i)
    rw [realSign_add_one, neg_mul]
  change NormedSpace.normalize (signedWeights (fun i => s i + 1) w) =
    -NormedSpace.normalize (signedWeights s w)
  simp [hneg, NormedSpace.normalize]

private theorem chamber_face_eq {n : ℕ} (i : Fin (n + 2))
    {s t : Fin (n + 2) → ZMod 2} (h : s ∘ i.succAbove = t ∘ i.succAbove) :
    (chamber s).comp (simplexFace i) = (chamber t).comp (simplexFace i) := by
  ext w
  have hvec : signedWeights s (w.map i.succAbove) = signedWeights t (w.map i.succAbove) := by
    ext j
    change realSign (s j) * (w.map i.succAbove).weights j =
      realSign (t j) * (w.map i.succAbove).weights j
    by_cases hj : j = i
    · subst j
      change realSign (s i) * (w.weights.mapDomain i.succAbove) i =
        realSign (t i) * (w.weights.mapDomain i.succAbove) i
      rw [Finsupp.mapDomain_of_notMem_range w.weights i (show i ∉ Set.range i.succAbove by
        rintro ⟨k, hk⟩
        exact Fin.succAbove_ne i k hk)]
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [show s (i.succAbove k) = t (i.succAbove k) from congrFun h k]
  change projectivize (chamberLift s (w.map i.succAbove)) =
    projectivize (chamberLift t (w.map i.succAbove))
  congr 1
  apply Subtype.ext
  change NormedSpace.normalize (signedWeights s (w.map i.succAbove)) =
    NormedSpace.normalize (signedWeights t (w.map i.succAbove))
  rw [hvec]

/-- In the projected chamber sum, the restrictions to each face cancel
when tested by any mod-two cochain on singular simplices. -/
theorem sum_chamberFace_eq_zero {n : ℕ} (i : Fin (n + 2))
    (φ : C(Simplex n, AntipodalQuotient (ParameterSpace (n + 1))) → ZMod 2) :
    ∑ s : Pattern (n + 1), φ ((chamber s.val).comp (simplexFace i)) = 0 := by
  classical
  let face (t : Fin (n + 1) → ZMod 2) := (chamber (i.insertNth 0 t)).comp (simplexFace i)
  have heq (s : Fin (n + 2) → ZMod 2) :
      (chamber s).comp (simplexFace i) = face (s ∘ i.succAbove) :=
    chamber_face_eq i (Fin.insertNth_comp_succAbove i 0 _).symm
  have hneginv (t : Fin (n + 1) → ZMod 2) : face (fun j => t j + 1) = face t := by
    let u : Fin (n + 2) → ZMod 2 := i.insertNth 0 t
    calc
      _ = (chamber (fun j => u j + 1)).comp (simplexFace i) := by
        apply chamber_face_eq
        funext j
        simp [u, Fin.insertNth_apply_succAbove]
      _ = _ := by rw [chamber_add_one]
  simp_rw [heq]
  exact sum_face_eq_zero i (φ ∘ face) fun t => congrArg φ (hneginv t)

private noncomputable def coordinatePoint {n : ℕ} (i : Fin (n + 1)) :
    UnitSphere (ParameterSpace n) :=
  ⟨EuclideanSpace.single i 1, by simp [EuclideanSpace.single]⟩

private theorem chamberLift_single {n : ℕ} (s : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) :
    chamberLift s (.single i) = s i +ᵥ coordinatePoint i := by
  have hvec : signedWeights s (.single i) = realSign (s i) • (coordinatePoint i).val := by
    ext j
    change realSign (s j) * Finsupp.single i 1 j =
      realSign (s i) * (coordinatePoint i).val j
    by_cases h : i = j
    · subst j
      simp [coordinatePoint, EuclideanSpace.single]
    · simp [coordinatePoint, EuclideanSpace.single, h]
  apply Subtype.ext
  change NormedSpace.normalize (signedWeights s (.single i)) = _
  rw [hvec]
  by_cases h : s i = 0
  · rw [h, zero_vadd]
    rw [show realSign 0 = 1 from rfl, one_smul,
      NormedSpace.normalize_eq_self_of_norm_eq_one (coordinatePoint i).property]
  · rw [vadd_eq_antipode_of_ne_zero h]
    simp [realSign, h, NormedSpace.normalize_eq_self_of_norm_eq_one (coordinatePoint i).property,
      antipode]

private theorem chamber_single {n : ℕ} (s : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) :
    chamber s (.single i) = projectivize (coordinatePoint i) := by
  change projectivize (chamberLift s (.single i)) = _
  rw [chamberLift_single]
  exact isAddQuotientCoveringMap_projectivize.map_vadd _

private theorem edgePower_eval_chambers_of_lift {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AddAction (ZMod 2) Y]
    {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (b : C(AntipodalQuotient (ParameterSpace n), X)) (I : C(UnitSphere (ParameterSpace n), Y))
    (hI : ∀ v, π (I v) = b (projectivize v))
    (hadd : ∀ (a : ZMod 2) v, I (a +ᵥ v) = a +ᵥ I v)
    (g : X → Y) (hg : ∀ x, π (g x) = x) :
    ∑ s : Pattern n, edgePower hπ g hg (b.comp (chamber s.val)) = 1 := by
  classical
  have hexists (i : Fin (n + 1)) :
      ∃ a : ZMod 2, a +ᵥ g (b (projectivize (coordinatePoint i))) = I (coordinatePoint i) := by
    apply hπ.apply_eq_iff_mem_orbit.mp
    rw [hg, hI]
  choose a ha using hexists
  have hedge (s : Pattern n) (i j : Fin (n + 1)) :
      edgeCochain hπ g hg ((b.comp (chamber s.val)).comp (simplexEdge i j)) =
          (s.val i + a i) + (s.val j + a j) := by
    refine edgeCochain_eq_of_lift hπ g hg _
      ((I.comp (chamberLift s.val)).comp (simplexEdge i j)) ?_ _ _ ?_ ?_
    · funext x
      exact hI _
    · simp [chamber_single, chamberLift_single, hadd, add_vadd, ha]
    · simp [chamber_single, chamberLift_single, hadd, add_vadd, ha]
  simpa only [edgePower, hedge] using sum_prod_edgeChange_shifted a

private theorem edgePower_not_coboundary_of_lift {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AddAction (ZMod 2) Y]
    {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (b : C(AntipodalQuotient (ParameterSpace (n + 1)), X))
    (I : C(UnitSphere (ParameterSpace (n + 1)), Y))
    (hI : ∀ v, π (I v) = b (projectivize v))
    (hadd : ∀ (a : ZMod 2) v, I (a +ᵥ v) = a +ᵥ I v)
    (g : X → Y) (hg : ∀ x, π (g x) = x) :
    ¬ ∃ φ : C(Simplex n, AntipodalQuotient (ParameterSpace (n + 1))) → ZMod 2,
      (fun σ => edgePower hπ g hg (b.comp σ)) = coboundary φ := by
  classical
  rintro ⟨φ, hφ⟩
  have h : (∑ s : Pattern (n + 1),
      (fun σ => edgePower hπ g hg (b.comp σ)) (chamber s.val)) = 1 :=
    edgePower_eval_chambers_of_lift hπ (n + 1) b I hI hadd g hg
  rw [hφ] at h
  simp only [coboundary] at h
  rw [Finset.sum_comm] at h
  simp only [sum_chamberFace_eq_zero, Finset.sum_const_zero] at h
  exact zero_ne_one h

/-- Nonvanishing of the pulled-back power of degree `n + 1`, for every choice
of lifts of the base points. -/
def DetectsCoverPower {W X Y : Type*}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [AddAction (ZMod 2) Y]
    {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ) (b : C(W, X)) : Prop :=
  ∀ (g : X → Y) (hg : ∀ x, π (g x) = x),
    let power := fun σ : C(Simplex (n + 1), W) => edgePower hπ g hg (b.comp σ)
    (∀ σ, coboundary power σ = 0) ∧ ¬ ∃ φ, power = coboundary φ

/-- The top power of the class of a double cover pulled back to the
antipodal cover is a cocycle and cannot be a singular coboundary. -/
theorem edgePower_detected_of_projective_pullback {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AddAction (ZMod 2) Y]
    {π : Y → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (b : C(AntipodalQuotient (ParameterSpace (n + 1)), X))
    (e : UnitSphere (ParameterSpace (n + 1)) ≃ₜ
      {z : AntipodalQuotient (ParameterSpace (n + 1)) × Y // b z.1 = π z.2})
    (he : ∀ v, (e v).val.1 = projectivize v) : DetectsCoverPower hπ n b := by
  intro g hg
  let I : C(UnitSphere (ParameterSpace (n + 1)), Y) :=
    ⟨fun v => (e v).val.2, (continuous_snd.comp continuous_subtype_val).comp e.continuous⟩
  have hI (v : UnitSphere (ParameterSpace (n + 1))) : π (I v) = b (projectivize v) := by
    change π (e v).val.2 = _
    rw [← he v]
    exact (e v).property.symm
  have hodd (v : UnitSphere (ParameterSpace (n + 1))) : I (antipode v) = (1 : ZMod 2) +ᵥ I v := by
    have hp : projectivize (antipode v) = projectivize v :=
      projectivize_eq_iff.mpr (Or.inr rfl)
    have ha := hπ.apply_eq_iff_mem_orbit.mp (show π (I (antipode v)) = π (I v) by
      rw [hI, hI, hp])
    obtain ⟨a, ha⟩ := ha
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases a with rfl | rfl
    · have heq : e v = e (antipode v) := by
        apply Subtype.ext
        refine Prod.ext (by rw [he, he, hp]) ?_
        change I v = I (antipode v)
        simpa only [zero_vadd] using ha
      exact (ne_antipode v (e.injective heq)).elim
    · exact ha.symm
  have hadd (a : ZMod 2) (v : UnitSphere (ParameterSpace (n + 1))) : I (a +ᵥ v) = a +ᵥ I v := by
    by_cases ha : a = 0
    · rw [ha, zero_vadd, zero_vadd]
    have ha' : a = 1 := (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) a |>.resolve_left ha
    rw [vadd_eq_antipode_of_ne_zero ha, ha', hodd]
  constructor
  · intro σ
    simpa only [coboundary, ContinuousMap.comp_assoc] using
      sum_edgePower_faces_eq_zero hπ g hg (n + 1) (b.comp σ)
  · exact edgePower_not_coboundary_of_lift hπ n b I hI hadd g hg

end MinMax.ProjectiveSignSimplices
