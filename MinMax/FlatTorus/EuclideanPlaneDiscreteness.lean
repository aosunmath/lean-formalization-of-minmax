import MinMax.FlatTorus.EuclideanCrystallographicReduction
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Properness from discreteness of a planar Euclidean group -/

namespace MinMax.FlatTorus

open Function Metric Set

/-- The origin and the two coordinate unit vectors form an affine frame. -/
noncomputable def euclideanPlaneFrame : Fin 3 → Plane :=
  Fin.cases 0 (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The usual topology on affine Euclidean isometries is described by
the three images of an affine frame. -/
noncomputable def euclideanPlaneFrameImages (g : EuclideanPlaneIsometry) : Fin 3 → Plane :=
  fun i => g (euclideanPlaneFrame i)

theorem injective_euclideanPlaneFrameImages : Injective euclideanPlaneFrameImages := by
  intro g h he
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h₀ : g 0 = h 0 := congrFun he 0
  have hL : g.linearIsometryEquiv.toLinearMap = h.linearIsometryEquiv.toLinearMap := by
    apply b.ext
    intro i
    change g.linearIsometryEquiv (b i) = h.linearIsometryEquiv (b i)
    have hg := g.map_vadd (0 : Plane) (b i)
    have hh := h.map_vadd (0 : Plane) (b i)
    have hi : g (b i) = h (b i) := congrFun he i.succ
    change g (b i + 0) = g.linearIsometryEquiv (b i) + g 0 at hg
    change h (b i + 0) = h.linearIsometryEquiv (b i) + h 0 at hh
    rw [add_zero, h₀] at hg
    rw [add_zero] at hh
    exact add_right_cancel (hg.symm.trans (hi.trans hh))
  apply AffineIsometryEquiv.ext
  intro v
  have hg := g.map_vadd (0 : Plane) v
  have hh := h.map_vadd (0 : Plane) v
  change g (v + 0) = g.linearIsometryEquiv.toLinearMap v + g 0 at hg
  change h (v + 0) = h.linearIsometryEquiv.toLinearMap v + h 0 at hh
  rw [add_zero, hL, h₀] at hg
  rw [add_zero] at hh
  exact hg.trans hh.symm

/-- For a discrete subgroup of plane isometries, the set of elements moving
a given point by at most a fixed distance is finite. -/
theorem finite_euclideanPlaneDisplacement_of_discreteFrameImages
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hDiscrete : IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val))
    (x : Plane) (R : ℝ) : {g : Γ | dist (g.val x) x ≤ R}.Finite := by
  classical
  let A : Set (Fin 3 → Plane) := range fun g : Γ => euclideanPlaneFrameImages g.val
  let q := euclideanPlaneFrameImages 1
  obtain ⟨δ, hδ, hBall⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hDiscrete
    (show q ∈ A from ⟨1, rfl⟩)
  let X := {g : Γ | dist (g.val x) x ≤ R}
  let K : Set (Fin 3 → Plane) := univ.pi fun i =>
    closedBall (euclideanPlaneFrame i) (dist (euclideanPlaneFrame i) x + R + dist x (euclideanPlaneFrame i))
  have hCompact : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hIn (g : X) : euclideanPlaneFrameImages g.val.val ∈ K := by
    intro i _
    let y := euclideanPlaneFrame i
    change dist (g.val.val y) y ≤ dist y x + R + dist x y
    calc
      _ ≤ dist (g.val.val y) (g.val.val x) + dist (g.val.val x) x + dist x y :=
        (dist_triangle _ x _).trans (add_le_add (dist_triangle _ (g.val.val x) _) le_rfl)
      _ ≤ _ := by rw [g.val.val.isometry.dist_eq]; gcongr; exact g.property
  obtain ⟨T, hT, hCover⟩ := Metric.totallyBounded_iff.mp hCompact.totallyBounded (δ / 2) (by positivity)
  have hCenter (g : X) : ∃ c : T, dist (euclideanPlaneFrameImages g.val.val) c.val < δ / 2 := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hCover (hIn g))
    obtain ⟨hcT, hcBall⟩ := mem_iUnion.mp hc
    exact ⟨⟨c, hcT⟩, hcBall⟩
  choose center hCenter using hCenter
  let _ : Finite T := hT.to_subtype
  suffices h : Injective center by
    let _ : Finite X := Finite.of_injective center h
    exact X.toFinite
  intro g h he
  have hClose : dist (euclideanPlaneFrameImages g.val.val) (euclideanPlaneFrameImages h.val.val) < δ := by
    have hg := hCenter g
    have hh := hCenter h
    rw [he] at hg
    have ht := dist_triangle (euclideanPlaneFrameImages g.val.val) (center h).val
      (euclideanPlaneFrameImages h.val.val)
    rw [dist_comm (center h).val] at ht
    linarith
  let k : Γ := h.val⁻¹ * g.val
  have hNear : euclideanPlaneFrameImages k.val ∈ ball q δ := by
    apply mem_ball.mpr
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    let y := euclideanPlaneFrame i
    have hCoord : dist (g.val.val y) (h.val.val y) < δ := (dist_pi_lt_iff hδ).mp hClose i
    change dist (h.val.val.symm (g.val.val y)) y < δ
    rw [← h.val.val.isometry.dist_eq, h.val.val.apply_symm_apply]
    exact hCoord
  have hEq : euclideanPlaneFrameImages k.val = q := by
    have hm : euclideanPlaneFrameImages k.val ∈ ball q δ ∩ A := ⟨hNear, mem_range_self k⟩
    rw [hBall] at hm
    exact hm
  have hk : k = 1 := Subtype.ext (injective_euclideanPlaneFrameImages hEq)
  apply Subtype.ext
  exact (inv_mul_eq_one.mp (show h.val⁻¹ * g.val = 1 from hk)).symm

/-- Discreteness of the plane group implies discreteness of its translation vectors. -/
theorem isDiscrete_euclideanTranslationVectors_of_discreteFrameImages
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hDiscrete : IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val)) :
    IsDiscrete (euclideanTranslationVectors Γ : Set Plane) := by
  let f := fun v : Plane => euclideanPlaneFrameImages (euclideanTranslation v)
  have hCont : Continuous f := continuous_pi fun _ => continuous_id.add continuous_const
  have hInj : Injective f := by
    intro v w he
    have h := congrArg (fun g : EuclideanPlaneIsometry => g 0) (injective_euclideanPlaneFrameImages he)
    simpa using h
  have hDiscretePreimage : IsDiscrete (f ⁻¹' (range fun g : Γ => euclideanPlaneFrameImages g.val)) := by
    let _ := isDiscrete_iff_discreteTopology.mp hDiscrete
    exact isDiscrete_iff_discreteTopology.mpr (DiscreteTopology.preimage_of_continuous_injective _ hCont hInj)
  refine hDiscretePreimage.mono ?_
  intro v hv
  exact ⟨⟨euclideanTranslation v, hv⟩, rfl⟩

end MinMax.FlatTorus
