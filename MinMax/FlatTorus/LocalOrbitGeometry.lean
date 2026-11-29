import MinMax.FlatTorus.TranslationQuotient
import MinMax.FlatTorus.Winding
import MinMax.VolumeSpectrum.IsometricOrbitCharts

/-!
# Local geometry of an affine torus quotient

An affine torus action is isometric for the flat metric. Near an orbit,
the finite quotient is the quotient of a small Euclidean ball by the
linear action of the point stabilizer.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem norm_linearTorus_le (g : G) (x : Torus basis) : ‖A.linearTorus g x‖ ≤ ‖x‖ := by
  apply QuotientAddGroup.le_norm_iff.mpr
  intro y hy
  have h := congrArg (A.linearTorus g) hy
  rw [← h, linearTorus, mapTorus_coe]
  exact QuotientAddGroup.norm_mk_le_norm.trans_eq ((A.linear g).norm_map y)

theorem norm_linearTorus (g : G) (x : Torus basis) : ‖A.linearTorus g x‖ = ‖x‖ := by
  apply le_antisymm (A.norm_linearTorus_le g x)
  have h := A.norm_linearTorus_le g⁻¹ (A.linearTorus g x)
  rwa [← A.linearTorus_mul, inv_mul_cancel, A.linearTorus_one] at h

/-- Each affine torus isometry preserves the flat quotient distance. -/
theorem isometry_smul (g : G) :
    letI := A.torusMulAction
    Isometry (fun x : Torus basis => g • x) := by
  let _ := A.torusMulAction
  apply Isometry.of_dist_eq
  intro x y
  change dist (A.linearTorus g x + A.translation g) (A.linearTorus g y + A.translation g) = dist x y
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub, A.norm_linearTorus]

/-- Lift a small flat-torus ball centered at `x` using displacements from `x`. -/
noncomputable def planeBallIsometry (x : Torus basis) {r δ : ℝ} (hrδ : 2 * r ≤ δ)
    (hδ : ∀ u v : Plane, dist u v < δ → edist (u : Torus basis) (v : Torus basis) = edist u v) :
    ball (0 : Plane) r ≃ᵢ ball x r := by
  let p (u : ball (0 : Plane) r) : ball x r := ⟨x + (u.val : Torus basis), by
    have hu : ‖u.val‖ < r := by simpa only [mem_ball, dist_zero_right] using u.property
    have hnorm : ‖(u.val : Torus basis)‖ < r := QuotientAddGroup.norm_mk_le_norm.trans_lt hu
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm⟩
  have hp : Isometry p := by
    intro u v
    have hu : dist u.val 0 < r := u.property
    have hv : dist v.val 0 < r := v.property
    have huv : dist u.val v.val < δ := by
      have ht := dist_triangle u.val 0 v.val
      rw [dist_comm 0 v.val] at ht
      linarith
    change edist (x + (u.val : Torus basis)) (x + (v.val : Torus basis)) = edist u.val v.val
    rw [edist_dist, dist_add_left, ← edist_dist, hδ _ _ huv]
  have hpSurj : Surjective p := by
    intro y
    have hy : ‖y.val - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using y.property
    obtain ⟨u, hu, hur⟩ := QuotientAddGroup.norm_lt_iff.mp hy
    refine ⟨⟨u, by simpa only [mem_ball, dist_zero_right] using hur⟩, Subtype.ext ?_⟩
    change x + (u : Torus basis) = y.val
    rw [hu, add_sub_cancel]
  exact { toEquiv := Equiv.ofBijective p ⟨hp.injective, hpSurj⟩, isometry_toFun := hp }

/-- The stabilizer acts on displacements by the linear part of the affine action. -/
@[instance_reducible]
def stabilizerLinearAction (x : Torus basis) :
    letI := A.torusMulAction
    MulAction (MulAction.stabilizer G x) Plane := by
  let _ := A.torusMulAction
  exact
    { smul := fun g u => A.linear g.val u
      one_smul := fun u => by
        change A.linear 1 u = u
        rw [map_one]
        rfl
      mul_smul := fun g h u => by
        change A.linear (g.val * h.val) u = A.linear g.val (A.linear h.val u)
        rw [map_mul]
        rfl }

/-- A Euclidean ball centered at the origin with the linear stabilizer action. -/
def planeStabilizerBall (x : Torus basis) (r : ℝ) :
    letI := A.torusMulAction
    letI := A.stabilizerLinearAction x
    SubMulAction (MulAction.stabilizer G x) Plane := by
  let _ := A.torusMulAction
  let _ := A.stabilizerLinearAction x
  exact
    { carrier := ball 0 r
      smul_mem' := fun g {u} hu => by
        change dist (A.linear g.val u) 0 < r
        rw [dist_zero_right, (A.linear g.val).norm_map]
        simpa only [mem_ball, dist_zero_right] using hu }

/-- A neighborhood in a finite affine torus quotient is homeomorphic to a
small Euclidean ball modulo the linear action of the point stabilizer. -/
theorem exists_local_stabilizer_quotient_homeomorph [Finite G] (x : Torus basis) :
    letI := A.torusMulAction
    letI := A.stabilizerLinearAction x
    ∃ r : ℝ, 0 < r ∧ IsOpen (orbitQuotientProjection G (Torus basis) '' ball x r) ∧
      Nonempty (MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
        (A.planeStabilizerBall x r) ≃ₜ (orbitQuotientProjection G (Torus basis) '' ball x r)) := by
  let _ := A.torusMulAction
  let _ := A.stabilizerLinearAction x
  obtain ⟨δ, hδ, hlocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨r, hr, hrδ, ho, ⟨q⟩⟩ :=
    exists_stabilizerBall_orbitHomeomorph G (Torus basis) A.isometry_smul x hhalf
  let H := MulAction.stabilizer G x
  let U := A.planeStabilizerBall x r
  let V := stabilizerBall G (Torus basis) A.isometry_smul x r
  let p : U ≃ᵢ V := planeBallIsometry x (by linarith) hlocal
  have he (g : H) (u : U) : p (g • u) = g • p u := by
    apply Subtype.ext
    change x + ((A.linear g.val u.val : Plane) : Torus basis) =
      A.linearTorus g.val (x + (u.val : Torus basis)) + A.translation g.val
    have hfix : A.linearTorus g.val x + A.translation g.val = x := g.property
    have hl : ((A.linear g.val u.val : Plane) : Torus basis) =
        A.linearTorus g.val (u.val : Torus basis) := by simp only [linearTorus, mapTorus_coe]; rfl
    rw [hl, map_add]
    calc
      _ = (A.linearTorus g.val x + A.translation g.val) + A.linearTorus g.val (u.val : Torus basis) :=
        congrArg (· + A.linearTorus g.val (u.val : Torus basis)) hfix.symm
      _ = _ := by abel
  have hrel (u v : U) : MulAction.orbitRel H U u v ↔ MulAction.orbitRel H V (p u) (p v) := by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, (he g v).symm.trans (congrArg p hg)⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, p.injective ((he g v).trans hg)⟩
  exact ⟨r, hr, ho, ⟨(Homeomorph.Quotient.congr p.toHomeomorph hrel).trans q⟩⟩

end MinMax.FlatTorus.AffineTorusAction
