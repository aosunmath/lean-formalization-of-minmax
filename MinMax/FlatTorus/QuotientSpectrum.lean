import MinMax.FlatTorus.FrequencyOrbits
import MinMax.FlatTorus.Perimeter
import MinMax.VolumeSpectrum.Width

/-!
# The polygon variational problem for finite quotients

For the geometric quotient, the action on lattice vectors is the determinant
twist of the linear part. Its phase cocycle comes from the translations
evaluated on the corresponding dual frequencies. This file works with the
given lattice action and cocycle.
-/

namespace MinMax.FlatTorus

open scoped ENNReal

/-- A lattice polygon whose lattice points are preserved by the action. Since
its generators are lattice points, this also implies invariance of its convex hull
when the action is induced by real linear maps. -/
structure InvariantPolygon (G : Type*) (basis : LatticeBasis)
    [Group G] [MulAction G (lattice basis)] where
  polygon : LatticePolygon basis
  smul_mem (g : G) {z : lattice basis} :
    z ∈ polygon.latticePoints → g • z ∈ polygon.latticePoints

variable {G B : Type*} {basis : LatticeBasis} [Group G] [MulAction G (lattice basis)] [AddGroup B]

namespace InvariantPolygon

/-- The full lattice intersection, viewed as a subaction. -/
def frequencies (P : InvariantPolygon G basis) : SubMulAction G (lattice basis) where
  carrier := P.polygon.latticePoints
  smul_mem' g _ hz := P.smul_mem g hz

instance (P : InvariantPolygon G basis) : Finite P.frequencies :=
  inferInstanceAs (Finite P.polygon.latticePoints)

/-- The count of compatible frequency orbits in the polygon. -/
noncomputable def orbitCount (P : InvariantPolygon G basis)
    (F : FrequencyPhase G (lattice basis) B) : ℕ :=
  F.orbitCount P.frequencies

/-- The dimension of the coordinate block allotted to a polygon in the quotient obstruction. -/
noncomputable def obstructionBlockSize (P : InvariantPolygon G basis) : ℕ := by
  classical
  exact if P.polygon.carrier = {0} ∨
    ∃ z : lattice basis, z ≠ 0 ∧ (z : Plane) ∈ P.polygon.carrier.extremePoints ℝ ∧
      ∃ g : G, g • z = -z then 1 else 2

/-- A proper subpolygon loses at least one compatible orbit, and it loses an
antipodal pair of orbits if the larger polygon has no nonzero vertex in an
orbit with its negative. -/
theorem orbitCount_add_block_le_of_ssubset (F : FrequencyPhase G (lattice basis) B)
    {P Q : InvariantPolygon G basis} (hsub : Q.polygon.carrier ⊂ P.polygon.carrier)
    (hcompat : ∀ z : lattice basis, (z : Plane) ∈ P.polygon.carrier.extremePoints ℝ → F.Compatible z)
    (hsmul : ∀ (g : G) (z : lattice basis), g • (-z) = -(g • z))
    (hphase : ∀ (g : G) (z : lattice basis), F.phase g (-z) = -F.phase g z) :
    Q.orbitCount F + P.obstructionBlockSize ≤ P.orbitCount F := by
  classical
  obtain ⟨z, hz, hzQ⟩ := P.polygon.exists_vertex_outside Q.polygon hsub
  have hzP : z ∈ P.frequencies := by
    change (z : Plane) ∈ P.polygon.carrier
    exact extremePoints_subset hz
  have hz₀ : z ≠ 0 := fun h => hzQ (h.symm ▸ Q.polygon.zero_mem_carrier)
  have hfreq : Q.frequencies ≤ P.frequencies := fun _ hx => hsub.le hx
  have hc := hcompat z hz
  change F.orbitCount Q.frequencies + P.obstructionBlockSize ≤ F.orbitCount P.frequencies
  unfold obstructionBlockSize
  split_ifs with hone
  · exact F.orbitCount_add_le_of_new_orbits Q.frequencies P.frequencies hfreq
      (fun _ : Fin 1 => z) (fun _ => hzP) (fun _ => hzQ) (fun _ => hc)
      (fun _ _ _ => Subsingleton.elim _ _)
  · have hnegP : -z ∈ P.frequencies := P.polygon.neg_mem_carrier hzP
    have hnegQ : -z ∉ Q.frequencies := fun hn => hzQ (by simpa using Q.polygon.neg_mem_carrier hn)
    have hnegc := (F.compatible_neg_iff hsmul hphase z).mpr hc
    have horbit : (Quotient.mk'' z : MulAction.orbitRel.Quotient G (lattice basis)) ≠
        Quotient.mk'' (-z) := fun heq => hone (Or.inr ⟨z, hz₀, hz, Quotient.exact heq.symm⟩)
    let a : Fin 2 → lattice basis := ![z, -z]
    refine F.orbitCount_add_le_of_new_orbits Q.frequencies P.frequencies hfreq a ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      exacts [hzP, hnegP]
    · intro i
      fin_cases i
      exacts [hzQ, hnegQ]
    · intro i
      fin_cases i
      exacts [hc, hnegc]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (horbit hij).elim
      · exact (horbit hij.symm).elim
      · rfl

/-- Every polygon with compatible vertices has enough compatible orbits for
its block, provided that the zero frequency is compatible. -/
theorem obstructionBlockSize_le_orbitCount (P : InvariantPolygon G basis)
    (F : FrequencyPhase G (lattice basis) B) (hzero : F.Compatible 0)
    (hfix : ∀ g : G, g • (0 : lattice basis) = 0)
    (hcompat : ∀ z : lattice basis, (z : Plane) ∈ P.polygon.carrier.extremePoints ℝ → F.Compatible z)
    (hsmul : ∀ (g : G) (z : lattice basis), g • (-z) = -(g • z))
    (hphase : ∀ (g : G) (z : lattice basis), F.phase g (-z) = -F.phase g z) :
    P.obstructionBlockSize ≤ P.orbitCount F := by
  classical
  by_cases hP : P.polygon.carrier = {0}
  · have hsize : P.obstructionBlockSize = 1 := by simp [obstructionBlockSize, hP]
    rw [hsize, orbitCount, F.orbitCount_eq_ncard]
    exact (Set.ncard_pos (F.finite_compatibleOrbitClasses P.frequencies)).mpr
      ⟨Quotient.mk'' 0, (F.mk_mem_compatibleOrbitClasses_iff P.frequencies 0).mpr
        ⟨P.polygon.zero_mem_carrier, hzero⟩⟩
  · let point := LatticePolygon.ofSegment (0 : lattice basis)
    have hcarrier : point.carrier = {(0 : Plane)} := by
      simp [point, LatticePolygon.carrier, LatticePolygon.ofSegment, convexHull_singleton]
    let Q : InvariantPolygon G basis :=
      { polygon := point
        smul_mem := fun g {z} hz => by
          change (z : Plane) ∈ point.carrier at hz
          rw [hcarrier, Set.mem_singleton_iff] at hz
          have hz₀ : z = 0 := Subtype.ext hz
          rw [hz₀, hfix]
          exact point.zero_mem_carrier }
    have hsub : Q.polygon.carrier ⊂ P.polygon.carrier := by
      change point.carrier ⊂ P.polygon.carrier
      rw [hcarrier]
      exact (Set.singleton_subset_iff.mpr P.polygon.zero_mem_carrier).ssubset_of_ne (Ne.symm hP)
    exact (Nat.le_add_left _ _).trans (orbitCount_add_block_le_of_ssubset F hsub hcompat hsmul hphase)

/-- Half the perimeter upstairs divided by the degree of the given quotient. -/
noncomputable def quotientCost [Finite G] (P : InvariantPolygon G basis) : ℝ≥0∞ :=
  P.polygon.halfPerimeter / (Nat.card G : ℝ≥0∞)

/-- The convex hull of the compatible points preserves the orbit count and
can only decrease perimeter when the lattice action extends linearly. -/
theorem exists_compatible_generator_polygon (P : InvariantPolygon G basis)
    (F : FrequencyPhase G (lattice basis) B) (hzero : F.Compatible 0)
    (hphase : ∀ (g : G) (z : lattice basis), F.phase g (-z) = -F.phase g z)
    (hlinear : ∀ g : G, ∃ φ : Plane →ₗ[ℝ] Plane,
      ∀ z : lattice basis, φ (z : Plane) = ((g • z : lattice basis) : Plane)) :
    ∃ Q : InvariantPolygon G basis,
      (∀ z, z ∈ Q.polygon.generators ↔ z ∈ P.polygon.latticePoints ∧ F.Compatible z) ∧
      Q.polygon.carrier ⊆ P.polygon.carrier ∧ Q.orbitCount F = P.orbitCount F ∧
      Q.polygon.halfPerimeter ≤ P.polygon.halfPerimeter := by
  classical
  let compatible : Set (lattice basis) := {z ∈ P.polygon.latticePoints | F.Compatible z}
  have hfinite : compatible.Finite :=
    P.polygon.finite_latticePoints.subset fun _ h => h.1
  have hmem (z : lattice basis) :
      z ∈ hfinite.toFinset ↔ z ∈ P.polygon.latticePoints ∧ F.Compatible z :=
    hfinite.mem_toFinset
  have hneg (g : G) (z : lattice basis) : g • (-z) = -(g • z) := by
    obtain ⟨φ, hφ⟩ := hlinear g
    apply Subtype.ext
    change ((g • (-z) : lattice basis) : Plane) = -((g • z : lattice basis) : Plane)
    rw [← hφ (-z), ← hφ z, Submodule.coe_neg, map_neg]
  let hull : LatticePolygon basis :=
    { generators := hfinite.toFinset
      nonempty_generators := ⟨0, (hmem 0).mpr ⟨P.polygon.zero_mem_carrier, hzero⟩⟩
      neg_mem_generators := fun {z} hz => by
        obtain ⟨hzP, hzc⟩ := (hmem z).mp hz
        exact (hmem (-z)).mpr
          ⟨P.polygon.neg_mem_carrier hzP, (F.compatible_neg_iff hneg hphase z).mpr hzc⟩ }
  let points : Set Plane := Subtype.val '' (hfinite.toFinset : Set (lattice basis))
  have hsub : hull.carrier ⊆ P.polygon.carrier := by
    change convexHull ℝ points ⊆ P.polygon.carrier
    apply convexHull_min ?_ P.polygon.convex_carrier
    rintro _ ⟨z, hz, rfl⟩
    exact ((hmem z).mp hz).1
  let Q : InvariantPolygon G basis :=
    { polygon := hull
      smul_mem := fun g {z} hz => by
        obtain ⟨φ, hφ⟩ := hlinear g
        have hpoints : φ '' points ⊆ points := by
          rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          obtain ⟨hwP, hwc⟩ := (hmem w).mp hw
          exact ⟨g • w, (hmem (g • w)).mpr ⟨P.smul_mem g hwP, F.compatible_smul hwc g⟩,
            (hφ w).symm⟩
        change ((g • z : lattice basis) : Plane) ∈ convexHull ℝ points
        rw [← hφ z]
        apply convexHull_mono hpoints
        rw [← φ.image_convexHull]
        exact ⟨z, hz, rfl⟩ }
  have hsame : F.compatibleFrequencies Q.frequencies = F.compatibleFrequencies P.frequencies := by
    ext z
    change ((z : Plane) ∈ hull.carrier ∧ F.Compatible z) ↔
      (z ∈ P.polygon.latticePoints ∧ F.Compatible z)
    exact ⟨fun h => ⟨hsub h.1, h.2⟩,
      fun h => ⟨hull.mem_carrier_of_mem_generators ((hmem z).mpr h), h.2⟩⟩
  refine ⟨Q, hmem, hsub, ?_, hull.halfPerimeter_mono hsub⟩
  exact congrArg
    (fun t : SubMulAction G (lattice basis) => Nat.card (MulAction.orbitRel.Quotient G t))
    hsame

end InvariantPolygon

/-- The polygon infimum in the quotient formula, with orbit threshold `p + 1`. -/
noncomputable def quotientPolygonWidth [Finite G]
    (F : FrequencyPhase G (lattice basis) B) (p : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : InvariantPolygon G basis // p + 1 ≤ P.orbitCount F}, P.val.quotientCost

/-- If the orbit threshold has a competitor, the quotient polygon value is attained. -/
theorem exists_quotientPolygonWidth_minimizer [Finite G]
    (F : FrequencyPhase G (lattice basis) B) (p : ℕ)
    (hexists : ∃ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount F) :
    ∃ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount F ∧
      quotientPolygonWidth F p = P.quotientCost := by
  let admissible (Q : LatticePolygon basis) :=
    ∃ P : InvariantPolygon G basis, P.polygon = Q ∧ p + 1 ≤ P.orbitCount F
  obtain ⟨P₀, hP₀⟩ := hexists
  have hnonempty : ∃ Q, admissible Q := ⟨P₀.polygon, P₀, rfl, hP₀⟩
  obtain ⟨Q, ⟨P, hPQ, hP⟩, hmin⟩ := LatticePolygon.exists_min_halfPerimeter hnonempty
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · exact iInf_le
      (fun R : {R : InvariantPolygon G basis // p + 1 ≤ R.orbitCount F} => R.val.quotientCost)
      ⟨P, hP⟩
  · apply le_iInf
    intro R
    have h := hmin R.val.polygon ⟨R.val, rfl, R.property⟩
    rw [← hPQ] at h
    exact ENNReal.div_le_div_right h _

/-- The conditional quotient comparison. Slice detection and the perimeter
bound are supplied for the invariant families lifted from the quotient. -/
theorem width_eq_quotientPolygonWidth [Finite G] {Cycle : Type*}
    (S : SweepoutSystem Cycle) (F : FrequencyPhase G (lattice basis) B)
    {p : ℕ} (associated : Cycle → InvariantPolygon G basis)
    (upper : ∀ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount F →
      ∃ family, S.admissible p family ∧ S.maxMass family ≤ P.quotientCost)
    (obstruction : ∀ family, S.admissible p family →
      ∃ x, p + 1 ≤ (associated (S.slice family x)).orbitCount F)
    (quotientCost_le_mass : ∀ c, (associated c).quotientCost ≤ S.mass c) :
    S.width p = quotientPolygonWidth F p := by
  apply S.width_eq_iInf_of_competitors
    (fun P : {P : InvariantPolygon G basis // p + 1 ≤ P.orbitCount F} => P.val.quotientCost)
  · intro P
    exact upper P.val P.property
  · intro family hadm
    obtain ⟨x, hx⟩ := obstruction family hadm
    exact ⟨⟨associated (S.slice family x), hx⟩,
      (quotientCost_le_mass _).trans (le_iSup (fun y => S.mass (S.slice family y)) x)⟩

end MinMax.FlatTorus
