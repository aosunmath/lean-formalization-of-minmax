import MinMax.VolumeSpectrum.SimplexChains

/-!
# Subdivision and its chain homotopy on vertex chains

Subdivide each simplex by coning its subdivided boundary from the chosen
center. A second coning construction gives the chain homotopy to the identity.
Both constructions commute with maps that preserve the chosen centers.
-/

namespace MinMax.SimplexChains

open Function

variable {V W : Type*}

/-- The center of each ordered simplex. For barycentric subdivision these
centers are the averages of the vertices. -/
abbrev SimplexCenters (V : Type*) := (d : ℕ) → (Fin (d + 1) → V) → V

/-- Subdivide recursively by coning the subdivided faces from the center. -/
noncomputable def subdivision (center : SimplexCenters V) : (d : ℕ) → Chain V d →ₗ[ZMod 2] Chain V d
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun v =>
      cone (center (n + 1) v) n (subdivision center n (boundary n (generator v)))

@[simp] theorem subdivision_zero (center : SimplexCenters V) (c : Chain V 0) : subdivision center 0 c = c := rfl

theorem subdivision_succ_generator (center : SimplexCenters V) (n : ℕ) (v : Fin (n + 2) → V) :
    subdivision center (n + 1) (generator v) =
      cone (center (n + 1) v) n (subdivision center n (boundary n (generator v))) := by
  simp only [subdivision, generator, Finsupp.linearCombination_single, one_smul]

/-- Subdivision commutes with the boundary. -/
theorem boundary_subdivision (center : SimplexCenters V) (n : ℕ) (c : Chain V (n + 1)) :
    boundary n (subdivision center (n + 1) c) = subdivision center n (boundary n c) := by
  induction n with
  | zero =>
    have hl : (boundary 0).comp (subdivision center 1) = (subdivision center 0).comp (boundary 0) := by
      apply linearMap_ext_on_generators
      intro v
      change boundary 0 (subdivision center 1 (generator v)) = subdivision center 0 (boundary 0 (generator v))
      simp only [subdivision_succ_generator, subdivision_zero, boundary_cone_zero]
      have hz : augmentation (boundary 0 (generator v)) = 0 :=
        LinearMap.congr_fun augmentation_comp_boundary (generator v)
      rw [hz, zero_smul, add_zero]
    exact LinearMap.congr_fun hl c
  | succ n ih =>
    have hl : (boundary (n + 1)).comp (subdivision center (n + 2)) =
        (subdivision center (n + 1)).comp (boundary (n + 1)) := by
      apply linearMap_ext_on_generators
      intro v
      change boundary (n + 1) (subdivision center (n + 2) (generator v)) =
        subdivision center (n + 1) (boundary (n + 1) (generator v))
      rw [subdivision_succ_generator]
      let a := center (n + 2) v
      let u := subdivision center (n + 1) (boundary (n + 1) (generator v))
      have hcone : boundary (n + 1) (cone a (n + 1) u) = u + cone a n (boundary n u) :=
        LinearMap.congr_fun (boundary_comp_cone a n) u
      change boundary (n + 1) (cone a (n + 1) u) = u
      have hz : boundary n (boundary (n + 1) (generator v)) = 0 :=
        LinearMap.congr_fun (boundary_comp_boundary n) (generator v)
      have hu : boundary n u = 0 := by
        change boundary n (subdivision center (n + 1) (boundary (n + 1) (generator v))) = 0
        rw [ih, hz, map_zero]
      rw [hcone, hu, map_zero, add_zero]
    exact LinearMap.congr_fun hl c

theorem mapVertices_subdivision (f : V → W) (centerV : SimplexCenters V) (centerW : SimplexCenters W)
    (hCenter : ∀ n v, f (centerV n v) = centerW n (f ∘ v)) (n : ℕ) (c : Chain V n) :
    mapVertices f n (subdivision centerV n c) = subdivision centerW n (mapVertices f n c) := by
  induction n with
  | zero => simp only [subdivision_zero]
  | succ n ih =>
    have hl : (mapVertices f (n + 1)).comp (subdivision centerV (n + 1)) =
        (subdivision centerW (n + 1)).comp (mapVertices f (n + 1)) := by
      apply linearMap_ext_on_generators
      intro v
      simp only [LinearMap.comp_apply, mapVertices_generator, subdivision_succ_generator]
      rw [mapVertices_cone, hCenter, ih, ← boundary_mapVertices, mapVertices_generator]
    exact LinearMap.congr_fun hl c

/-- Cone the difference between the identity and subdivision, corrected by
the recursively constructed homotopy on the boundary. -/
noncomputable def subdivisionHomotopy (center : SimplexCenters V) :
    (d : ℕ) → Chain V d →ₗ[ZMod 2] Chain V (d + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun v =>
      cone (v 0) (n + 1) (generator v + subdivision center (n + 1) (generator v) +
        subdivisionHomotopy center n (boundary n (generator v)))

@[simp] theorem subdivisionHomotopy_zero (center : SimplexCenters V) (c : Chain V 0) :
    subdivisionHomotopy center 0 c = 0 := rfl

theorem subdivisionHomotopy_succ_generator (center : SimplexCenters V) (n : ℕ) (v : Fin (n + 2) → V) :
    subdivisionHomotopy center (n + 1) (generator v) =
      cone (v 0) (n + 1) (generator v + subdivision center (n + 1) (generator v) +
        subdivisionHomotopy center n (boundary n (generator v))) := by
  change Finsupp.linearCombination (ZMod 2) _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivisionHomotopy_zero (center : SimplexCenters V) (c : Chain V 0) :
    boundary 0 (subdivisionHomotopy center 0 c) = c + subdivision center 0 c := by
  simp only [subdivisionHomotopy_zero, map_zero, subdivision_zero, add_self_chain]

/-- The coning homotopy relates subdivision to the identity. -/
theorem boundary_add_subdivisionHomotopy_boundary (center : SimplexCenters V)
    (n : ℕ) (c : Chain V (n + 1)) :
    boundary (n + 1) (subdivisionHomotopy center (n + 1) c) +
      subdivisionHomotopy center n (boundary n c) = c + subdivision center (n + 1) c := by
  induction n with
  | zero =>
    have hl : (boundary 1).comp (subdivisionHomotopy center 1) = LinearMap.id + subdivision center 1 := by
      apply linearMap_ext_on_generators
      intro v
      change boundary 1 (subdivisionHomotopy center 1 (generator v)) = generator v + subdivision center 1 (generator v)
      rw [subdivisionHomotopy_succ_generator, subdivisionHomotopy_zero, add_zero]
      let u := generator v + subdivision center 1 (generator v)
      have hcone : boundary 1 (cone (v 0) 1 u) = u + cone (v 0) 0 (boundary 0 u) :=
        LinearMap.congr_fun (boundary_comp_cone (v 0) 0) u
      change boundary 1 (cone (v 0) 1 u) = u
      have hu : boundary 0 u = 0 := by
        change boundary 0 (generator v + subdivision center 1 (generator v)) = 0
        rw [map_add, boundary_subdivision, subdivision_zero, add_self_chain]
      rw [hcone, hu, map_zero, add_zero]
    simpa only [subdivisionHomotopy_zero, add_zero, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.id_apply] using LinearMap.congr_fun hl c
  | succ n ih =>
    have hl : (boundary (n + 2)).comp (subdivisionHomotopy center (n + 2)) +
        (subdivisionHomotopy center (n + 1)).comp (boundary (n + 1)) =
          LinearMap.id + subdivision center (n + 2) := by
      apply linearMap_ext_on_generators
      intro v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, subdivisionHomotopy_succ_generator,
        LinearMap.id_apply]
      let z := boundary (n + 1) (generator v)
      let u := generator v + subdivision center (n + 2) (generator v) + subdivisionHomotopy center (n + 1) z
      change boundary (n + 2) (cone (v 0) (n + 2) u) + subdivisionHomotopy center (n + 1) z = _
      have hz : boundary n z = 0 := LinearMap.congr_fun (boundary_comp_boundary n) (generator v)
      have hprev : boundary (n + 1) (subdivisionHomotopy center (n + 1) z) = z + subdivision center (n + 1) z := by
        simpa only [hz, map_zero, add_zero] using ih z
      have hu : boundary (n + 1) u = 0 := by
        change boundary (n + 1) (generator v + subdivision center (n + 2) (generator v) +
          subdivisionHomotopy center (n + 1) z) = 0
        rw [map_add, map_add, boundary_subdivision, hprev, add_self_chain]
      have hcone : boundary (n + 2) (cone (v 0) (n + 2) u) = u + cone (v 0) (n + 1) (boundary (n + 1) u) :=
        LinearMap.congr_fun (boundary_comp_cone (v 0) (n + 1)) u
      rw [hcone, hu, map_zero, add_zero]
      change (generator v + subdivision center (n + 2) (generator v) + subdivisionHomotopy center (n + 1) z) +
        subdivisionHomotopy center (n + 1) z = _
      rw [add_assoc, add_self_chain, add_zero]
    exact LinearMap.congr_fun hl c

theorem mapVertices_subdivisionHomotopy (f : V → W) (centerV : SimplexCenters V) (centerW : SimplexCenters W)
    (hCenter : ∀ n v, f (centerV n v) = centerW n (f ∘ v)) (n : ℕ) (c : Chain V n) :
    mapVertices f (n + 1) (subdivisionHomotopy centerV n c) =
      subdivisionHomotopy centerW n (mapVertices f n c) := by
  induction n with
  | zero => simp only [subdivisionHomotopy_zero, map_zero]
  | succ n ih =>
    have hl : (mapVertices f (n + 2)).comp (subdivisionHomotopy centerV (n + 1)) =
        (subdivisionHomotopy centerW (n + 1)).comp (mapVertices f (n + 1)) := by
      apply linearMap_ext_on_generators
      intro v
      simp only [LinearMap.comp_apply, mapVertices_generator, subdivisionHomotopy_succ_generator]
      rw [mapVertices_cone]
      simp only [map_add, mapVertices_subdivision f centerV centerW hCenter, ih,
        ← boundary_mapVertices]
      simp only [mapVertices_generator, comp_apply]
    exact LinearMap.congr_fun hl c

end MinMax.SimplexChains
