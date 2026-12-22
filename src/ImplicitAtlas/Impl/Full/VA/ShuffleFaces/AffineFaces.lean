import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-!
# Pardon, Remark 4.2.2: the three face formulas of the product-simplex subdivision

For an ordered sequence of vertices `v : Fin (n+1) → Fin (a+1) × Fin (b+1)` of the product
`Δᵃ × Δᵇ`, `affineProd σ τ v : Δⁿ → X × Y` is the composite of `σ × τ` with the affine map
`Δⁿ → Δᵃ × Δᵇ` obtained by merging barycentric coordinates in each of the two factors.
The lattice-path simplex `shuffleSimplex π σ τ` is `affineProd σ τ π.pos`.  Deleting a vertex and
inserting a missing label in either factor are all instances of naturality of `affineProd`.
Since `affineProd` depends only on the sequence of vertices, the two descriptions of a corner take
the same value automatically.
-/

open CategoryTheory AlgebraicTopology
noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

namespace AffineFaces

/-- The affine map `Δⁿ → Δʳ` determined by the vertex map `w`: barycentric coordinates are added
over the fibres of `w`. -/
def point {n r : ℕ} (w : Fin (n+1) → Fin (r+1)) (u : HA.stdSimplex n) : HA.stdSimplex r :=
  ⟨fun i => ∑ k : Fin (n+1), u.val k * (if w k = i then 1 else 0), by
    show (∑ i : Fin (r+1), ∑ k : Fin (n+1), u.val k * (if w k = i then (1 : NNReal) else 0)) = 1
    have hu : (∑ i : Fin (n+1), u.val i) = 1 := u.2
    rw [Finset.sum_comm]
    have h : ∀ k : Fin (n+1),
        (∑ i : Fin (r+1), u.val k * (if w k = i then (1 : NNReal) else 0)) = u.val k := by
      intro k
      rw [← Finset.mul_sum]
      simp [Finset.sum_ite_eq]
    simp only [h]
    exact hu⟩

theorem continuous_point {n r : ℕ} (w : Fin (n+1) → Fin (r+1)) : Continuous (point w) :=
  (continuous_pi fun _ => continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).mul continuous_const).subtype_mk
      fun u => (point w u).2

/-- The value of the realized simplicial map: add the coordinates over each fibre. -/
theorem toTop_val {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (u : HA.stdSimplex n) (j : Fin (m+1)) :
    (SimplexCategory.toTop.map f u).val j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n+1) => f.toOrderHom k = j), u.val k := by
  convert SimplexCategory.coe_toTopMap f u j using 2
  ext k
  simp only [Finset.mem_filter]
  exact Iff.rfl

/-- Naturality in the source: restricting along a simplicial map precomposes the vertex map. -/
theorem point_toTop {n m r : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (w : Fin (m+1) → Fin (r+1)) (u : HA.stdSimplex n) :
    point w (SimplexCategory.toTop.map f u) = point (fun k => w (f.toOrderHom k)) u := by
  apply Subtype.ext
  funext i
  change (∑ j : Fin (m+1),
      (SimplexCategory.toTop.map f u).val j * (if w j = i then (1 : NNReal) else 0)) =
    ∑ k : Fin (n+1), u.val k * (if w (f.toOrderHom k) = i then 1 else 0)
  simp only [toTop_val]
  rw [← Finset.sum_fiberwise Finset.univ (fun k : Fin (n+1) => (f.toOrderHom k : Fin (m+1)))
    (fun k => u.val k * (if w (f.toOrderHom k) = i then (1 : NNReal) else 0))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e : (f.toOrderHom k : Fin (m+1)) = j := (Finset.mem_filter.1 hk).2
  rw [e]

/-- Naturality in the target: a simplicial map postcomposes the vertex map. -/
theorem toTop_point {n m r : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk r)
    (w : Fin (n+1) → Fin (m+1)) (u : HA.stdSimplex n) :
    SimplexCategory.toTop.map f (point w u) = point (fun k => f.toOrderHom (w k)) u := by
  apply Subtype.ext
  funext j
  rw [toTop_val]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (m+1) => f.toOrderHom i = j),
      ∑ k : Fin (n+1), u.val k * (if w k = i then (1 : NNReal) else 0)) =
    ∑ k : Fin (n+1), u.val k * (if f.toOrderHom (w k) = j then 1 else 0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  congr 1
  simp

section Prod

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular simplex of `X × Y` attached to a sequence of vertices of `Δᵃ × Δᵇ`. -/
def affineProd {n a b : ℕ} (σ : C(HA.stdSimplex a, X)) (τ : C(HA.stdSimplex b, Y))
    (v : Fin (n+1) → Fin (a+1) × Fin (b+1)) : C(HA.stdSimplex n, X × Y) :=
  (ContinuousMap.prodMap σ τ).comp
    ⟨fun u => (point (fun k => (v k).1) u, point (fun k => (v k).2) u),
      (continuous_point _).prod_mk (continuous_point _)⟩

theorem shuffleSimplex_eq {a b : ℕ} (π : LatticePath a b) (σ : C(HA.stdSimplex a, X))
    (τ : C(HA.stdSimplex b, Y)) : shuffleSimplex π σ τ = affineProd σ τ π.pos := rfl

theorem affineProd_comp {n m a b : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (σ : C(HA.stdSimplex a, X)) (τ : C(HA.stdSimplex b, Y))
    (v : Fin (m+1) → Fin (a+1) × Fin (b+1)) :
    (affineProd σ τ v).comp (SimplexCategory.toTop.map f) =
      affineProd σ τ (fun k => v (f.toOrderHom k)) := by
  refine ContinuousMap.ext fun u => ?_
  show (σ (point (fun k => (v k).1) (SimplexCategory.toTop.map f u)),
      τ (point (fun k => (v k).2) (SimplexCategory.toTop.map f u))) = _
  rw [point_toTop, point_toTop]
  rfl

theorem affineProd_left {n a a' b : ℕ} (f : SimplexCategory.mk a ⟶ SimplexCategory.mk a')
    (σ : C(HA.stdSimplex a', X)) (τ : C(HA.stdSimplex b, Y))
    (v : Fin (n+1) → Fin (a+1) × Fin (b+1)) :
    affineProd (σ.comp (SimplexCategory.toTop.map f)) τ v =
      affineProd σ τ (fun k => (f.toOrderHom (v k).1, (v k).2)) := by
  refine ContinuousMap.ext fun u => ?_
  show (σ (SimplexCategory.toTop.map f (point (fun k => (v k).1) u)),
      τ (point (fun k => (v k).2) u)) = _
  rw [toTop_point]
  rfl

theorem affineProd_right {n a b b' : ℕ} (f : SimplexCategory.mk b ⟶ SimplexCategory.mk b')
    (σ : C(HA.stdSimplex a, X)) (τ : C(HA.stdSimplex b', Y))
    (v : Fin (n+1) → Fin (a+1) × Fin (b+1)) :
    affineProd σ (τ.comp (SimplexCategory.toTop.map f)) v =
      affineProd σ τ (fun k => ((v k).1, f.toOrderHom (v k).2)) := by
  refine ContinuousMap.ext fun u => ?_
  show (σ (point (fun k => (v k).1) u),
      τ (SimplexCategory.toTop.map f (point (fun k => (v k).2) u))) = _
  rw [toTop_point]
  rfl

theorem affineProd_cast {m n a b : ℕ} (h : m = n) (σ : C(HA.stdSimplex a, X))
    (τ : C(HA.stdSimplex b, Y)) (v : Fin (m+1) → Fin (a+1) × Fin (b+1)) :
    affineProd σ τ (fun k : Fin (n+1) => v (Fin.cast (by omega) k)) =
      cast (congrArg (fun n => C(HA.stdSimplex n, X × Y)) h) (affineProd σ τ v) := by
  subst n
  rfl

end Prod

end AffineFaces
open AffineFaces

/-- Pardon, Remark 4.2.2: deleting a vertex of a lattice-path simplex, and inserting a missing
label in the first or in the second factor, are the three kinds of standard face composites. -/
theorem shuffle_affine_faces :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (τ : C(HA.stdSimplex (q+1), Y)),
    ∃ F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → C(HA.stdSimplex (p+1+q), X × Y),
      (∀ (π : HA.LatticePath (p+1) (q+1)) (i : Fin (p+1+q+2)),
        F (fun k => π.pos (i.succAbove k)) =
        (HA.shuffleSimplex π σ τ).comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) ∧
      (∀ (j : Fin (p+2)) (ρ : HA.LatticePath p (q+1)),
        F (fun k =>
        let z := ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)
        (j.succAbove z.1, z.2)) =
        cast (congrArg (fun n => C(HA.stdSimplex n, X × Y))
          (show p+(q+1) = p+1+q by omega))
        (HA.shuffleSimplex ρ (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ j))) τ)) ∧
      (∀ (j : Fin (q+2)) (ρ : HA.LatticePath (p+1) q),
        F (fun k => ((ρ.pos k).1, j.succAbove (ρ.pos k).2)) =
        HA.shuffleSimplex ρ σ (τ.comp (SimplexCategory.toTop.map (SimplexCategory.δ j)))) := by
  intro X Y _ _ p q σ τ
  refine ⟨affineProd σ τ, ?_, ?_, ?_⟩
  · intro π i
    exact (affineProd_comp (SimplexCategory.δ i) σ τ π.pos).symm
  · intro j ρ
    rw [shuffleSimplex_eq, affineProd_left]
    exact affineProd_cast (show p+(q+1) = p+1+q by omega) σ τ
      (fun k => (j.succAbove (ρ.pos k).1, (ρ.pos k).2))
  · intro j ρ
    exact (affineProd_right (SimplexCategory.δ j) σ τ ρ.pos).symm

end ImplicitAtlas.Full.VA
end
