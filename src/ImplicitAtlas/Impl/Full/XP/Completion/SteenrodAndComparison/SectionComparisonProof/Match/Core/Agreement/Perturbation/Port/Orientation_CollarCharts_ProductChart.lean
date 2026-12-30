import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
/-!
# Product charts in the collar of a collared family

McDuff–Wehrheim, Prop. 8.1.13(ii), Lemma 7.2.11 (pp. 137–138).  Over a time interval `J` on which
the family `P` is constant equal to `σ`, the zero set `track s P` equals `J × zeros (s+σ)`.
Multiplying a chart of `zeros (s+σ)` by a time translation gives a chart of `track s P`
centred at `(t, x)` with the product formula.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology Topology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

/-- Split off the first coordinate: `ℝ^{d+1} ≃ₜ ℝ × ℝ^d`. -/
def splitFirst (d : ℕ) : Rn (d+1) ≃ₜ ℝ × Rn d where
  toFun u := (u 0, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i : Fin d => u i.succ))
  invFun v := (WithLp.equiv 2 (Fin (d+1) → ℝ)).symm (Fin.cons v.1 (fun i : Fin d => v.2 i))
  left_inv u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv v := by
    ext i
    · simp
    · simp
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · exact (EuclideanSpace.proj (0 : Fin (d+1))).continuous
    · exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous)
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simpa using (EuclideanSpace.proj j).continuous.comp continuous_snd

theorem splitFirst_apply (d : ℕ) (u : Rn (d+1)) :
    splitFirst d u = (u 0, (fun i : Fin d => u i.succ : Rn d)) := rfl

section Slab
variable {B : Type} [TopologicalSpace B] (T : Set (ℝ × B)) (M : Set B) (J : Set ℝ)
  (hT : ∀ p : ℝ × B, p.1 ∈ J → (p ∈ T ↔ p.2 ∈ M)) (t : ℝ) (htJ : t ∈ J) (x : ↥M)

open Classical in
/-- Forward map of the slab chart (default value outside the slab). -/
def slabFwd : ℝ × ↥M → ↥T := fun z =>
  if h : z.1 ∈ J then ⟨(z.1, z.2.val), (hT _ h).2 z.2.2⟩
  else ⟨(t, x.val), (hT (t, x.val) htJ).2 x.2⟩

open Classical in
/-- Inverse map of the slab chart (default value outside the slab). -/
def slabInv : ↥T → ℝ × ↥M := fun w =>
  if h : w.val.1 ∈ J then (w.val.1, ⟨w.val.2, (hT _ h).1 w.2⟩) else (t, x)

theorem slabFwd_of_mem {z : ℝ × ↥M} (hz : z.1 ∈ J) :
    (slabFwd T M J hT t htJ x z).val = (z.1, z.2.val) := by
  unfold slabFwd
  rw [dif_pos hz]

theorem slabInv_of_mem {w : ↥T} (hw : w.val.1 ∈ J) :
    slabInv T M J hT t x w = (w.val.1, ⟨w.val.2, (hT _ hw).1 w.2⟩) := by
  unfold slabInv
  rw [dif_pos hw]

/-- The chart of a slab `J × M ⊆ T`, with default values outside. -/
def slabChart (hJ : IsOpen J) : PartialHomeomorph (ℝ × ↥M) ↥T where
  toFun := slabFwd T M J hT t htJ x
  invFun := slabInv T M J hT t x
  source := {z | z.1 ∈ J}
  target := {w | w.val.1 ∈ J}
  map_source' := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    rw [slabFwd_of_mem T M J hT t htJ x hz]
    exact hz
  map_target' := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    rw [slabInv_of_mem T M J hT t x hw]
    exact hw
  left_inv' := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    have h1 : (slabFwd T M J hT t htJ x z).val.1 ∈ J := by
      rw [slabFwd_of_mem T M J hT t htJ x hz]; exact hz
    rw [slabInv_of_mem T M J hT t x h1]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [slabFwd_of_mem T M J hT t htJ x hz]
    · simp [slabFwd_of_mem T M J hT t htJ x hz]
  right_inv' := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    rw [slabInv_of_mem T M J hT t x hw]
    have h1 : ((w.val.1, (⟨w.val.2, (hT _ hw).1 w.2⟩ : ↥M)) : ℝ × ↥M).1 ∈ J := hw
    apply Subtype.ext
    rw [slabFwd_of_mem T M J hT t htJ x h1]
  open_source := hJ.preimage continuous_fst
  open_target := hJ.preimage (continuous_fst.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun z : ℝ × ↥M => (z.1, z.2.val)) ?_ ?_
    · exact (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd)).continuousOn
    · intro z hz
      simp only [Set.mem_setOf_eq] at hz
      exact slabFwd_of_mem T M J hT t htJ x hz
  continuousOn_invFun := by
    refine ContinuousOn.prod ?_ ?_
    · refine (continuous_fst.comp continuous_subtype_val).continuousOn.congr (fun w hw => ?_)
      simp only [Set.mem_setOf_eq] at hw
      show (slabInv T M J hT t x w).1 = w.val.1
      rw [slabInv_of_mem T M J hT t x hw]
    · rw [IsInducing.subtypeVal.continuousOn_iff]
      refine ContinuousOn.congr (f := fun w : ↥T => w.val.2) ?_ ?_
      · exact (continuous_snd.comp continuous_subtype_val).continuousOn
      · intro w hw
        simp only [Set.mem_setOf_eq] at hw
        show ((slabInv T M J hT t x w).2 : B) = w.val.2
        rw [slabInv_of_mem T M J hT t x hw]

end Slab

/-- Abstract product chart: if over the open time set `J` the set `T` is `J × M`, a chart of
`M` at `x` multiplied by a time translation is a chart of `T` at `(t, x)`. -/
theorem product_chart_abstract {B : Type} [TopologicalSpace B] (T : Set (ℝ × B)) (M : Set B)
    (J : Set ℝ) (hJ : IsOpen J) (hT : ∀ p : ℝ × B, p.1 ∈ J → (p ∈ T ↔ p.2 ∈ M))
    (d : ℕ) (x : ↥M) (φ : PartialHomeomorph (Rn d) ↥M) (t : ℝ) (htJ : t ∈ J)
    (h0 : 0 ∈ φ.source) (hx : φ 0 = x) :
    ∃ (hy : (t, x.val) ∈ T) (φ' : PartialHomeomorph (Rn (d+1)) ↥T),
      0 ∈ φ'.source ∧ φ' 0 = ⟨(t, x.val), hy⟩ ∧
      ∀ u ∈ φ'.source, (fun i : Fin d => u i.succ) ∈ φ.source ∧
        (φ' u).val = (t + u 0, (φ (fun i : Fin d => u i.succ)).val) := by
  have hy : (t, x.val) ∈ T := (hT (t, x.val) htJ).2 x.2
  obtain ⟨φ', hφ'⟩ : ∃ φ' : PartialHomeomorph (Rn (d+1)) ↥T, φ' =
      (splitFirst d).toPartialHomeomorph.trans
        (((Homeomorph.addLeft t).toPartialHomeomorph.prod φ).trans
          (slabChart T M J hT t htJ x hJ)) := ⟨_, rfl⟩
  have hsrc : ∀ u : Rn (d+1), u ∈ φ'.source ↔
      ((fun i : Fin d => u i.succ : Rn d) ∈ φ.source ∧ t + u 0 ∈ J) := by
    intro u
    rw [hφ']
    simp [PartialHomeomorph.trans_source, PartialHomeomorph.prod_source, slabChart,
      splitFirst_apply, Homeomorph.toPartialHomeomorph_source, and_comm]
  have hval : ∀ u ∈ φ'.source, (φ' u).val = (t + u 0, (φ (fun i : Fin d => u i.succ : Rn d)).val) := by
    intro u hu
    obtain ⟨h1, h2⟩ := (hsrc u).1 hu
    rw [hφ']
    show (slabFwd T M J hT t htJ x ((t + u 0, φ (fun i : Fin d => u i.succ : Rn d)))).val = _
    exact slabFwd_of_mem T M J hT t htJ x h2
  refine ⟨hy, φ', ?_, ?_, ?_⟩
  · rw [hsrc]
    refine ⟨?_, by simpa using htJ⟩
    simpa using h0
  · have h0' : (0 : Rn (d+1)) ∈ φ'.source := by
      rw [hsrc]
      refine ⟨?_, by simpa using htJ⟩
      simpa using h0
    apply Subtype.ext
    rw [hval 0 h0']
    have : (fun i : Fin d => (0 : Rn (d+1)) i.succ : Rn d) = 0 := by
      ext i; simp
    rw [this, hx]
    simp
  · intro u hu
    exact ⟨((hsrc u).1 hu).1, hval u hu⟩

/-- MW Prop. 8.1.13(ii), Lemma 7.2.11: product charts in the collar of a collared family. -/
theorem collar_product_chart {B : Type} [TopologicalSpace B] [T2Space B]
    
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (_ : orientedPair oB oE)
    (s : Sec n r E) (d : ℕ) (_ : d + r = n)
    (p q : Sec n r E) (P : ℝ → Sec n r E) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1 / 2)
    (hp : ∀ t ≤ ε, P t = p) (hq : ∀ t ≥ 1 - ε, P t = q)
    (σ : Sec n r E) (e : ℝ) (hσ : (e = 0 ∧ σ = p) ∨ (e = 1 ∧ σ = q))
    (x : ↥(zeros (s + σ))) (φ : PartialHomeomorph (Rn d) ↥(zeros (s + σ))) (a : ℚ)
    (hz : zeroChart oB oE (s + σ) x φ a)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hte : |t - e| < ε) :
    ∃ (hy : (t, x.val) ∈ track s P) (φ' : PartialHomeomorph (Rn (d+1)) ↥(track s P)),
      0 ∈ φ'.source ∧ φ' 0 = ⟨(t,x.val), hy⟩ ∧
      ∀ u ∈ φ'.source, (fun i : Fin d => u i.succ) ∈ φ.source ∧
        (φ' u).val = (t + u 0, (φ (fun i : Fin d => u i.succ)).val) := by
  have hPσ : ∀ t' : ℝ, |t' - e| < ε → P t' = σ := by
    intro t' h
    rw [abs_lt] at h
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp t' (by linarith [h.2])
    · exact hq t' (by linarith [h.1])
  have hJ : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (e - ε) (e + ε)) :=
    isOpen_Ioo.inter isOpen_Ioo
  have htJ : t ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (e - ε) (e + ε) := by
    refine ⟨ht, ?_⟩
    rw [abs_lt] at hte
    exact ⟨by linarith [hte.1], by linarith [hte.2]⟩
  have hT : ∀ p' : ℝ × B, p'.1 ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (e - ε) (e + ε) →
      (p' ∈ track s P ↔ p'.2 ∈ zeros (s + σ)) := by
    intro p' hp'
    have h1 : |p'.1 - e| < ε := by
      rw [abs_lt]; exact ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩
    unfold track
    simp only [Set.mem_setOf_eq]
    rw [hPσ p'.1 h1]
    exact ⟨fun h => h.2, fun h => ⟨⟨hp'.1.1.le, hp'.1.2.le⟩, h⟩⟩
  exact product_chart_abstract (track s P) (zeros (s + σ)) _ hJ hT d x φ t htJ hz.1 hz.2.1

end XT3PertGen
end
