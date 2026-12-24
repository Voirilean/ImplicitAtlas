import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

/-!
# The orientation lines are free of rank one (Pardon, Definitions 4.1.1–2)

* The local top homology of a finite dimensional real normed space at a point is free of rank one:
  the affine simplex with vertices `-∑ bᵢ, b₁, …, bₙ` contains the origin in its interior.
* The regular locus of a chart has Euclidean charts of dimension `d + dim E_I` at interior points,
  and its boundary has charts of dimension `d + dim E_I - 1` at boundary points; both come from the
  local projection model of the identity footprint.
* Excision transports the top local homology of the Euclidean space to the chart.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.LineRank

/-! ## Local top homology -/

section Top

variable (R : Type) [CommRing R]

theorem top_zero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (hn : Module.finrank ℝ V = n) : Nonempty (R ≃ₗ[R] HA.pointH R (0 : V) n) := by
  let b : Basis (Fin n) ℝ V := Module.finBasisOfFinrankEq ℝ V hn
  let v : Fin (n+1) → V := Fin.cons (-∑ i, b i) b
  have hv : AffineIndependent ℝ v := by
    apply affineIndependent_iff.mpr
    intro s c hs hc i hi
    classical
    let c' : Fin (n+1) → ℝ := fun j => if j ∈ s then c j else 0
    have h1 : ∑ j, c' j = 0 := by
      simp only [c']
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hs
    have h2 : ∑ j, c' j • v j = 0 := by
      have e : ∀ j, c' j • v j = if j ∈ s then c j • v j else 0 := fun j => by
        simp only [c']
        split
        · rfl
        · exact zero_smul _ _
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hc
    rw [Fin.sum_univ_succ] at h1 h2
    simp only [v, Fin.cons_zero, Fin.cons_succ] at h2
    have h3 : ∑ j : Fin n, (c' j.succ - c' 0) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [← h2, smul_neg]
      abel
    have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h3
    have h5 : ∀ j : Fin n, c' j.succ = c' 0 := fun j => sub_eq_zero.mp (h4 j)
    simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h6 : c' 0 = 0 := by
      have : ((n : ℝ) + 1) * c' 0 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h7 : ∀ j, c' j = 0 := by
      intro j
      refine Fin.cases h6 (fun j => ?_) j
      rw [h5, h6]
    have := h7 i
    simpa [c', hi] using this
  let w : Pt n := ⟨fun _ => ((n+1 : ℕ) : NNReal)⁻¹, by
    change (∑ _j : Fin (n+1), ((n+1 : ℕ) : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
  have hw : ∀ i, w.val i ≠ 0 := fun _ =>
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hsum : ∑ j, v j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    exact neg_add_cancel _
  have h0 : affE v w = 0 := by
    have e : affE v w = ∑ j : Fin (n+1), ((((n+1 : ℕ) : NNReal)⁻¹ : NNReal) : ℝ) • v j := rfl
    rw [e, ← Finset.smul_sum, hsum, smul_zero]
  obtain ⟨z, _, hz⟩ := HA.affineSimplex_generates R V n hn v hv (affE v) (fun _ => rfl) w hw h0
  exact ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R
    ((HA.singularPair R ({0}ᶜ : Set V)).homology n)
    ((HA.singularPair R ({0}ᶜ : Set V)).homologyπ n z)) hz⟩

theorem top_at (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (hn : Module.finrank ℝ V = n) (p : V) : Nonempty (R ≃ₗ[R] HA.pointH R p n) := by
  obtain ⟨f⟩ := top_zero R V n hn
  have h0 : (Homeomorph.addRight p) (0 : V) = p := by simp
  have g := f.trans (HA.pointHomeomorph R (Homeomorph.addRight p) (0 : V) n)
  rw [h0] at g
  exact ⟨g⟩

theorem line_of_chart {Y : Type} [TopologicalSpace Y] [T2Space Y] (n : ℕ)
    (e : PartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (y : Y) (hy : y ∈ e.source) :
    Nonempty (R ≃ₗ[R] HA.pointH R y n) := by
  obtain ⟨f⟩ := top_at R (EuclideanSpace ℝ (Fin n)) n finrank_euclideanSpace_fin (e y)
  exact ⟨f.trans (HA.pointTransport R (HA.Impl.LocalExcision.pointExcision R) e y hy n).symm⟩

theorem obs_rank {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι) :
    Nonempty (R ≃ₗ[R] ObsLine L I R) := by
  refine top_zero R (E L I) (dimE L I) ?_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort I (fun a => L.dim a)

end Top

/-! ## Charts from slices of a local model -/

/-- Restricting a partial homeomorphism `e : W → Z` to a slice `j : M → Z`, with domain a space `V`
embedded in `W`. -/
theorem chart_of_slice {V W Z M : Type} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace Z] [TopologicalSpace M] (e : PartialHomeomorph W Z) (i : V → W)
    (hi : Continuous i)
    (hemb : ∀ (f : M → V) (s : Set M), ContinuousOn (fun m => i (f m)) s → ContinuousOn f s)
    (hinj : Function.Injective i) (j : M → Z) (hj : Continuous j) (π : Z → M) (hπ : Continuous π)
    (O : Set W) (hO : IsOpen O) (hπj : ∀ m, π (j m) = m)
    (hjπ : ∀ v, i v ∈ e.source → j (π (e (i v))) = e (i v))
    (hrange : ∀ m, j m ∈ e.target → (e.symm (j m) ∈ Set.range i ↔ e.symm (j m) ∈ O))
    (hiO : ∀ v, i v ∈ O) (v₀ : V) (hv₀ : i v₀ ∈ e.source) :
    ∃ e' : PartialHomeomorph V M, v₀ ∈ e'.source := by
  classical
  let inv : M → V := fun m => if h : e.symm (j m) ∈ Set.range i then h.choose else v₀
  let T : Set M := {m | j m ∈ e.target ∧ e.symm (j m) ∈ O}
  have hinv : ∀ m ∈ T, i (inv m) = e.symm (j m) := by
    intro m hm
    have h : e.symm (j m) ∈ Set.range i := (hrange m hm.1).mpr hm.2
    simp only [inv, dif_pos h]
    exact h.choose_spec
  have hfwd : ∀ v, i v ∈ e.source → π (e (i v)) ∈ T ∧ e.symm (j (π (e (i v)))) = i v := by
    intro v hv
    have h1 := hjπ v hv
    have h2 : e.symm (j (π (e (i v)))) = i v := by rw [h1, e.left_inv hv]
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rw [h1]; exact e.map_source hv
    · rw [h2]; exact hiO v
  refine ⟨
    { toFun := fun v => π (e (i v))
      invFun := inv
      source := i ⁻¹' e.source
      target := T
      map_source' := fun v hv => (hfwd v hv).1
      map_target' := fun m hm => by
        show i (inv m) ∈ e.source
        rw [hinv m hm]
        exact e.map_target hm.1
      left_inv' := fun v hv => by
        apply hinj
        rw [hinv _ (hfwd v hv).1, (hfwd v hv).2]
      right_inv' := fun m hm => by
        show π (e (i (inv m))) = m
        rw [hinv m hm, e.right_inv hm.1, hπj]
      open_source := e.open_source.preimage hi
      open_target := (e.continuousOn_symm.comp hj.continuousOn
        (Set.mapsTo_preimage j e.target)).isOpen_inter_preimage (e.open_target.preimage hj) hO
      continuousOn_toFun := hπ.comp_continuousOn
        (e.continuousOn.comp hi.continuousOn (Set.mapsTo_preimage i e.source))
      continuousOn_invFun := hemb inv T <|
        (e.continuousOn_symm.comp hj.continuousOn (fun m (hm : m ∈ T) => hm.1)).congr
          (fun m hm => hinv m hm) }, hv₀⟩

/-! ## Charts of the regular locus -/

section Atlas

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d)

theorem projection (I : Finset ι) (y : A.Regular I) : LocalProjection A.charts d I I y.val :=
  (A.lifts I I (Finset.Subset.refl I) y.val y.val ((A.compatible.1 I y.val y.val).2 rfl)
    y.property).2.1

theorem added_unique (I : Finset ι) (u v : E A.lab (I \ I)) : u = v :=
  funext fun a => absurd (Finset.mem_sdiff.mp a.2).1 (Finset.mem_sdiff.mp a.2).2

theorem interior_chart (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I) :
    ∃ e : PartialHomeomorph (A.Regular I) (EuclideanSpace ℝ (Fin (regDim A I))),
      y ∈ e.source := by
  rcases projection A I y with ⟨m, hm, e, hye, h⟩ | ⟨_, _, _, _, hbd, _⟩
  swap
  · exact absurd hbd hy
  have hm' : regDim A I = m := by unfold regDim; omega
  rw [hm']
  refine chart_of_slice e (fun v : A.Regular I => v.val) continuous_subtype_val
    (fun f s hf => continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr hf.restrict))
    Subtype.val_injective (fun m => (m, 0)) (continuous_id.prod_mk continuous_const) Prod.fst
    continuous_fst (A.charts.reg I) (A.reg_open I) (fun _ => rfl) ?_ ?_ (fun v => v.2) y hye
  · intro v _
    exact Prod.ext rfl (added_unique A I _ _)
  · intro m _
    rw [Subtype.range_coe]

theorem boundary_chart (I : Finset ι) (y : A.Regular I) (hy : y.val ∈ A.charts.bd I) :
    ∃ e : PartialHomeomorph (BoundaryRegular A I) (EuclideanSpace ℝ (Fin (regDim A I - 1))),
      (⟨y, hy⟩ : BoundaryRegular A I) ∈ e.source := by
  rcases projection A I y with ⟨_, _, e, hye, h⟩ | ⟨m, hm, e, hye, _, h⟩
  · exact absurd hy (h _ hye).2
  have hm' : regDim A I - 1 = m := by unfold regDim; omega
  rw [hm']
  let zero : Set.Ici (0 : ℝ) := ⟨0, Set.left_mem_Ici⟩
  refine chart_of_slice e (fun w : BoundaryRegular A I => w.val.val)
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun f s hf => continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuous_induced_rng.mpr hf.restrict)))
    (Subtype.val_injective.comp Subtype.val_injective) (fun m => ((zero, m), 0))
    ((continuous_const.prod_mk continuous_id).prod_mk continuous_const) (fun z => z.1.2)
    (continuous_snd.comp continuous_fst) (A.charts.reg I) (A.reg_open I) (fun _ => rfl) ?_ ?_
    (fun v => v.val.2) ⟨y, hy⟩ hye
  · intro v hv
    have h0 : (e v.val.val).1.1.val = 0 := (h _ hv).2.mp v.2
    exact Prod.ext (Prod.ext (Subtype.ext h0.symm) rfl) (added_unique A I _ _)
  · intro m hm
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact w.val.2
    · intro hr
      have hs := e.map_target hm
      have hbd : e.symm ((zero, m), 0) ∈ A.charts.bd I := by
        refine (h _ hs).2.mpr ?_
        rw [e.right_inv hm]
      exact ⟨⟨⟨_, hr⟩, hbd⟩, rfl⟩

end Atlas

/-- **Pardon, Definitions 4.1.1–2**: the orientation lines are free of rank one, and the regular
locus and its boundary have Euclidean charts. -/
theorem lineRanks (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] :
    (∀ I : Finset ι, Nonempty (R ≃ₗ[R] ObsLine A.lab I R)) ∧
    (∀ (I : Finset ι) (y : A.Regular I), Nonempty (R ≃ₗ[R] chartLine A I y R)) ∧
    (∀ (I : Finset ι) (y : A.Regular I), y.val ∉ A.charts.bd I →
      ∃ e : PartialHomeomorph (A.Regular I) (EuclideanSpace ℝ (Fin (regDim A I))),
        y ∈ e.source) ∧
    (∀ (I : Finset ι) (y : A.Regular I) (hy : y.val ∈ A.charts.bd I),
      ∃ e : PartialHomeomorph (BoundaryRegular A I) (EuclideanSpace ℝ (Fin (regDim A I - 1))),
        (⟨y, hy⟩ : BoundaryRegular A I) ∈ e.source) := by
  refine ⟨fun I => obs_rank R A.lab I, fun I y => ?_, fun I y hy => interior_chart A I y hy,
    fun I y hy => boundary_chart A I y hy⟩
  by_cases hy : y.val ∈ A.charts.bd I
  · rw [chartLine_of_bd A I y hy R]
    obtain ⟨e, he⟩ := boundary_chart A I y hy
    exact line_of_chart R _ e ⟨y, hy⟩ he
  · rw [chartLine_of_not_bd A I y hy R]
    obtain ⟨e, he⟩ := interior_chart A I y hy
    exact line_of_chart R _ e y he

end ImplicitAtlas.Full.GA.Impl.LineRank
end
