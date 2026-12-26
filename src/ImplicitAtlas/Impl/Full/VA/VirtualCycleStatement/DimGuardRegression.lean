import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-!
# Regression checks for the dimension guard on `VA.VirtualCycle` (FIX_VA_VIRTUAL_CYCLE_DIM_GUARD)

The unguarded second conjunct of `VA.VirtualCycle` was refuted by the empty atlas of virtual
dimension `-1` (`docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/Refute.lean`): both
`DeformationManifoldStatement` and `BoundaryTameEmbeddingStatement` ask for `n : ℕ` with
`(n : ℤ) = d + dim E_𝒜 + #I`, which is impossible for `d = -1`, `ι = ∅`, `I = ∅`.

The repaired statement guards both clauses by `0 ≤ d + dim E_𝒜 + #I`.  These checks, which do
not assume `VirtualCycle`, verify:

* for the empty atlas with `d = -1`, the unguarded statements are still false, while the guard
  is false and the guarded implications are therefore vacuously true (no contradiction remains);
* for the empty atlas with `d = 0`, the guard holds and both manifold statements are actually
  true (charts on the empty space).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.DimGuardRegression

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

/-! ### The empty labels, charts and atlas -/

/-- The empty labels: no indices, trivial groups and zero obstruction spaces. -/
def emptyLab : GA.Labels.{0,0} Empty where
  Γ := fun a => a.elim
  group := fun a => a.elim
  finiteGroup := fun a => a.elim
  E := fun a => a.elim
  normed := fun a => a.elim
  normedSpace := fun a => a.elim
  finiteDimensional := fun a => a.elim
  ρ := fun a => a.elim

/-- The empty thickening charts (every `X_I` is the empty type). -/
def emptyCharts : GA.Charts.{0,0,0} emptyLab where
  space _ := Empty
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ a := a.val.elim
  continuous_coord _ a := a.val.elim
  coord_act _ a := a.val.elim
  foot _ _ := ∅
  foot_open _ _ _ := isOpen_empty
  foot_act _ _ _ _ _ h := h
  reg _ := ∅
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

instance (I J : Finset Empty) : IsEmpty ↥(GA.extraZero emptyCharts I J) :=
  ⟨fun y => Empty.elim y.val⟩

instance (I J : Finset Empty) : IsEmpty ↥(emptyCharts.foot I J) :=
  ⟨fun y => Empty.elim y.val⟩

/-- The empty footprints: every domain and target is empty. -/
def emptyFootprints : GA.Footprints emptyCharts where
  psi I J _ y := isEmptyElim y
  cont _ _ _ := continuous_iff_continuousAt.2 fun y => isEmptyElim y
  opn I J _ U _ := by
    rw [Set.eq_empty_of_isEmpty (_ '' U)]
    exact isOpen_empty
  surj _ _ _ x := isEmptyElim x
  orbit _ _ _ y _ := isEmptyElim y
  equivariant _ _ _ _ y := isEmptyElim y

/-- The empty atlas on `X = Empty`, `ι = Empty`, of arbitrary virtual dimension `d`. -/
def emptyAtlas (d : ℤ) : GA.Atlas Empty Empty d where
  lab := emptyLab
  charts := emptyCharts
  transitions := emptyFootprints
  base := Homeomorph.refl Empty
  compatible := by
    refine ⟨fun _ x => Empty.elim x, fun _ _ _ _ _ z => Empty.elim z,
      fun _ _ _ y => Empty.elim y, fun I => ?_, fun I J K _ _ => ?_,
      fun _ _ _ _ y => Empty.elim y, fun _ _ y => Empty.elim y⟩
    · exact Set.eq_univ_of_forall fun x => Empty.elim x
    · exact Set.inter_self _
  reg_open _ := isOpen_empty
  lifts _ _ _ y := Empty.elim y
  covering x := Empty.elim x

/-! ### Dimension of the empty atlas -/

theorem dimE_emptyAtlas_univ (d : ℤ) :
    GA.dimE (emptyAtlas d).lab Finset.univ = 0 := by
  simp [GA.dimE, emptyAtlas, emptyLab, Finset.univ_eq_empty]

theorem card_finset_empty (I : Finset Empty) : I.card = 0 := by
  have hI : I = ∅ := by
    ext a
    exact Empty.elim a
  simp [hI]

/-! ### The dimension guard -/

/-- The nonnegativity guard of the repaired conjunct at `I : Finset Empty`. -/
def guard (d : ℤ) (I : Finset Empty) : Prop :=
  0 ≤ d + (GA.dimE (emptyAtlas d).lab Finset.univ : ℤ) + (I.card : ℤ)

theorem guard_false_neg (I : Finset Empty) : ¬ guard (-1) I := by
  unfold guard
  rw [dimE_emptyAtlas_univ, card_finset_empty]
  norm_num

theorem guard_true_zero (I : Finset Empty) : guard 0 I := by
  unfold guard
  rw [dimE_emptyAtlas_univ, card_finset_empty]
  norm_num

/-! ### The empty atlas with negative virtual dimension `-1` -/

/-- The unguarded statements are false on the `d = -1` empty atlas. -/
theorem neg_not_deformationManifold :
    ¬ DeformationManifoldStatement (A := emptyAtlas (-1)) ∅ ∅ := by
  rintro ⟨n, H, hs, hr, I₀, C, hn, _⟩
  rw [dimE_emptyAtlas_univ] at hn
  simp at hn

theorem neg_not_boundaryTameEmbedding :
    ¬ BoundaryTameEmbeddingStatement (A := emptyAtlas (-1)) ∅ ∅ := by
  rintro ⟨n, H, hs, hr, I₀, C, B, hn, _⟩
  rw [dimE_emptyAtlas_univ] at hn
  simp at hn

/-- With the guard, both conclusions are vacuously true for every `I J` in the `d = -1`
empty atlas: there is no contradiction anymore. -/
theorem neg_guarded_deformationManifold (I J : Finset Empty) :
    guard (-1) I → DeformationManifoldStatement (A := emptyAtlas (-1)) I J :=
  fun h => absurd h (guard_false_neg I)

theorem neg_guarded_boundaryTameEmbedding (I J : Finset Empty) :
    guard (-1) I → BoundaryTameEmbeddingStatement (A := emptyAtlas (-1)) I J :=
  fun h => absurd h (guard_false_neg I)

/-! ### The empty atlas with nonnegative virtual dimension `0` -/

theorem zero_deformationManifold :
    DeformationManifoldStatement (A := emptyAtlas 0) ∅ ∅ := by
  refine ⟨0, ℝ, inferInstance, inferInstance, modelWithCornersSelf ℝ ℝ, ∅, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dimE_emptyAtlas_univ, card_finset_empty]
    norm_num
  · ext p
    exact Empty.elim p.val.2.2
  · intro e he
    exact (Set.not_mem_empty e he).elim
  · intro e he
    exact (Set.not_mem_empty e he).elim
  · intro p
    exact Empty.elim p.val.2.2

theorem zero_boundaryTameEmbedding :
    BoundaryTameEmbeddingStatement (A := emptyAtlas 0) ∅ ∅ := by
  refine ⟨0, ℝ, inferInstance, inferInstance, modelWithCornersSelf ℝ ℝ, ∅, ∅,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dimE_emptyAtlas_univ, card_finset_empty]
    norm_num
  · ext p
    exact Empty.elim p.val.2.2
  · intro e he
    exact (Set.not_mem_empty e he).elim
  · intro e he
    exact (Set.not_mem_empty e he).elim
  · ext p
    exact Empty.elim p.val.val.2.2
  · intro e he
    exact (Set.not_mem_empty e he).elim
  · intro e he
    exact (Set.not_mem_empty e he).elim

/-- The guard is satisfied at `d = 0`, so the guarded forms recover the actual statements. -/
theorem zero_guarded_deformationManifold :
    guard 0 ∅ → DeformationManifoldStatement (A := emptyAtlas 0) ∅ ∅ :=
  fun _ => zero_deformationManifold

theorem zero_guarded_boundaryTameEmbedding :
    guard 0 ∅ → BoundaryTameEmbeddingStatement (A := emptyAtlas 0) ∅ ∅ :=
  fun _ => zero_boundaryTameEmbedding

end ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.DimGuardRegression
end
