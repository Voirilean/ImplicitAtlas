import ImplicitAtlas.Specs.Full.SA.SteenrodChains

/-!
# Regression tests for `SA.IsFiniteCWComplex`

The predicate requires finitely many cells.  A finite CW complex in this sense is compact, so an
infinite discrete space such as `ℕ` is excluded, while finite discrete spaces satisfy it.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.Full.SA
namespace FiniteCWRegression

/-! ### Attaching no cells -/

theorem isIso_sigmaMap_of_isEmpty {ι : Type} [IsEmpty ι] {A B : ι → TopCat.{0}}
    (h : ∀ i, A i ⟶ B i) : IsIso (Limits.Sigma.map h) :=
  ⟨Limits.Sigma.desc (fun i => isEmptyElim i),
    Limits.Sigma.hom_ext _ _ (fun i => isEmptyElim i),
    Limits.Sigma.hom_ext _ _ (fun i => isEmptyElim i)⟩

/-- A skeleton above which no cell is attached is homeomorphic to the next one. -/
theorem nonempty_sk_homeomorph_of_isEmpty_cells (K : CWComplex.{0}) (n : ℕ)
    [IsEmpty (K.attachCells n).cells] :
    Nonempty ((K.sk n : Type) ≃ₜ (K.sk (n + 1) : Type)) := by
  haveI : IsIso (Limits.Sigma.map (fun _ : (K.attachCells n).cells =>
      RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1))) :=
    isIso_sigmaMap_of_isEmpty _
  exact ⟨TopCat.homeoOfIso
    (asIso (pushout.inl _ _) ≪≫ (K.attachCells n).iso_pushout.symm)⟩

/-! ### Compactness -/

instance compactSpace_disk (m : ℤ) : CompactSpace (TopCat.disk.{0} m) := by
  haveI : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.toNat)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact inferInstanceAs
    (CompactSpace (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.toNat)) 1)))

/-- Attaching finitely many compact cells to a compact space gives a compact space. -/
theorem compactSpace_pushout {ι : Type} [Finite ι] {A X D : TopCat.{0}} [CompactSpace X]
    [CompactSpace D] (f : (∐ fun _ : ι => A) ⟶ X) (g : (∐ fun _ : ι => A) ⟶ ∐ fun _ : ι => D) :
    CompactSpace (pushout f g : TopCat.{0}) := by
  have hcover : (Set.univ : Set (pushout f g : TopCat.{0})) =
      Set.range (pushout.inl f g) ∪
        ⋃ k : ι, Set.range (Limits.Sigma.ι (fun _ : ι => D) k ≫ pushout.inr f g) := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨j, z, hz⟩ := Concrete.colimit_exists_rep (span f g) x
    rcases j with _ | _ | _
    · refine Or.inl ⟨f z, ?_⟩
      rw [← hz, ← colimit.w (span f g) WalkingSpan.Hom.fst]
      rfl
    · exact Or.inl ⟨z, hz⟩
    · obtain ⟨⟨k⟩, w, hw⟩ := Concrete.colimit_exists_rep (Discrete.functor fun _ : ι => D) z
      refine Or.inr (Set.mem_iUnion.2 ⟨k, w, ?_⟩)
      rw [← hz, ← hw]
      rfl
  refine ⟨?_⟩
  rw [hcover]
  refine (isCompact_range (pushout.inl f g).continuous).union (isCompact_iUnion fun k => ?_)
  exact isCompact_range (Limits.Sigma.ι (fun _ : ι => D) k ≫ pushout.inr f g).continuous

/-- A skeleton with finitely many cells is compact. -/
theorem compactSpace_sk (K : CWComplex.{0}) :
    ∀ n, (∀ m < n, Finite (K.attachCells m).cells) → CompactSpace (K.sk n)
  | 0, _ => by
    haveI : IsEmpty (K.sk 0) := K.isEmpty_sk_zero
    infer_instance
  | n + 1, h => by
    haveI : CompactSpace (K.sk n) :=
      compactSpace_sk K n fun m hm => h m (Nat.lt_succ_of_lt hm)
    haveI : Finite (K.attachCells n).cells := h n (Nat.lt_succ_self n)
    haveI := compactSpace_pushout (Limits.Sigma.desc (K.attachCells n).attachMaps)
      (Limits.Sigma.map fun _ : (K.attachCells n).cells =>
        RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1))
    exact (TopCat.homeoOfIso (K.attachCells n).iso_pushout).symm.compactSpace

/-- A finite CW complex is compact. -/
theorem compactSpace_of_isFiniteCWComplex {X : Type} [TopologicalSpace X]
    (h : IsFiniteCWComplex X) : CompactSpace X := by
  obtain ⟨K, n₀, ⟨e⟩, hfin, -⟩ := h
  haveI := compactSpace_sk K n₀ hfin
  exact e.symm.compactSpace

/-- The skeletons of a finite CW complex are stationary from the presenting index on. -/
theorem exists_stationary_of_isFiniteCWComplex {X : Type} [TopologicalSpace X]
    (h : IsFiniteCWComplex X) :
    ∃ (K : CWComplex.{0}) (n₀ : ℕ), Nonempty (X ≃ₜ (K.sk n₀ : Type)) ∧
      ∀ n ≥ n₀, Nonempty ((K.sk n : Type) ≃ₜ (K.sk (n + 1) : Type)) := by
  obtain ⟨K, n₀, e, -, hempty⟩ := h
  refine ⟨K, n₀, e, fun n hn => ?_⟩
  haveI := hempty n hn
  exact nonempty_sk_homeomorph_of_isEmpty_cells K n

/-! ### Infinite discrete spaces are excluded -/

theorem not_isFiniteCWComplex_of_infinite_discrete (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] : ¬ IsFiniteCWComplex X := by
  intro h
  haveI := compactSpace_of_isFiniteCWComplex h
  haveI : Finite X := finite_of_compact_of_discrete
  exact not_finite X

/-- The discrete space `ℕ`, which refuted the finite CW comparison for the earlier predicate. -/
theorem not_isFiniteCWComplex_nat : ¬ IsFiniteCWComplex ℕ :=
  not_isFiniteCWComplex_of_infinite_discrete ℕ

/-! ### Finite discrete spaces are finite CW complexes -/

section Discrete

variable (α : Type) [TopologicalSpace α] [DiscreteTopology α]

private abbrev S0 : TopCat.{0} := TopCat.sphere (((0 : ℕ) : ℤ) - 1)

private abbrev D0 : TopCat.{0} := TopCat.disk (((0 : ℕ) : ℤ) - 1 + 1)

private instance : IsEmpty S0 := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨p, hp⟩⟩ := x
  have h0 : p = 0 := PiLp.ext fun i => Fin.elim0 i
  subst h0
  simp at hp

private instance : IsEmpty ((forget TopCat.{0}).obj S0) := inferInstanceAs (IsEmpty S0)

private instance : Subsingleton D0 := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, ha⟩⟩ := x
  obtain ⟨⟨b, hb⟩⟩ := y
  have h0 : a = b := PiLp.ext fun i => Fin.elim0 i
  subst h0
  rfl

private def center : D0 := ULift.up ⟨0, by simp⟩

private def attach (_ : α) : S0 ⟶ TopCat.of PEmpty.{1} :=
  ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩

private abbrev f0 : (∐ fun _ : α => S0) ⟶ TopCat.of PEmpty.{1} := Limits.Sigma.desc (attach α)

private abbrev g0 : (∐ fun _ : α => S0) ⟶ ∐ fun _ : α => D0 :=
  Limits.Sigma.map fun _ => RelativeCWComplex.sphereInclusion (((0 : ℕ) : ℤ) - 1)

private def X1 : TopCat.{0} := pushout (f0 α) (g0 α)

private def skeleton : ℕ → TopCat.{0}
  | 0 => TopCat.of PEmpty.{1}
  | _ + 1 => X1 α

private def cellsSucc (n : ℕ) :
    RelativeCWComplex.AttachCells (((n + 1 : ℕ) : ℤ) - 1) (X1 α) (X1 α) := by
  haveI : IsIso (Limits.Sigma.map (fun _ : PEmpty.{1} =>
      RelativeCWComplex.sphereInclusion.{0} (((n + 1 : ℕ) : ℤ) - 1))) :=
    isIso_sigmaMap_of_isEmpty _
  exact
    { cells := PEmpty.{1}
      attachMaps := fun e => e.elim
      iso_pushout := asIso (pushout.inl _ _) }

private def complex : CWComplex.{0} where
  sk := skeleton α
  attachCells n :=
    match n with
    | 0 => { cells := α, attachMaps := attach α, iso_pushout := Iso.refl _ }
    | m + 1 => cellsSucc α m
  isEmpty_sk_zero := show IsEmpty PEmpty.{1} from inferInstance

private def toPoint (k : α) : X1 α :=
  (Limits.Sigma.ι (fun _ : α => D0) k ≫ pushout.inr (f0 α) (g0 α)) center

private def toX : TopCat.of α ⟶ X1 α :=
  haveI : DiscreteTopology (TopCat.of α) := inferInstanceAs (DiscreteTopology α)
  (⟨toPoint α, continuous_of_discreteTopology⟩ : C(α, X1 α))

private def emptyMap : TopCat.of PEmpty.{1} ⟶ TopCat.of α :=
  haveI : DiscreteTopology (TopCat.of PEmpty.{1}) := inferInstanceAs (DiscreteTopology PEmpty)
  (⟨fun x => x.elim, continuous_of_discreteTopology⟩ : C(PEmpty.{1}, α))

private def diskMap : (∐ fun _ : α => D0) ⟶ TopCat.of α :=
  Limits.Sigma.desc fun k => ⟨fun _ => k, continuous_const⟩

private def ofX : X1 α ⟶ TopCat.of α :=
  pushout.desc (emptyMap α) (diskMap α) (by
    refine Limits.Sigma.hom_ext _ _ (fun k => ?_)
    ext x
    exact isEmptyElim x)

private theorem ofX_toX (k : α) : ofX α (toX α k) = k := by
  have h : (Limits.Sigma.ι (fun _ : α => D0) k ≫ pushout.inr (f0 α) (g0 α)) ≫ ofX α =
      (⟨fun _ => k, continuous_const⟩ : D0 ⟶ TopCat.of α) := by
    rw [Category.assoc]
    unfold ofX
    rw [pushout.inr_desc]
    unfold diskMap
    rw [Limits.Sigma.ι_desc]
  exact congrArg (fun f : D0 ⟶ TopCat.of α => (f : C(D0, α)) center) h

private theorem toX_ofX : ofX α ≫ toX α = 𝟙 (X1 α) := by
  unfold X1
  apply pushout.hom_ext
  · ext x
    exact isEmptyElim (show PEmpty.{1} from x)
  · refine Limits.Sigma.hom_ext _ _ (fun k => ?_)
    have h1 : pushout.inr (f0 α) (g0 α) ≫ ofX α = diskMap α := pushout.inr_desc _ _ _
    have h2 : Limits.Sigma.ι (fun _ : α => D0) k ≫ diskMap α =
        (⟨fun _ => k, continuous_const⟩ : D0 ⟶ TopCat.of α) := Limits.Sigma.ι_desc _ _
    change Limits.Sigma.ι (fun _ : α => D0) k ≫ (pushout.inr (f0 α) (g0 α) ≫ ofX α ≫ toX α) =
      Limits.Sigma.ι (fun _ : α => D0) k ≫
        (pushout.inr (f0 α) (g0 α) ≫ 𝟙 (pushout (f0 α) (g0 α)))
    rw [← Category.assoc (pushout.inr (f0 α) (g0 α)), h1, ← Category.assoc, h2]
    refine ContinuousMap.ext (fun (d : D0) => ?_)
    rw [Subsingleton.elim d center]
    rfl

private def homeo : α ≃ₜ X1 α where
  toFun := toX α
  invFun := ofX α
  left_inv := ofX_toX α
  right_inv y := congrArg (fun f : X1 α ⟶ X1 α => (f : C(X1 α, X1 α)) y) (toX_ofX α)
  continuous_toFun := ContinuousMap.continuous (toX α : C(α, X1 α))
  continuous_invFun := ContinuousMap.continuous (ofX α : C(X1 α, α))

/-- A finite discrete space is a finite CW complex with one `0`-cell for each point. -/
theorem isFiniteCWComplex_of_finite_discrete [Finite α] : IsFiniteCWComplex α := by
  refine ⟨complex α, 1, ⟨homeo α⟩, fun n hn => ?_, fun n hn => ?_⟩
  · obtain rfl : n = 0 := by omega
    exact inferInstanceAs (Finite α)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact inferInstanceAs (IsEmpty PEmpty.{1})

end Discrete

theorem isFiniteCWComplex_punit : IsFiniteCWComplex PUnit.{1} :=
  isFiniteCWComplex_of_finite_discrete PUnit

theorem isFiniteCWComplex_fin (m : ℕ) : IsFiniteCWComplex (Fin m) :=
  isFiniteCWComplex_of_finite_discrete (Fin m)

end FiniteCWRegression
end ImplicitAtlas.Full.SA
end
