import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdMatch
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.CompStep
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleIndex
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic

/-! Pardon, arXiv:1309.2370v6, §7.3: the two ways of composing the product steps of a triple
agree.  The new atomic indices of the two composites are matched through the complement of the old
ones, and the composites agree on seeds, obstruction vectors, times and chart points. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace (timesRight timesLeft)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc (assocData)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-! ### Index bookkeeping for a triple product -/

/-- The new indices of an inclusion of the last two factors, seen from the triple. -/
def asNewSumRight {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    (q : β ⊕ γ → δ) [Fintype ↥(Set.range q)]
    [Fintype ↥(Set.range (Sum.map (id : α → α) q ∘ Equiv.sumAssoc α β γ))] :
    NewIdx (Set.range q) ≃
      NewIdx (Set.range (Sum.map (id : α → α) q ∘ Equiv.sumAssoc α β γ)) where
  toFun m := ⟨Sum.inr m.1, mem_newSet.2 (by
    rintro ⟨((a | b) | c), h⟩
    · exact Sum.noConfusion (show (Sum.inl a : α ⊕ δ) = Sum.inr m.1 from h)
    · exact mem_newSet.1 m.2 ⟨Sum.inl b,
        Sum.inr.inj (show (Sum.inr (q (Sum.inl b)) : α ⊕ δ) = Sum.inr m.1 from h)⟩
    · exact mem_newSet.1 m.2 ⟨Sum.inr c,
        Sum.inr.inj (show (Sum.inr (q (Sum.inr c)) : α ⊕ δ) = Sum.inr m.1 from h)⟩)⟩
  invFun m :=
    match m with
    | ⟨Sum.inl a, h⟩ =>
        ((mem_newSet (S := Set.range (Sum.map (id : α → α) q ∘ Equiv.sumAssoc α β γ))).1 h
          ⟨Sum.inl (Sum.inl a), rfl⟩).elim
    | ⟨Sum.inr w, h⟩ => ⟨w, mem_newSet.2 (by
        rintro ⟨(b | c), hv⟩
        · exact mem_newSet.1 h ⟨Sum.inl (Sum.inr b), congrArg Sum.inr hv⟩
        · exact mem_newSet.1 h ⟨Sum.inr c, congrArg Sum.inr hv⟩)⟩
  left_inv n := rfl
  right_inv m := by
    obtain ⟨a | w, h⟩ := m
    · exact ((mem_newSet (S := Set.range (Sum.map (id : α → α) q ∘ Equiv.sumAssoc α β γ))).1 h
        ⟨Sum.inl (Sum.inl a), rfl⟩).elim
    · rfl

/-- The two bracketings of a triple product of index sets. -/
theorem productIndex_assoc_map {α β γ δ12 δ23 δ δ' : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ12] [DecidableEq δ23]
    (q12 : α ⊕ β ↪ δ12) (q3 : δ12 ⊕ γ ↪ δ) (q23 : β ⊕ γ ↪ δ23) (q1 : α ⊕ δ23 ↪ δ')
    (e : δ ↪ δ') (hA : ∀ a, e (q3 (Sum.inl (q12 (Sum.inl a)))) = q1 (Sum.inl a))
    (hB : ∀ b, e (q3 (Sum.inl (q12 (Sum.inr b)))) = q1 (Sum.inr (q23 (Sum.inl b))))
    (hC : ∀ c, e (q3 (Sum.inr c)) = q1 (Sum.inr (q23 (Sum.inr c))))
    (I : Finset α) (J : Finset β) (K : Finset γ) :
    ((VA.productIndex ((VA.productIndex I J).map q12) K).map q3).map e =
      (VA.productIndex I ((VA.productIndex J K).map q23)).map q1 := by
  ext w
  simp only [VA.productIndex, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
    rcases hz with ⟨d, ⟨z', hz', rfl⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases hz' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, (hA a).symm⟩
      · exact ⟨Sum.inr (q23 (Sum.inl b)),
          Or.inr ⟨q23 (Sum.inl b), ⟨Sum.inl b, Or.inl ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, (hB b).symm⟩
    · exact ⟨Sum.inr (q23 (Sum.inr c)),
        Or.inr ⟨q23 (Sum.inr c), ⟨Sum.inr c, Or.inr ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, (hC c).symm⟩
  · rintro ⟨u, hu, rfl⟩
    rcases hu with ⟨a, ha, rfl⟩ | ⟨d, ⟨z, hz, rfl⟩, rfl⟩
    · exact ⟨q3 (Sum.inl (q12 (Sum.inl a))), ⟨Sum.inl (q12 (Sum.inl a)),
        Or.inl ⟨q12 (Sum.inl a), ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hA a⟩
    · rcases hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact ⟨q3 (Sum.inl (q12 (Sum.inr b))), ⟨Sum.inl (q12 (Sum.inr b)),
          Or.inl ⟨q12 (Sum.inr b), ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hB b⟩
      · exact ⟨q3 (Sum.inr c), ⟨Sum.inr c, Or.inr ⟨c, hc, rfl⟩, rfl⟩, hC c⟩

theorem finset_heq_of_map_cast {δ δ' : Type} (h : δ = δ') (S : Finset δ) (S' : Finset δ')
    (H : S.map (Equiv.cast h).toEmbedding = S') : HEq S S' := by
  subst h
  refine heq_of_eq (Eq.trans ?_ H)
  ext x
  simp

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)


/-- The atomic indices of a product stratum coming from the two factors. -/
noncomputable abbrev pfin {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (uX : (Dg c).X.Strata X) (uY : (Dg c).X.Strata Y)
    (U : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X uX)) (V : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y uY)) : Finset (FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d uX uY)) :=
  (VA.productIndex U V).map ⟨FA.prodIdx c.subAtlas.index d uX uY,
    CellSteps.prodIdx_injective (c.productInput d) (le_refl uX) (le_refl uY)⟩

/-! ### The four product steps of a triple -/

section Assoc
variable {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
  (d₄ : FA.ProdDatum T A₁ T₂)
  (sA uA : (Dg c).X.Strata A₁) (hA : sA ≤ uA) (sB uB : (Dg c).X.Strata B) (hB : sB ≤ uB)
  (sC uC : (Dg c).X.Strata C) (hC : sC ≤ uC)
  (I1 J1 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA)) (hIJ1 : I1 ≤ J1)
  (I2 J2 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index B uB)) (hIJ2 : I2 ≤ J2)
  (I3 J3 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index C uC)) (hIJ3 : I3 ≤ J3)

/-- The product of the first two factors. -/
noncomputable abbrev k12 := kapP c d₁ sA uA hA sB uB hB I1 J1 I2 J2 hIJ1 hIJ2

/-- The product of `(A × B)` with `C`. -/
noncomputable abbrev k3 :=
  kapP c d₂ (FA.prodStratum (Dg c).X d₁ sA sB) (FA.prodStratum (Dg c).X d₁ uA uB) (prodStratum_mono (Dg c).X d₁ hA hB) sC uC hC
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3

/-- The product of the last two factors. -/
noncomputable abbrev k23 := kapP c d₃ sB uB hB sC uC hC I2 J2 I3 J3 hIJ2 hIJ3

/-- The product of `A` with `(B × C)`. -/
noncomputable abbrev k1 :=
  kapP c d₄ sA uA hA (FA.prodStratum (Dg c).X d₃ sB sC) (FA.prodStratum (Dg c).X d₃ uB uC) (prodStratum_mono (Dg c).X d₃ hB hC)
    I1 J1 (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3))

/-! #### The matching of the new atomic indices -/

/-- The indices of the two targets. -/
def asE : FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC) ≃ FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) :=
  Equiv.cast (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T)
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC))

theorem asE_heq (w) : HEq w (asE c d₁ d₂ d₃ d₄ uA uB uC w) := (cast_heq _ _).symm

theorem as_he (u : (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA ⊕ FA.cornerIndex (Dg c) c.subAtlas.index B uB) ⊕ FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    asE c d₁ d₂ d₃ d₄ uA uB uC
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id u)) =
      FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)
        (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) (Equiv.sumAssoc _ _ _ u)) := by
  refine eq_of_heq ((asE_heq c d₁ d₂ d₃ d₄ uA uB uC _).symm.trans ?_)
  rcases u with (a | b) | cc
  · exact FM.idxA (A := c.subAtlas) d₁ d₂ d₃ d₄ uA uB uC a
  · exact FM.idxB (A := c.subAtlas) d₁ d₂ d₃ d₄ uA uB uC b
  · exact FM.idxC (A := c.subAtlas) d₁ d₂ d₃ d₄ uA uB uC cc

theorem as_inj3 : Function.Injective (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC) :=
  CellSteps.prodIdx_injective (c.productInput d₂) (le_refl _) (le_refl _)

theorem as_inj1 : Function.Injective (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) :=
  CellSteps.prodIdx_injective (c.productInput d₄) (le_refl _) (le_refl _)

/-- The matching of the new atomic indices of the two composites. -/
def asSigma :
    NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₁ uA uB)) ⊕
        NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)) ≃
      Empty ⊕ (NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₃ uB uC)) ⊕
        NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)))) :=
  (Equiv.sumCongr (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index C uC) (FA.prodIdx c.subAtlas.index d₁ uA uB)) (Equiv.refl _)).trans
    ((sigmaNew (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id) (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)
      (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) ∘ Equiv.sumAssoc (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.cornerIndex (Dg c) c.subAtlas.index B uB) (FA.cornerIndex (Dg c) c.subAtlas.index C uC))
      (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC))
      (as_inj3 c d₁ d₂ uA uB uC) (as_inj1 c d₃ d₄ uA uB uC) (asE c d₁ d₂ d₃ d₄ uA uB uC)
      (fun u => as_he c d₁ d₂ d₃ d₄ uA uB uC u)).trans
    ((Equiv.sumCongr (asNewSumRight (α := FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.prodIdx c.subAtlas.index d₃ uB uC)).symm
      (Equiv.refl _)).trans (Equiv.emptySum Empty _).symm))

/-- The new indices of the left bracketing, in the target. -/
def asAmbL : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₁ uA uB)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)) →
    FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC) :=
  Sum.elim (fun m => FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inl m.1)) (fun m => m.1)

/-- The new indices of the right bracketing, in the target. -/
def asAmbR : Empty ⊕ (NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₃ uB uC)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)))) →
    FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) :=
  Sum.elim (fun z => z.elim)
    (Sum.elim (fun m => FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr m.1)) (fun m => m.1))

theorem asAmbL_eq (m) :
    asAmbL c d₁ d₂ uA uB uC m =
      amb (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id) (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)
        (Sum.map (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index C uC) (FA.prodIdx c.subAtlas.index d₁ uA uB)) id m) := by
  rcases m with m | m <;> rfl

theorem asAmbR_eq (s : NewIdx (Set.range (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) ∘
        Equiv.sumAssoc (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.cornerIndex (Dg c) c.subAtlas.index B uB) (FA.cornerIndex (Dg c) c.subAtlas.index C uC))) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)))) :
    asAmbR c d₃ d₄ uA uB uC
        (Sum.inr (Sum.map (asNewSumRight (α := FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.prodIdx c.subAtlas.index d₃ uB uC)).symm id s)) =
      amb (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) ∘
          Equiv.sumAssoc (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.cornerIndex (Dg c) c.subAtlas.index B uB) (FA.cornerIndex (Dg c) c.subAtlas.index C uC))
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) s := by
  rcases s with m | m
  · have h := congrArg Subtype.val
      ((asNewSumRight (α := FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) (FA.prodIdx c.subAtlas.index d₃ uB uC)).apply_symm_apply m)
    exact congrArg (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) h
  · rfl

theorem as_amb (m) :
    asAmbR c d₃ d₄ uA uB uC (asSigma c d₁ d₂ d₃ d₄ uA uB uC m) =
      asE c d₁ d₂ d₃ d₄ uA uB uC (asAmbL c d₁ d₂ uA uB uC m) := by
  rw [asAmbL_eq c d₁ d₂ uA uB uC]
  refine (asAmbR_eq c d₃ d₄ uA uB uC _).trans ?_
  exact amb_sigmaNew _ _ _ _ _ _ _ _ _

theorem as_amb_heq (m) :
    HEq (asAmbL c d₁ d₂ uA uB uC m)
      (asAmbR c d₃ d₄ uA uB uC (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)) := by
  rw [as_amb c d₁ d₂ d₃ d₄ uA uB uC]
  exact asE_heq c d₁ d₂ d₃ d₄ uA uB uC _

theorem as_cases (w : FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC))) (hw : HEq w w') :
    (∃ u : (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA ⊕ FA.cornerIndex (Dg c) c.subAtlas.index B uB) ⊕ FA.cornerIndex (Dg c) c.subAtlas.index C uC,
        w = FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id u) ∧
        w' = FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)
          (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) (Equiv.sumAssoc _ _ _ u))) ∨
      (∃ m, w = asAmbL c d₁ d₂ uA uB uC m ∧
        w' = asAmbR c d₃ d₄ uA uB uC (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)) := by
  by_cases hz : w ∈ Set.range (fun u => FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC
      (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id u))
  · obtain ⟨u, rfl⟩ := hz
    exact Or.inl ⟨u, rfl, eq_of_heq (hw.symm.trans ((asE_heq c d₁ d₂ d₃ d₄ uA uB uC _).trans
      (heq_of_eq (as_he c d₁ d₂ d₃ d₄ uA uB uC u))))⟩
  · obtain ⟨m0, hm0⟩ : w ∈ Set.range (amb (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id)
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)) :=
      (mem_range_amb _ (as_inj3 c d₁ d₂ uA uB uC)).2 hz
    have hm : ∃ m, asAmbL c d₁ d₂ uA uB uC m = w := by
      refine ⟨Sum.map (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index C uC) (FA.prodIdx c.subAtlas.index d₁ uA uB)).symm id m0, ?_⟩
      rw [asAmbL_eq c d₁ d₂ uA uB uC]
      refine Eq.trans ?_ hm0
      rcases m0 with a | b
      · simp only [Sum.map_inl, Equiv.apply_symm_apply]
      · rfl
    obtain ⟨m, rfl⟩ := hm
    exact Or.inr ⟨m, rfl,
      eq_of_heq (hw.symm.trans (as_amb_heq c d₁ d₂ d₃ d₄ uA uB uC m))⟩

theorem as_finset (I : Finset (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA)) (K : Finset (FA.cornerIndex (Dg c) c.subAtlas.index B uB))
    (L : Finset (FA.cornerIndex (Dg c) c.subAtlas.index C uC)) :
    HEq (pfin c d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (pfin c d₁ uA uB I K) L)
      (pfin c d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) I (pfin c d₃ uB uC K L)) := by
  refine finset_heq_of_map_cast (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T)
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC)) _ _ ?_
  exact productIndex_assoc_map _ _ _ _ (asE c d₁ d₂ d₃ d₄ uA uB uC).toEmbedding
    (fun a => as_he c d₁ d₂ d₃ d₄ uA uB uC (Sum.inl (Sum.inl a)))
    (fun b => as_he c d₁ d₂ d₃ d₄ uA uB uC (Sum.inl (Sum.inr b)))
    (fun cc => as_he c d₁ d₂ d₃ d₄ uA uB uC (Sum.inr cc)) I K L

variable [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index A₁)] [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index B)] [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index C)]

/-- `(A × B) × C`. -/
noncomputable abbrev alpath :=
  (timesRight (A2 := implicitAtlasIndex (Dg c) c.subAtlas.index C)
    (k12 c d₁ sA uA hA sB uB hB I1 J1 hIJ1 I2 J2 hIJ2)
    (VA.supp (closedA c.geom C hC) I3 J3 (VA.fullSupport _))ᶜ
    (obsSpace (closedA c.geom C hC).lab) (c.Y.mf T) (c.Y.mf T)
    (FaceIndex.Hom.id (c.Y.mf T).toFaceIndex) (valid_id _)).comp
  (k3 c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)

/-- `A × (B × C)`, after the associativity relabelling. -/
noncomputable abbrev arpath :=
  (assocData R (A1 := implicitAtlasIndex (Dg c) c.subAtlas.index A₁) (A2 := implicitAtlasIndex (Dg c) c.subAtlas.index B) (A3 := implicitAtlasIndex (Dg c) c.subAtlas.index C)
    (VA.supp (closedA c.geom A₁ hA) I1 J1 (VA.fullSupport _))ᶜ
    (VA.supp (closedA c.geom B hB) I2 J2 (VA.fullSupport _))ᶜ
    (VA.supp (closedA c.geom C hC) I3 J3 (VA.fullSupport _))ᶜ
    (obsSpace (closedA c.geom A₁ hA).lab) (obsSpace (closedA c.geom B hB).lab)
    (obsSpace (closedA c.geom C hC).lab) (c.Y.mf T) (c.Y.mf T)
    (FaceIndex.Hom.id (c.Y.mf T).toFaceIndex) (valid_id _)).comp
  ((timesLeft (A1 := implicitAtlasIndex (Dg c) c.subAtlas.index A₁)
    (k23 c d₃ sB uB hB sC uC hC I2 J2 hIJ2 I3 J3 hIJ3)
    (VA.supp (closedA c.geom A₁ hA) I1 J1 (VA.fullSupport _))ᶜ
    (obsSpace (closedA c.geom A₁ hA).lab) (c.Y.mf T) (c.Y.mf T)
    (FaceIndex.Hom.id (c.Y.mf T).toFaceIndex) (valid_id _)).comp
  (k1 c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3))

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
