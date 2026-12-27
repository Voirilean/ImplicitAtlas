import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CellSteps

/-!
# Equivariance of the canonical cell steps: the statements and the common facts

The two predicates of the target (`StepSymm`, `StepSymmProd`), the facts about the fixed seeds
(they are cycles and are invariant under the covering group of their label), and the equivariance
of the identification `E_old × E_new ≃ E_Q` of (4.2.1).
-/

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-- The step is compatible with the group actions on source and target: the seeds are cycles,
the actions preserve the subspaces, and every element of the target group is covered by an element
of the source group together with seed-preserving linear maps of the new obstruction spaces. -/
def StepSymm {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X V : Type}
    [TopologicalSpace X] [TopologicalSpace V] {T : Set X} {U : Set V}
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    (L : GA.Labels.{0,0} ι) (L' : GA.Labels.{0,0} κ) {New : Type} [Fintype New]
    (σ : GA.Gamma L Finset.univ → C(X, X)) (σ' : GA.Gamma L' Finset.univ → C(V, V))
    (step : StepData R Y Y' A A' X V T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') New) :
    Prop :=
  (∀ g, MapsTo (σ g) T T) ∧ (∀ g', MapsTo (σ' g') U U) ∧
  (∀ c, TensorProduct.map
      (((HA.singularPair R ({0}ᶜ : Set (step.seed c).obs.V)).d (step.seed c).obs.dim
        ((step.seed c).obs.dim - 1)).hom) LinearMap.id (step.seed c).val = 0) ∧
  ∀ g' : GA.Gamma L' Finset.univ, ∃ (g : GA.Gamma L Finset.univ)
      (ρ : ∀ c, (step.seed c).obs.V ≃L[ℝ] (step.seed c).obs.V),
    (∀ c, topCast R _ _ (ρ c) (step.seed c).val = (step.seed c).val) ∧
    (∀ (x : X) (v : ∀ c, (step.seed c).obs.V),
      step.g (σ g x, fun c => ρ c (v c)) = σ' g' (step.g (x, v))) ∧
    (∀ (u : GA.E L Finset.univ) (v : ∀ c, (step.seed c).obs.V),
      step.obsEquiv (GA.rhoMap L Finset.univ g u, fun c => ρ c (v c)) =
        GA.rhoMap L' Finset.univ g' (step.obsEquiv (u, v)))

/-- The product analogue of `StepSymm`. -/
def StepSymmProd {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X1 X2 V : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace V]
    {T1 : Set X1} {T2 : Set X2} {U : Set V}
    {ι1 ι2 κ : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
    [DecidableEq κ] [Fintype κ]
    (L1 : GA.Labels.{0,0} ι1) (L2 : GA.Labels.{0,0} ι2) (L' : GA.Labels.{0,0} κ)
    {New : Type} [Fintype New]
    (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1)) (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2))
    (σ' : GA.Gamma L' Finset.univ → C(V, V))
    (step : StepData R Y Y' A A' (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L') New) : Prop :=
  (∀ g, MapsTo (σ1 g) T1 T1) ∧ (∀ g, MapsTo (σ2 g) T2 T2) ∧ (∀ g', MapsTo (σ' g') U U) ∧
  (∀ c, TensorProduct.map
      (((HA.singularPair R ({0}ᶜ : Set (step.seed c).obs.V)).d (step.seed c).obs.dim
        ((step.seed c).obs.dim - 1)).hom) LinearMap.id (step.seed c).val = 0) ∧
  ∀ g' : GA.Gamma L' Finset.univ, ∃ (g1 : GA.Gamma L1 Finset.univ) (g2 : GA.Gamma L2 Finset.univ)
      (ρ : ∀ c, (step.seed c).obs.V ≃L[ℝ] (step.seed c).obs.V),
    (∀ c, topCast R _ _ (ρ c) (step.seed c).val = (step.seed c).val) ∧
    (∀ (x : X1 × X2) (v : ∀ c, (step.seed c).obs.V),
      step.g ((σ1 g1 x.1, σ2 g2 x.2), fun c => ρ c (v c)) = σ' g' (step.g (x, v))) ∧
    (∀ (u : GA.E L1 Finset.univ × GA.E L2 Finset.univ) (v : ∀ c, (step.seed c).obs.V),
      step.obsEquiv ((GA.rhoMap L1 Finset.univ g1 u.1, GA.rhoMap L2 Finset.univ g2 u.2),
        fun c => ρ c (v c)) = GA.rhoMap L' Finset.univ g' (step.obsEquiv (u, v)))

/-! ### The fixed seeds -/

variable (R : Type) [CommRing R]

/-- Without a change of obstruction space `topCast` is the transport of top chains. -/
theorem topCast_self (F : ObsSpace) (ρ : F.V ≃L[ℝ] F.V) (x : FA.CycleProduct.Top R F.V F.dim) :
    topCast R F F ρ x = FA.CycleProduct.tr R ρ F.dim x := by
  have h1 : pairDeg R F (obsDim_eq ρ) = LinearMap.id := rfl
  have h2 : lineDeg R F (obsDim_eq ρ) = LinearMap.id := rfl
  unfold topCast lineCast
  rw [h1, h2]
  rfl

/-- The seed of a fixed fundamental chain is a cycle. -/
theorem seed_closed {A : Type} (a : A) (l : FA.IndexLabel)
    (s : (VA.vectorMinus R (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)).X 0)
    (hs : FA.CycleProduct.IsFund R (FA.CycleProduct.unitLabels l) Finset.univ s) :
    TensorProduct.map
      (((HA.singularPair R ({0}ᶜ : Set (Seed.ofVector R a l s).obs.V)).d
        (Seed.ofVector R a l s).obs.dim ((Seed.ofVector R a l s).obs.dim - 1)).hom) LinearMap.id
      (Seed.ofVector R a l s).val = 0 := by
  obtain ⟨z, f, e, -⟩ := (FA.CycleProduct.isFund_iff R _ _ s).1 hs
  change TensorProduct.map
    (((HA.singularPair R ({0}ᶜ : Set (GA.E (FA.CycleProduct.unitLabels l) Finset.univ))).d
      (GA.dimE (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit))
      (GA.dimE (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit) - 1)).hom) LinearMap.id
    (FA.CycleProduct.topVal R (FA.CycleProduct.unitLabels l) Finset.univ s) = 0
  have hd : ∀ (C : ChainComplex (ModuleCat.{0} R) ℕ) (p q : ℕ) (w : C.cycles p),
      (C.d p q).hom ((C.iCycles p).hom w) = 0 := fun C p q w =>
    ConcreteCategory.congr_hom (C.iCycles_d p q) w
  rw [e, TensorProduct.map_tmul, hd, TensorProduct.zero_tmul]

/-- The seed of a fixed fundamental chain is invariant under the covering group of its label. -/
theorem seed_invariant {A : Type} (a : A) (l : FA.IndexLabel)
    (s : (VA.vectorMinus R (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)).X 0)
    (g : GA.Gamma (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)) :
    topCast R (Seed.ofVector R a l s).obs (Seed.ofVector R a l s).obs
        (FA.CycleProduct.rhoCLE (FA.CycleProduct.unitLabels l) Finset.univ g)
        (Seed.ofVector R a l s).val = (Seed.ofVector R a l s).val :=
  (topCast_self R _ _ _).trans
    (FA.CycleProduct.topVal_invariant R (FA.CycleProduct.unitLabels l) Finset.univ s g)

/-! ### The identification `E_old × E_new ≃ E_Q` -/

section Atlas
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Z κ e} {S : Set κ} [Fintype ↥S]
  {hS : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S hS))

/-- The element of the source group covered by an element of the target group. -/
def oldElt (g' : GA.Gamma Q.lab Finset.univ) : GA.Gamma P.lab Finset.univ :=
  (gamEq (φ.fin Finset.univ Finset.univ φ.mem_univ)).symm (Adjoin.oldGroup S Q.lab g')

/-- The action of the new components on the new obstruction spaces. -/
def newRho (g' : GA.Gamma Q.lab Finset.univ) (c : CellSteps.NewIdx S) :
    GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit) ≃L[ℝ]
      GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit) :=
  FA.CycleProduct.rhoCLE (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) Finset.univ
    (fun _ => g' ⟨c.1, Finset.mem_univ _⟩)

theorem newCLE_newRho (g' : GA.Gamma Q.lab Finset.univ)
    (v : ∀ c : CellSteps.NewIdx S,
      GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit)) :
    CellSteps.newCLE Q.lab (fun c => newRho g' c (v c)) =
      GA.rhoI Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
        (GA.gammaCompl Q.lab (Finset.subset_univ (GA.upSet S Finset.univ)) g')
        (CellSteps.newCLE Q.lab v) :=
  funext fun _ => rfl

/-- The identification of obstruction spaces is equivariant. -/
theorem obsStep_equivariant (g' : GA.Gamma Q.lab Finset.univ) (u u' : GA.E P.lab Finset.univ)
    (hu : u' = GA.rhoI P.lab Finset.univ (oldElt φ g') u)
    (v : ∀ c : CellSteps.NewIdx S,
      GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit)) :
    CellSteps.obsStepEquiv φ (u', CellSteps.newCLE Q.lab (fun c => newRho g' c (v c))) =
      GA.rhoI Q.lab Finset.univ g' (CellSteps.obsStepEquiv φ (u, CellSteps.newCLE Q.lab v)) := by
  have h1 : obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ) u' =
      GA.rhoI (Q.lab.restrict S) Finset.univ (Adjoin.oldGroup S Q.lab g')
        (obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ) u) := by
    have h2 := obsEq_rho (φ.fin Finset.univ Finset.univ φ.mem_univ) (oldElt φ g') u
    rw [hu]
    refine h2.symm.trans ?_
    unfold oldElt
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [newCLE_newRho]
  change Adjoin.vec S Q.lab (obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ) u') _ =
    GA.rhoI Q.lab Finset.univ g' (Adjoin.vec S Q.lab
      (obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ) u) (CellSteps.newCLE Q.lab v))
  rw [h1]
  exact Adjoin.vec_action S Q.lab _ _ g'

end Atlas

/-- The identification `E_A × E_B ≃ E_P` of a product atlas is equivariant. -/
theorem obsE_equivariant {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {L₁ : GA.Labels.{0,0} ι} {L₂ : GA.Labels.{0,0} κ} {L : GA.Labels.{0,0} (ι ⊕ κ)}
    (h : L = VA.productLabels L₁ L₂) (g : GA.Gamma L Finset.univ)
    (u : GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) :
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.obsE h
        (GA.rhoI L₁ Finset.univ (VA.productGammaLeft h g) u.1,
          GA.rhoI L₂ Finset.univ (VA.productGammaRight h g) u.2) =
      GA.rhoI L Finset.univ g
        (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.obsE h u) := by
  subst h
  funext c
  obtain ⟨c, hc⟩ := c
  cases c <;> rfl

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry
end
