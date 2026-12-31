import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Stratum
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.FaceShift
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Basic

/-! Pardon, arXiv:1309.2370v6, §7.3: composing two face steps of the stratum diagrams.  The
zero shift of a face step is removed from the total map, two `FixedStepFormula`s compose to one
for the composite step, and two formulas for matching steps have the same chain map. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace (Matching)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Removing the zero shift -/

theorem castX_f {C D : HA.ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (x : C.X a) :
    HA.castX D h ((f.f a).hom x) = (f.f b).hom (HA.castX C h x) := by
  subst h
  rfl

theorem castX_shiftCx (C : HA.ComplexOf R) (k : ℤ) {a b : ℤ} (h : a = b)
    (x : C.X (a - k)) :
    HA.castX (FA.AugmentedFlow.shiftCx k C) h x =
      HA.castX C (show a - k = b - k by rw [h]) x := by
  subst h
  rfl

theorem shiftMap_zeroIso {C D : HA.ComplexOf R} (f : C ⟶ D) :
    shiftMap f (-0) ≫ (shiftCxZeroIso D).hom = (shiftCxZeroIso C).hom ≫ f := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact castX_f f (show q - -0 = q by omega) x

def zeroDiag {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) :
    HA.DiagramHom (shiftDiagram (-0) G) G where
  app a b h := (shiftCxZeroIso (G.obj a b h)).hom
  naturality h i l r := shiftMap_zeroIso (G.map h i l r)

theorem totalShift_zero {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) :
    totalShift (-0) G ≫ (shiftCxZeroIso (HA.totalDiagram G)).hom = HA.totalMap (zeroDiag G) := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext ?_)
  refine AugmentedCoherence.flagSum_ext (shiftDiagram (-0) G) q _ _ fun p σ y => ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [AugmentedCoherence.FM.FaceShift.totalShift_f_in (-0) G q p σ y]
  have e1 : ∀ (a b : ℤ) (h : a = b)
      (z : (HA.flagValue G σ).X (a + (p : ℤ))),
      HA.castX (HA.totalDiagram G) h (HA.flagSumIn G p a (HA.flagIn G p (a + (p : ℤ)) σ z)) =
        HA.flagSumIn G p b (HA.flagIn G p (b + (p : ℤ)) σ
          (HA.castX (HA.flagValue G σ) (by rw [h]) z)) := by
    intro a b h z
    subst h
    rfl
  refine (e1 (q - -0) q (by omega) _).trans ?_
  rw [castX_castX]
  change _ = HA.flagSumMap (zeroDiag G) q _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  rfl

/-- The total map of a face step with zero shift, as a total map followed by a reindexing. -/
theorem totalRel_zero {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    {G : HA.Diagram R S} {G' : HA.Diagram R T} (φ : S → T) (hφ : StrictMono φ)
    (Ψ : HA.DiagramHom G (comapDiagram φ hφ (shiftDiagram (-0) G'))) :
    (HA.totalMap Ψ ≫ reindexTotal φ hφ (shiftDiagram (-0) G') ≫ totalShift (-0) G') ≫
        (shiftCxZeroIso (HA.totalDiagram G')).hom =
      HA.totalMap (G := comapDiagram φ hφ G') (Ψ.comp (comapHom φ hφ (zeroDiag G'))) ≫
        reindexTotal φ hφ G' := by
  rw [Category.assoc, Category.assoc, totalShift_zero, ← reindexTotal_natural, ← Category.assoc,
    ← HA.totalMap_comp]

/-! ### Comparison of targets which are only propositionally equal -/

theorem heq_conj {𝒞 : Type*} [Category 𝒞] {K : Type*} (a b : K → 𝒞) (iso : ∀ k, a k ≅ b k)
    {X Y : 𝒞} (u : X ⟶ Y) {k k' : K} (hk : k = k') (f : Y ⟶ b k) (g : Y ⟶ b k') (hfg : HEq f g) :
    HEq (u ≫ f ≫ (iso k).inv) (u ≫ g ≫ (iso k').inv) := by
  subst hk
  obtain rfl := eq_of_heq hfg
  rfl

theorem heq_post {𝒞 : Type*} [Category 𝒞] {K : Type*} (a b : K → 𝒞) (w : ∀ k, a k ⟶ b k)
    {Y : 𝒞} {k k' : K} (hk : k = k') (f : Y ⟶ a k) (g : Y ⟶ a k') (hfg : HEq f g) :
    HEq (f ≫ w k) (g ≫ w k') := by
  subst hk
  obtain rfl := eq_of_heq hfg
  rfl

theorem finset_map_map_heq {α β β' γ γ' : Type} (f : α ↪ β) (g : β ↪ γ) (f' : α ↪ β')
    (g' : β' ↪ γ') (hγ : γ = γ') (h : ∀ x, HEq (g (f x)) (g' (f' x))) (s : Finset α) :
    HEq ((s.map f).map g) ((s.map f').map g') := by
  subst hγ
  refine heq_of_eq ?_
  rw [Finset.map_map, Finset.map_map]
  exact congrArg (fun m => s.map m) (Function.Embedding.ext fun x => eq_of_heq (h x))

/-! ### Composite of two fixed step formulas -/

section Step
variable {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
  {A A' A'' X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {T : Set X} {T' : Set X'} {T'' : Set X''}
  {ι ι' ι'' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  [DecidableEq ι''] [Fintype ι'']
  {L : GA.Labels.{0,0} ι} {L' : GA.Labels.{0,0} ι'} {L'' : GA.Labels.{0,0} ι''}
  {N1 N2 : Type} [Fintype N1] [Fintype N2]
  {M : MFPairModel Y A T R} {M' : MFPairModel Y' A' T' R} {M'' : MFPairModel Y'' A'' T'' R}
  {act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)}
  {act' : GA.Gamma L' Finset.univ → (M'.C ⟶ M'.C)}
  {act'' : GA.Gamma L'' Finset.univ → (M''.C ⟶ M''.C)}
  {col col' col'' : ℤ}

theorem readFixed_pairCast {m m' : ℕ} (h : m = m') {q : ℤ} (hq : q = col - (m : ℤ))
    (hq' : q = col - (m' : ℤ))
    (w : ((HA.regradeFunctor R col).obj (VA.fixedChains R L Finset.univ M.C act)).X q) :
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (readFixed L M act m ((HA.regradeIso R col _ m).hom.hom (HA.castX _ hq w))) =
      readFixed L M act m' ((HA.regradeIso R col _ m').hom.hom (HA.castX _ hq' w)) := by
  subst h
  rw [pairCast_rfl]
  exact LinearMap.congr_fun TensorProduct.map_id _

/-- The composite of the formulas of two steps with zero shift is the formula of the composite
step. -/
def compStep
    {κ1 : StepData R Y Y' A A' X X' T T' (CellSteps.obsSpace L) (CellSteps.obsSpace L') N1}
    {κ2 : StepData R Y' Y'' A' A'' X' X'' T' T'' (CellSteps.obsSpace L') (CellSteps.obsSpace L'') N2}
    (F1 : FixedStepFormula 0 L L' κ1 M M' act act' col col')
    (F2 : FixedStepFormula 0 L' L'' κ2 M' M'' act' act'' col' col'') :
    FixedStepFormula 0 L L'' (κ1.comp κ2) M M'' act act'' col col'' where
  deg_eq := by
    have hd : (κ1.comp κ2).degree = κ1.degree + κ2.degree := by
      show ∑ c : N1 ⊕ N2, ((κ1.comp κ2).seed c).obs.dim = _
      rw [Fintype.sum_sum_type]
      rfl
    have h1 := F1.deg_eq
    have h2 := F2.deg_eq
    rw [hd]
    push_cast
    omega
  comp := F1.comp ≫ (shiftCxZeroIso _).hom ≫ F2.comp
  pinned := by
    intro k en n x
    letI := M.horiz.indexOrder
    letI := M'.horiz.indexOrder
    letI := M''.horiz.indexOrder
    have hd : (κ1.comp κ2).degree = κ1.degree + κ2.degree := by
      show ∑ c : N1 ⊕ N2, ((κ1.comp κ2).seed c).obs.dim = _
      rw [Fintype.sum_sum_type]
      rfl
    have h1deg := F1.deg_eq
    have h2deg := F2.deg_eq
    have h1 : col - (n : ℤ) - -0 = col' - ((n + κ1.degree : ℕ) : ℤ) := by push_cast; omega
    have hE : col - (n : ℤ) - -0 = col'' - ((n + κ1.degree + κ2.degree : ℕ) : ℤ) := by
      push_cast; omega
    have hc : col - (n : ℤ) - -0 = col'' - ((n + (κ1.comp κ2).degree : ℕ) : ℤ) := by
      rw [hd]; push_cast; omega
    have hdeg : n + (κ1.comp κ2).degree = n + κ1.degree + κ2.degree := by omega
    set x1 := (HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).inv.hom x with hx1
    set z1 := (F1.comp.f (col - (n : ℤ))).hom x1 with hz1
    set y := (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ M'.C act')
      (n + κ1.degree)).hom.hom (HA.castX _ h1 z1) with hy
    have p1 : readFixed L' M' act' (n + κ1.degree) y =
        κ1.canonical (Fintype.equivFin N1).symm n (readFixed L M act n x) :=
      F1.pinned (Fintype.equivFin N1).symm n x
    have p2 := F2.pinned (Fintype.equivFin N2).symm (n + κ1.degree) y
    have hyinv : (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ M'.C act')
        (n + κ1.degree)).inv.hom y = HA.castX _ h1 z1 := by
      rw [hy]
      exact (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ M'.C act')
        (n + κ1.degree)).toLinearEquiv.symm_apply_apply _
    rw [hyinv, ← castX_f F2.comp h1 z1] at p2
    have hz : ((F1.comp ≫ (shiftCxZeroIso _).hom ≫ F2.comp).f (col - (n : ℤ))).hom x1 =
        HA.castX (FA.AugmentedFlow.shiftCx (-0)
            ((HA.regradeFunctor R col'').obj (VA.fixedChains R L'' Finset.univ M''.C act'')))
          (show col - (n : ℤ) - -0 = col - (n : ℤ) by omega)
          ((F2.comp.f (col - (n : ℤ) - -0)).hom z1) := by
      change (F2.comp.f (col - (n : ℤ))).hom
          (HA.castX ((HA.regradeFunctor R col').obj
              (VA.fixedChains R L' Finset.univ M'.C act'))
            (show col - (n : ℤ) - 0 = col - (n : ℤ) by omega) z1) = _
      exact (castX_f F2.comp (show col - (n : ℤ) - -0 = col - (n : ℤ) by omega) z1).symm
    apply (TensorProduct.congr (pairCast R hdeg)
      (LinearEquiv.refl R (Line R (CellSteps.obsSpace L'')))).injective
    change TensorProduct.map (pairCast R hdeg).toLinearMap LinearMap.id
        (readFixed L'' M'' act'' (n + (κ1.comp κ2).degree)
          ((HA.regradeIso R col'' _ (n + (κ1.comp κ2).degree)).hom.hom
            (HA.castX _ hc (((F1.comp ≫ (shiftCxZeroIso _).hom ≫ F2.comp).f
              (col - (n : ℤ))).hom x1)))) =
      TensorProduct.map (pairCast R hdeg).toLinearMap LinearMap.id
        ((κ1.comp κ2).canonical en n (readFixed L M act n x))
    rw [readFixed_pairCast hdeg hc hE]
    have ff := LinearMap.congr_fun
      (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceFace R κ1 κ2 (κ1.comp κ2)
        (Equiv.refl _)
        ⟨rfl, rfl, fun _ => rfl,
          fun a v v' hv => by
            rw [show v' = v from funext fun c => eq_of_heq (hv c)],
          fun a v v' hv => by
            rw [show v' = v from funext fun c => eq_of_heq (hv c)]⟩
        (Fintype.equivFin N1).symm (Fintype.equivFin N2).symm en n hdeg)
      (readFixed L M act n x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at ff
    rw [ff, ← p1]
    refine Eq.trans ?_ p2
    rw [hz]
    exact congrArg (fun w => readFixed L'' M'' act'' (n + κ1.degree + κ2.degree)
      ((HA.regradeIso R col'' _ (n + κ1.degree + κ2.degree)).hom.hom w))
      (by
        simp only [castX_shiftCx, castX_castX])

/-- Formulas of matching steps between the same models have the same chain map. -/
theorem comp_eq_of_matching
    {κ : StepData R Y Y' A A' X X' T T' (CellSteps.obsSpace L) (CellSteps.obsSpace L') N1}
    {κ' : StepData R Y Y' A A' X X' T T' (CellSteps.obsSpace L) (CellSteps.obsSpace L') N2}
    (σ : N1 ≃ N2) (hm : Matching R κ κ' σ)
    (F : FixedStepFormula 0 L L' κ M M' act act' col col')
    (G : FixedStepFormula 0 L L' κ' M M' act act' col col') : F.comp = G.comp := by
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : q ≤ col
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = col - (n : ℤ) := ⟨(col - q).toNat, by omega⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ : ∃ x, v = (HA.regradeIso R col
        (VA.fixedChains R L Finset.univ M.C act) n).inv.hom x :=
      ⟨(HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).hom.hom v,
        ((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act)
          n).toLinearEquiv.symm_apply_apply v).symm⟩
    letI := M.horiz.indexOrder
    letI := M'.horiz.indexOrder
    have hd : κ.degree = κ'.degree := by
      unfold StepData.degree
      exact Fintype.sum_equiv σ _ _ (fun c => by rw [hm.2.2.1 c])
    have hdeg : n + κ.degree = n + κ'.degree := by omega
    have h1deg := F.deg_eq
    have h2deg := G.deg_eq
    have hF : col - (n : ℤ) - -0 = col' - ((n + κ.degree : ℕ) : ℤ) := by push_cast; omega
    have hF' : col - (n : ℤ) - -0 = col' - ((n + κ'.degree : ℕ) : ℤ) := by push_cast; omega
    have pF : readFixed L' M' act' (n + κ.degree)
        ((HA.regradeIso R col' _ (n + κ.degree)).hom.hom
          (HA.castX _ hF ((F.comp.f (col - (n : ℤ))).hom
            ((HA.regradeIso R col _ n).inv.hom x)))) =
        κ.canonical (Fintype.equivFin N1).symm n (readFixed L M act n x) :=
      F.pinned (Fintype.equivFin N1).symm n x
    have pG : readFixed L' M' act' (n + κ'.degree)
        ((HA.regradeIso R col' _ (n + κ'.degree)).hom.hom
          (HA.castX _ hF' ((G.comp.f (col - (n : ℤ))).hom
            ((HA.regradeIso R col _ n).inv.hom x)))) =
        κ'.canonical (Fintype.equivFin N2).symm n (readFixed L M act n x) :=
      G.pinned (Fintype.equivFin N2).symm n x
    have r := LinearMap.congr_fun
      (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.reindex R κ κ' σ hm
        (Fintype.equivFin N1).symm (Fintype.equivFin N2).symm n hdeg) (readFixed L M act n x)
    rw [LinearMap.comp_apply, ← pF, ← pG, readFixed_pairCast hdeg hF hF'] at r
    have h' := (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ M'.C act')
      (n + κ'.degree)).toLinearEquiv.injective (readFixed_injective _ _ _ _ r)
    exact castX_injective ((HA.regradeFunctor R col').obj
      (VA.fixedChains R L' Finset.univ M'.C act')) hF' h'
  · exact (HA.regrade_isZero_of_lt R col q _ (by omega)).eq_of_src _ _

/-- `Matching` of steps whose targets are only propositionally equal. -/
def HMatching {X₂ : Type} [TopologicalSpace X₂] {T₂ : Set X₂} {F F' F'' : ObsSpace}
    (κ : StepData R Y Y' A A' X X' T T' F F' N1) (κ' : StepData R Y Y' A A' X X₂ T T₂ F F'' N2)
    (σ : N1 ≃ N2) : Prop :=
  κ'.φ = κ.φ ∧ κ'.e = κ.e ∧ (∀ c, κ'.seed (σ c) = κ.seed c) ∧
    (∀ (x : X) (v : (c : N1) → (κ.seed c).obs.V) (v' : (c : N2) → (κ'.seed c).obs.V),
      (∀ c, HEq (v' (σ c)) (v c)) → HEq (κ'.g (x, v')) (κ.g (x, v))) ∧
    (∀ (x : F.V) (v : (c : N1) → (κ.seed c).obs.V) (v' : (c : N2) → (κ'.seed c).obs.V),
      (∀ c, HEq (v' (σ c)) (v c)) → HEq (κ'.obsEquiv (x, v')) (κ.obsEquiv (x, v)))

end Step

/-- Formulas of matching steps have the same chain map, when the targets are members of one
family indexed by equal indices. -/
theorem comp_heq_of_hmatching {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X : Type}
    [TopologicalSpace X] {T : Set X} {ι : Type} [DecidableEq ι] [Fintype ι]
    {L : GA.Labels.{0,0} ι} {M : MFPairModel Y A T R}
    {act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)} {col : ℤ}
    {K : Type} (X' : K → Type) [∀ k, TopologicalSpace (X' k)] (T' : ∀ k, Set (X' k))
    (ι' : K → Type) [∀ k, DecidableEq (ι' k)] [∀ k, Fintype (ι' k)]
    (L' : ∀ k, GA.Labels.{0,0} (ι' k)) (M' : ∀ k, MFPairModel Y' A' (T' k) R)
    (act' : ∀ k, GA.Gamma (L' k) Finset.univ → ((M' k).C ⟶ (M' k).C)) (col' : K → ℤ)
    {N1 N2 : Type} [Fintype N1] [Fintype N2] {k k' : K} (hk : k = k')
    {κ : StepData R Y Y' A A' X (X' k) T (T' k) (CellSteps.obsSpace L)
      (CellSteps.obsSpace (L' k)) N1}
    {κ' : StepData R Y Y' A A' X (X' k') T (T' k') (CellSteps.obsSpace L)
      (CellSteps.obsSpace (L' k')) N2}
    (σ : N1 ≃ N2) (hm : HMatching κ κ' σ)
    (F : FixedStepFormula 0 L (L' k) κ M (M' k) act (act' k) col (col' k))
    (G : FixedStepFormula 0 L (L' k') κ' M (M' k') act (act' k') col (col' k')) :
    HEq F.comp G.comp := by
  subst hk
  refine heq_of_eq (comp_eq_of_matching σ ?_ F G)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, fun x v v' hv => eq_of_heq (hm.2.2.2.1 x v v' hv),
    fun x v v' hv => eq_of_heq (hm.2.2.2.2 x v v' hv)⟩

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
