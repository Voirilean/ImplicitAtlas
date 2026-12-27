/-
Pardon, *The implicit atlas theorem*, Def. 6.3.2: associativity of the partial exterior
product (6.3.2).  Both composites are compared on generators of the three partial complexes:
the chain factors agree by the associativity of the shuffle product and naturality, the maps of
deformation spaces agree componentwise, the dual orientation lines agree by associativity of
their product, and the two Koszul signs coincide.
-/
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.Basic
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.Basic
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Impl.Full.VA.ExteriorDualLine.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Top

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA (singularPair singularPairProj pairMap relativeShuffleSet
  relativeShuffle singularChain shuffleChain)

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Degree bookkeeping for regraded complexes -/

theorem iso_hom_inv {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ≅ N) (x : M) :
    e.inv.hom (e.hom.hom x) = x := e.toLinearEquiv.symm_apply_apply x

theorem iso_inv_hom {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ≅ N) (x : N) :
    e.hom.hom (e.inv.hom x) = x := e.toLinearEquiv.apply_symm_apply x

section Regrade

variable (R : Type) [CommRing R] (base : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ)

/-- Read an element of cochain degree `D = base - N` as a chain of degree `N`. -/
def rv (D : ℤ) (N : ℕ) (hD : D = base - (N : ℤ)) :
    (((HA.regradeFunctor R base).obj K).X D) →ₗ[R] K.X N :=
  (HA.regradeIso R base K N).hom.hom ∘ₗ
    ((((HA.regradeFunctor R base).obj K).XIsoOfEq hD).hom).hom

/-- Place a chain of degree `N` in cochain degree `i = base - N`. -/
def rin (i : ℤ) (N : ℕ) (hi : i = base - (N : ℤ)) :
    K.X N →ₗ[R] (((HA.regradeFunctor R base).obj K).X i) :=
  ((((HA.regradeFunctor R base).obj K).XIsoOfEq hi).inv).hom ∘ₗ
    (HA.regradeIso R base K N).inv.hom

theorem rin_rv (D : ℤ) (N : ℕ) (hD : D = base - (N : ℤ))
    (t : ((HA.regradeFunctor R base).obj K).X D) :
    rin R base K D N hD (rv R base K D N hD t) = t := by
  change (((HA.regradeFunctor R base).obj K).XIsoOfEq hD).inv
      ((HA.regradeIso R base K N).inv ((HA.regradeIso R base K N).hom
        ((((HA.regradeFunctor R base).obj K).XIsoOfEq hD).hom t))) = t
  exact (congrArg _ (iso_hom_inv _ _)).trans (iso_hom_inv _ _)

theorem rv_rin (D : ℤ) (N : ℕ) (hD : D = base - (N : ℤ)) (x : K.X N) :
    rv R base K D N hD (rin R base K D N hD x) = x := by
  change (HA.regradeIso R base K N).hom ((((HA.regradeFunctor R base).obj K).XIsoOfEq hD).hom
      ((((HA.regradeFunctor R base).obj K).XIsoOfEq hD).inv
        ((HA.regradeIso R base K N).inv x))) = x
  exact (congrArg _ (iso_inv_hom _ _)).trans (iso_inv_hom _ _)

theorem rv_injective (D : ℤ) (N : ℕ) (hD : D = base - (N : ℤ)) :
    Function.Injective (rv R base K D N hD) := fun s t h => by
  rw [← rin_rv R base K D N hD s, ← rin_rv R base K D N hD t, h]

theorem exists_rin (i : ℤ) (N : ℕ) (hi : i = base - (N : ℤ))
    (t : ((HA.regradeFunctor R base).obj K).X i) : ∃ x, rin R base K i N hi x = t :=
  ⟨_, rin_rv R base K i N hi t⟩

end Regrade

/-! ### Chains of relative pairs -/

section Chains

variable (R : Type) [CommRing R]

theorem pm_pm {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set X) (B : Set Y) (C' : Set Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C') (n : ℕ) (c : (singularPair R A).X n) :
    ((pairMap R B C' g hg).f n).hom' (((pairMap R A B f hf).f n).hom' c) =
      ((pairMap R A C' (g.comp f) (hg.comp hf)).f n).hom' c := by
  have e := HA.pairMap_comp R A B C' f g hf hg
  exact congrArg (fun k => (k.f n).hom' c) e

theorem pm_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f g : C(X, Y)) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (h : ∀ x, f x = g x)
    (n : ℕ) (c : (singularPair R A).X n) :
    ((pairMap R A B f hf).f n).hom' c = ((pairMap R A B g hg).f n).hom' c := by
  have e : f = g := ContinuousMap.ext h
  subst e
  rfl

theorem relCast_pm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) {m n : ℕ} (h : m = n) (c : (singularPair R A).X m) :
    HA.relCast R (congrArg (singularPair R B).X h) (((pairMap R A B f hf).f m).hom' c) =
      ((pairMap R A B f hf).f n).hom' (HA.relCast R (congrArg (singularPair R A).X h) c) := by
  subst h
  rfl

theorem relCast_self {X : Type} [TopologicalSpace X] (A : Set X) {m : ℕ} (h : m = m)
    (c : (singularPair R A).X m) :
    HA.relCast R (congrArg (singularPair R A).X h) c = c := rfl

theorem relCast_proj {W : Type} [TopologicalSpace W] (S : Set W) {m n : ℕ} (h : m = n)
    (c : singularChain R W m) :
    HA.relCast R (congrArg (singularPair R S).X h) (((singularPairProj R S).f m).hom' c) =
      ((singularPairProj R S).f n).hom'
        (ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.castChain R W h c) := by
  subst h
  rfl

theorem proj_surj {W : Type} [TopologicalSpace W] (S : Set W) (n : ℕ) :
    Function.Surjective ((singularPairProj R S).f n).hom' := by
  have : Epi (singularPairProj R S) := by
    unfold HA.singularPairProj
    infer_instance
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem pm_proj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) (c : singularChain R X n) :
    ((pairMap R A B f hf).f n).hom' (((singularPairProj R A).f n).hom' c) =
      ((singularPairProj R B).f n).hom' (HA.SmallChains.push R n f c) := by
  have e := HA.pairMap_proj R A B f hf
  exact congrArg (fun k => (k.f n).hom' c) e

/-- The reassociation of a triple product. -/
def assocC (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z, X × (Y × Z)) :=
  ⟨fun w => (w.1.1, (w.1.2, w.2)), by fun_prop⟩

theorem assocC_mapsTo {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : Set X) (B : Set Y) (C' : Set Z) :
    Set.MapsTo (assocC X Y Z) (relativeShuffleSet (relativeShuffleSet A B) C')
      (relativeShuffleSet A (relativeShuffleSet B C')) := by
  rintro ⟨⟨x, y⟩, z⟩ h
  simp only [HA.relativeShuffleSet, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
    true_and] at h ⊢
  change x ∈ A ∨ (y ∈ B ∨ z ∈ C')
  exact or_assoc.1 h

/-- Associativity of the relative shuffle product. -/
theorem sh_assoc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : Set X) (B : Set Y) (C' : Set Z) (p q r : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) (c : (singularPair R C').X r) :
    ((pairMap R _ _ (assocC X Y Z) (assocC_mapsTo A B C')).f (p + q + r)).hom'
        (relativeShuffle R (relativeShuffleSet A B) C' (p + q) r
          (relativeShuffle R A B p q a b) c) =
      HA.relCast R (congrArg (singularPair R (relativeShuffleSet A (relativeShuffleSet B C'))).X
          (Nat.add_assoc p q r).symm)
        (relativeShuffle R A (relativeShuffleSet B C') p (q + r) a
          (relativeShuffle R B C' q r b c)) := by
  obtain ⟨a', rfl⟩ := proj_surj R A p a
  obtain ⟨b', rfl⟩ := proj_surj R B q b
  obtain ⟨c', rfl⟩ := proj_surj R C' r c
  rw [ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.relativeShuffle_proj R A B p q,
    ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.relativeShuffle_proj R B C' q r]
  rw [map_smul, map_smul, LinearMap.smul_apply,
    ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.relativeShuffle_proj R _ C' (p + q) r,
    ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.relativeShuffle_proj R A _ p (q + r)]
  simp only [map_smul, smul_smul]
  rw [pm_proj, relCast_proj]
  have e := ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.push_assoc_shuffle R p q r a' b' c'
  have hs : (-1 : R) ^ (p * q) * (-1) ^ ((p + q) * r) =
      (-1) ^ (q * r) * (-1) ^ (p * (q + r)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rw [hs]
  exact congrArg _ (congrArg _ e)

/-- The chain identity behind the associativity of (6.3.2). -/
theorem chain_identity {DA DB DC DP DQ DS DQ' : Type} [TopologicalSpace DA]
    [TopologicalSpace DB] [TopologicalSpace DC] [TopologicalSpace DP] [TopologicalSpace DQ]
    [TopologicalSpace DS] [TopologicalSpace DQ']
    (SA : Set DA) (SB : Set DB) (SC : Set DC) (SP : Set DP) (SQ : Set DQ) (SS : Set DS)
    (SQ' : Set DQ')
    (f₁ : C(DA × DB, DP)) (h₁ : Set.MapsTo f₁ (relativeShuffleSet SA SB) SP)
    (f₂ : C(DP × DC, DQ)) (h₂ : Set.MapsTo f₂ (relativeShuffleSet SP SC) SQ)
    (f₃ : C(DB × DC, DS)) (h₃ : Set.MapsTo f₃ (relativeShuffleSet SB SC) SS)
    (f₄ : C(DA × DS, DQ')) (h₄ : Set.MapsTo f₄ (relativeShuffleSet SA SS) SQ')
    (g : C(DQ', DQ)) (hg : Set.MapsTo g SQ' SQ)
    (hcomm : ∀ x y z, f₂ (f₁ (x, y), z) = g (f₄ (x, f₃ (y, z))))
    (p q r : ℕ) (a : (singularPair R SA).X p) (b : (singularPair R SB).X q)
    (c : (singularPair R SC).X r) (hN : p + (q + r) = p + q + r) :
    ((pairMap R _ _ f₂ h₂).f (p + q + r)).hom'
        (relativeShuffle R SP SC (p + q) r
          (((pairMap R _ _ f₁ h₁).f (p + q)).hom' (relativeShuffle R SA SB p q a b)) c) =
      ((pairMap R _ _ g hg).f (p + q + r)).hom'
        (HA.relCast R (congrArg (singularPair R SQ').X hN)
          (((pairMap R _ _ f₄ h₄).f (p + (q + r))).hom'
            (relativeShuffle R SA SS p (q + r) a
              (((pairMap R _ _ f₃ h₃).f (q + r)).hom' (relativeShuffle R SB SC q r b c))))) := by
  have idC : Set.MapsTo (ContinuousMap.id DC) SC SC := fun _ h => h
  have idA : Set.MapsTo (ContinuousMap.id DA) SA SA := fun _ h => h
  have e₁ := adjoin_pairMap_shuffle R (relativeShuffleSet SA SB) SC SP SC f₁
    (ContinuousMap.id DC) h₁ idC (p + q) r (relativeShuffle R SA SB p q a b) c
  rw [HA.pairMap_id] at e₁
  have e₁' : relativeShuffle R SP SC (p + q) r
        (((pairMap R _ _ f₁ h₁).f (p + q)).hom' (relativeShuffle R SA SB p q a b)) c =
      ((pairMap R _ _ (f₁.prodMap (ContinuousMap.id DC))
        (HA.relativeShuffleSet_mapsTo f₁ _ h₁ idC)).f (p + q + r)).hom'
        (relativeShuffle R (relativeShuffleSet SA SB) SC (p + q) r
          (relativeShuffle R SA SB p q a b) c) := e₁.symm
  have e₂ := adjoin_pairMap_shuffle R SA (relativeShuffleSet SB SC) SA SS (ContinuousMap.id DA)
    f₃ idA h₃ p (q + r) a (relativeShuffle R SB SC q r b c)
  rw [HA.pairMap_id] at e₂
  have e₂' : relativeShuffle R SA SS p (q + r) a
        (((pairMap R _ _ f₃ h₃).f (q + r)).hom' (relativeShuffle R SB SC q r b c)) =
      ((pairMap R _ _ ((ContinuousMap.id DA).prodMap f₃)
        (HA.relativeShuffleSet_mapsTo _ f₃ idA h₃)).f (p + (q + r))).hom'
        (relativeShuffle R SA (relativeShuffleSet SB SC) p (q + r) a
          (relativeShuffle R SB SC q r b c)) := e₂.symm
  rw [e₁', e₂', pm_pm, pm_pm, relCast_pm R _ _ _ _ hN, ← sh_assoc R SA SB SC p q r a b c, pm_pm, pm_pm]
  apply pm_congr
  rintro ⟨⟨x, y⟩, z⟩
  exact hcomm x y z

end Chains

/-! ### The product of the dual orientation lines -/

section DualLines

open ImplicitAtlas.Full.VA.ExteriorDual

variable (R : Type) [CommRing R] {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem clm_mapsTo (Ψ : G ≃L[ℝ] H) :
    Set.MapsTo (⟨Ψ, Ψ.continuous⟩ : C(G, H)) ({0}ᶜ : Set G) ({0}ᶜ : Set H) :=
  fun _ hw h0 => hw (Ψ.map_eq_zero_iff.mp h0)

theorem prodClass_trans (Φ : (E × F) ≃L[ℝ] G) (Ψ : G ≃L[ℝ] H) (p q n : ℕ) (h : p + q = n)
    (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    prodClass R (Φ.trans Ψ) p q n h x y =
      (HomologicalComplex.homologyMap
        (pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)) n).hom
        (prodClass R Φ p q n h x y) := by
  have hchain : ∀ a b, prodChain R (Φ.trans Ψ) p q n h a b =
      ((pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)).f n).hom'
        (prodChain R Φ p q n h a b) := by
    intro a b
    subst h
    change ((pairMap R _ _ (prodMapC (Φ.trans Ψ)) (prod_mapsTo (Φ.trans Ψ))).f (p + q)).hom'
        (relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b) =
      ((pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)).f (p + q)).hom'
        (((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p + q)).hom'
          (relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b))
    rw [pm_pm]
    rfl
  have hc : prodCycle R (Φ.trans Ψ) p q n h x y =
      (HomologicalComplex.cyclesMap
        (pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)) n).hom
        (prodCycle R Φ p q n h x y) := by
    apply (show Function.Injective ((singularPair R ({0}ᶜ : Set H)).iCycles n).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    have m := CategoryTheory.congr_fun (HomologicalComplex.cyclesMap_i
      (pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)) n)
      (prodCycle R Φ p q n h x y)
    refine Eq.trans ?_ m.symm
    rw [prodCycle_rep, hchain]
    change _ = ((pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)).f n).hom'
      (((singularPair R ({0}ᶜ : Set G)).iCycles n).hom (prodCycle R Φ p q n h x y))
    rw [prodCycle_rep]
  rw [prodClass_apply, prodClass_apply, hc]
  exact (CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality
    (pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ)) n)
    (prodCycle R Φ p q n h x y)).symm

theorem dualLineMap_prodDual (Φ : (E × F) ≃L[ℝ] G) (Ψ : G ≃L[ℝ] H) (p q n m : ℕ)
    (h : p + q = n) (hm : n = m) (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    dualLineMap (R := R) Ψ n m hm (prodDual R Φ p q n h hp hq u v) =
      prodDual R (Φ.trans Ψ) p q m (h.trans hm) hp hq u v := by
  subst hm
  apply prodDual_unique R (Φ.trans Ψ) p q n h hp hq
  intro x y
  change prodDual R Φ p q n h hp hq u v
    ((HomologicalComplex.homologyMap (pairMap R _ _ (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(H, G))
      (clm_mapsTo Ψ.symm)) n).hom (prodClass R (Φ.trans Ψ) p q n h x y)) = _
  have hid : (HomologicalComplex.homologyMap (pairMap R _ _ (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(H, G))
        (clm_mapsTo Ψ.symm)) n).hom (prodClass R (Φ.trans Ψ) p q n h x y) =
      prodClass R Φ p q n h x y := by
    rw [prodClass_trans R Φ Ψ p q n h x y]
    have e : pairMap R _ _ (⟨Ψ, Ψ.continuous⟩ : C(G, H)) (clm_mapsTo Ψ) ≫
        pairMap R _ _ (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(H, G)) (clm_mapsTo Ψ.symm) = 𝟙 _ := by
      rw [HA.pairMap_comp]
      have hid : (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(H, G)).comp ⟨Ψ, Ψ.continuous⟩ =
          ContinuousMap.id G := ContinuousMap.ext fun w => Ψ.symm_apply_apply w
      simp only [hid]
      exact HA.pairMap_id R _ (fun _ h => h)
    have e' := congrArg (fun k => HomologicalComplex.homologyMap k n) e
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e'
    exact CategoryTheory.congr_fun e' _
  rw [hid, prodDual_apply]

end DualLines

/-! ### The product formula with free cochain degrees -/

section Formula

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}

theorem formula_free (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (R : Type) [CommRing R]
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (pp : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (hf : PartialProductFormula A B P chart pp)
    (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
      (ψ : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
        ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))))
      (hψ : Set.MapsTo ψ
        (relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
        (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ)
      (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ),
      IsProductObsEquiv Φ ∧ IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂ ψ ∧
      ∀ (p q N : ℕ) (hN : p + q = N) (x : (twistedChains A R I₁ J₁ K₁).X p)
        (y : (twistedChains B R I₂ J₂ K₂).X q) (D i j : ℤ)
        (hi : i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
        (hj : j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) (hij : i + j = D)
        (hD : D = d + e + (GA.dimE P.lab Finset.univ : ℤ) - (N : ℤ)),
        fixedVal R P.lab Finset.univ _ _ N
          (rv R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))
            D N hD
            ((pp I₁ J₁ I₂ J₂ K₁ K₂).f D
              (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) D i j hij
                (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I₁ J₁ K₁) i p hi x
                  ⊗ₜ[R]
                 rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R I₂ J₂ K₂) j q hj y)))) =
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * e) •
          TensorProduct.map
            (HA.relCast R (congrArg (singularPair R
                (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ).X hN) ∘ₗ
              ((pairMap R _ _ ψ hψ).f (p + q)).hom') LinearMap.id
            (TwistedShuffle.tensorPair
              (relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q)
              (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
                (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ p x) (fixedVal R B.lab Finset.univ _ _ q y)) := by
  obtain ⟨Φ, ψ, hψ, hdim, hΦ, hD', H⟩ := hf I₁ J₁ I₂ J₂ K₁ K₂
  refine ⟨Φ, ψ, hψ, hdim, hΦ, hD', ?_⟩
  intro p q N hN x y D i j hi hj hij hD
  subst hN
  subst hD
  subst hi
  subst hj
  have h := H p q x y
  have e0 : HA.relCast R (congrArg (singularPair R
          (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ).X
        (rfl : p + q = p + q)) ∘ₗ ((pairMap R _ _ ψ hψ).f (p + q)).hom' =
      ((pairMap R _ _ ψ hψ).f (p + q)).hom' :=
    LinearMap.ext fun _ => rfl
  rw [e0]
  refine Eq.trans ?_ h
  simp only [rv, rin, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
    ModuleCat.hom_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_apply, LinearMap.id_apply]

end Formula

/-! ### Associativity of (6.3.2) -/

section Main

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
  [Fintype μ] {d e f : ℤ}

theorem proved (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
    (R : Type) [CommRing R] (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
    (c₁ : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (c₂ : ∀ (I : Finset (ι ⊕ κ)) (J : Finset μ),
      Q.charts.space (productIndex I J) ≃ₜ P.charts.space I × C.charts.space J)
    (c₃ : ∀ (I : Finset κ) (J : Finset μ),
      S.charts.space (productIndex I J) ≃ₜ B.charts.space I × C.charts.space J)
    (c₄ : ∀ (I : Finset ι) (J : Finset (κ ⊕ μ)),
      Q'.charts.space (productIndex I J) ≃ₜ A.charts.space I × S.charts.space J)
    (_p₁ : IsProductCharts A B P c₁) (_p₂ : IsProductCharts P C Q c₂)
    (_p₃ : IsProductCharts B C S c₃) (_p₄ : IsProductCharts A S Q' c₄)
    (pp₁ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (pp₂ : ∀ (I₁ J₁ : Finset (ι ⊕ κ)) (I₂ J₂ : Finset μ) (K₁ : KSet (X × Y)) (K₂ : KSet Z),
      HA.tensorCx ((partialRel P R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
        (partialRel Q R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (pp₃ : ∀ (I₁ J₁ : Finset κ) (I₂ J₂ : Finset μ) (K₁ : KSet Y) (K₂ : KSet Z),
      HA.tensorCx ((partialRel B R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
        (partialRel S R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (pp₄ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset (κ ⊕ μ)) (K₁ : KSet X) (K₂ : KSet (Y × Z)),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel S R I₂ J₂).obj K₂) ⟶
        (partialRel Q' R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (f₁ : PartialProductFormula A B P c₁ pp₁) (f₂ : PartialProductFormula P C Q c₂ pp₂)
    (f₃ : PartialProductFormula B C S c₃ pp₃) (f₄ : PartialProductFormula A S Q' c₄ pp₄)
    (K₁ : KSet X) (K₂ : KSet Y) (K₃ : KSet Z)
    (a b : Finset ι × Finset κ × Finset μ)
    (g : (partialRel Q' R (tripleRight a) (tripleRight b)).obj
          (productSupport K₁ (productSupport K₂ K₃)) ⟶
        (partialRel Q R (tripleLeft a) (tripleLeft b)).obj
          (productSupport (productSupport K₁ K₂) K₃))
    (hg : IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ (productSupport (productSupport K₁ K₂) K₃)
      (productSupport K₁ (productSupport K₂ K₃)) a b g)
    (α : HA.tensorCx (HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
            ((partialRel B R a.2.1 b.2.1).obj K₂)) ((partialRel C R a.2.2 b.2.2).obj K₃) ≅
        HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
          (HA.tensorCx ((partialRel B R a.2.1 b.2.1).obj K₂)
            ((partialRel C R a.2.2 b.2.2).obj K₃)))
    (hα : tensorCxAssociator _ _ _ α) :
    HA.tensorMap (pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂) (𝟙 _) ≫
        pp₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2 (productSupport K₁ K₂) K₃ =
      α.hom ≫ HA.tensorMap (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) ≫
        pp₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2) K₁
          (productSupport K₂ K₃) ≫ g := by
  obtain ⟨Φ₁, ψ₁, hψ₁, hdim₁, hΦ₁, hM₁, F₁⟩ :=
    formula_free A B P R c₁ pp₁ f₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂
  obtain ⟨Φ₂, ψ₂, hψ₂, hdim₂, hΦ₂, hM₂, F₂⟩ :=
    formula_free P C Q R c₂ pp₂ f₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2
      (productSupport K₁ K₂) K₃
  obtain ⟨Φ₃, ψ₃, hψ₃, hdim₃, hΦ₃, hM₃, F₃⟩ :=
    formula_free B C S R c₃ pp₃ f₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃
  obtain ⟨Φ₄, ψ₄, hψ₄, hdim₄, hΦ₄, hM₄, F₄⟩ :=
    formula_free A S Q' R c₄ pp₄ f₄ a.1 b.1 (productIndex a.2.1 a.2.2)
      (productIndex b.2.1 b.2.2) K₁ (productSupport K₂ K₃)
  obtain ⟨Ψ, ψ, hψ, hdim, hΨ, hψz, G⟩ := hg
  -- the two identifications of the obstruction spaces agree
  have hE : ∀ (u : GA.E A.lab Finset.univ) (v : GA.E B.lab Finset.univ)
      (w : GA.E C.lab Finset.univ),
      Φ₂ (Φ₁ (u, v), w) = (Φ₄.trans Ψ) (u, Φ₃ (v, w)) := by
    intro u v w
    funext ⟨k, hk⟩
    change Φ₂ (Φ₁ (u, v), w) ⟨k, hk⟩ = Ψ (Φ₄ (u, Φ₃ (v, w))) ⟨k, hk⟩
    rcases k with (i | j) | k
    · exact eq_of_heq (((hΦ₂.1 (Φ₁ (u, v), w) (Sum.inl i)).trans (hΦ₁.1 (u, v) i)).trans
        (((hΨ.1 (Φ₄ (u, Φ₃ (v, w))) i).trans (hΦ₄.1 (u, Φ₃ (v, w)) i)).symm))
    · exact eq_of_heq (((hΦ₂.1 (Φ₁ (u, v), w) (Sum.inr j)).trans (hΦ₁.2 (u, v) j)).trans
        ((((hΨ.2.1 (Φ₄ (u, Φ₃ (v, w))) j).trans (hΦ₄.2 (u, Φ₃ (v, w)) (Sum.inl j))).trans
          (hΦ₃.1 (v, w) j)).symm))
    · exact eq_of_heq ((hΦ₂.2 (Φ₁ (u, v), w) k).trans
        ((((hΨ.2.2 (Φ₄ (u, Φ₃ (v, w))) k).trans (hΦ₄.2 (u, Φ₃ (v, w)) (Sum.inr k))).trans
          (hΦ₃.2 (v, w) k)).symm))
  -- the two maps of deformation spaces agree
  have hmap : ∀ x y z, ψ₂ (ψ₁ (x, y), z) = ψ (ψ₄ (x, ψ₃ (y, z))) := by
    intro x y z
    set w := ψ₁ (x, y) with hw
    set s := ψ₃ (y, z) with hs
    set t := ψ₄ (x, s) with ht
    have m₁ := hM₁ (x, y)
    have m₂ := hM₂ (w, z)
    have m₃ := hM₃ (y, z)
    have m₄ := hM₄ (x, s)
    have m := hψz t
    rw [← hw] at m₁
    rw [← hs] at m₃
    rw [← ht] at m₄
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [m₂.1, m₁.1, m.1, m₄.1, m₃.1]
      exact hE _ _ _
    · funext k
      rcases k with (i | j) | k
      · rw [m₂.2.1 (Sum.inl i), m₁.2.1 i, m.2.1 i, m₄.2.1 i]
      · rw [m₂.2.1 (Sum.inr j), m₁.2.2.1 j, m.2.2.1 j, m₄.2.2.1 (Sum.inl j), m₃.2.1 j]
      · rw [m₂.2.2.1 k, m.2.2.2.1 k, m₄.2.2.1 (Sum.inr k), m₃.2.2.1 k]
    · apply (c₂ (productIndex b.1 b.2.1) b.2.2).injective
      refine Prod.ext ?_ ?_
      · rw [m₂.2.2.2]
        change w.val.2.2 = _
        apply (c₁ b.1 b.2.1).injective
        rw [m₁.2.2.2]
        refine Prod.ext ?_ ?_
        · rw [m.2.2.2.2.1, m₄.2.2.2]
        · rw [m.2.2.2.2.2.1, m₄.2.2.2]
          change _ = (c₃ b.2.1 b.2.2 s.val.2.2).1
          rw [m₃.2.2.2]
      · rw [m₂.2.2.2, m.2.2.2.2.2.2, m₄.2.2.2]
        change _ = (c₃ b.2.1 b.2.2 s.val.2.2).2
        rw [m₃.2.2.2]
  -- the comparison map on chains, in free cochain degree
  have G' : ∀ (D : ℤ) (N : ℕ)
      (hD' : D = d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ) - (N : ℤ))
      (hD : D = d + e + f + (GA.dimE Q.lab Finset.univ : ℤ) - (N : ℤ))
      (t : ((partialRel Q' R (tripleRight a) (tripleRight b)).obj
        (productSupport K₁ (productSupport K₂ K₃))).X D),
      fixedVal R Q.lab Finset.univ _ _ N
          (rv R (d + e + f + (GA.dimE Q.lab Finset.univ : ℤ))
            (twistedChains Q R (tripleLeft a) (tripleLeft b)
              (productSupport (productSupport K₁ K₂) K₃)) D N hD (g.f D t)) =
        TensorProduct.map ((pairMap R _ _ ψ hψ).f N).hom' (dualLineMap (R := R) Ψ _ _ hdim)
          (fixedVal R Q'.lab Finset.univ _ _ N
            (rv R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))
              (twistedChains Q' R (tripleRight a) (tripleRight b)
                (productSupport K₁ (productSupport K₂ K₃))) D N hD' t)) := by
    intro D N hD' hD t
    obtain ⟨v, rfl⟩ := exists_rin R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))
      (twistedChains Q' R (tripleRight a) (tripleRight b)
        (productSupport K₁ (productSupport K₂ K₃))) D N hD' t
    rw [rv_rin]
    subst hD'
    have h := G N v
    refine Eq.trans ?_ h
    refine congrArg (fixedVal R Q.lab Finset.univ _ _ N) ?_
    simp only [rv, rin, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
      ModuleCat.hom_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_apply,
      LinearMap.id_apply]
    try rfl
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun sk => ?_
  refine TensorProduct.ext' fun t z => ?_
  obtain ⟨⟨s, k⟩, hsk⟩ := sk
  set L := (((HA.tensorMap (pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂) (𝟙 _) ≫
    pp₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2
      (productSupport K₁ K₂) K₃).f n).hom) with hL
  set M := (((α.hom ≫ HA.tensorMap (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) ≫
    pp₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2) K₁
      (productSupport K₂ K₃) ≫ g).f n).hom) with hM
  change L (HA.tensorIn _ _ n s k hsk (t ⊗ₜ[R] z)) =
    M (HA.tensorIn _ _ n s k hsk (t ⊗ₜ[R] z))
  have key : L ∘ₗ HA.tensorIn _ _ n s k hsk ∘ₗ (TensorProduct.mk R _ _).flip z =
      M ∘ₗ HA.tensorIn _ _ n s k hsk ∘ₗ (TensorProduct.mk R _ _).flip z := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun x y => ?_
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    change L (HA.tensorIn _ _ n s k hsk (HA.tensorIn _ _ s i j hij (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      M (HA.tensorIn _ _ n s k hsk (HA.tensorIn _ _ s i j hij (x ⊗ₜ[R] y) ⊗ₜ[R] z))
    change i + j = s at hij
    subst hij
    -- vanishing above the top degree
    by_cases hi : d + (GA.dimE A.lab Finset.univ : ℤ) < i
    · have hx : x = 0 := by
        have e := congrArg (fun k => k.hom x) ((partialRel_zero A R a.1 b.1 K₁ i hi).eq_of_src (𝟙 _) 0)
        exact e
      simp only [hx, TensorProduct.zero_tmul, map_zero]
    by_cases hj : e + (GA.dimE B.lab Finset.univ : ℤ) < j
    · have hy : y = 0 := by
        have e := congrArg (fun k => k.hom y) ((partialRel_zero B R a.2.1 b.2.1 K₂ j hj).eq_of_src (𝟙 _) 0)
        exact e
      simp only [hy, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
    by_cases hk : f + (GA.dimE C.lab Finset.univ : ℤ) < k
    · have hz : z = 0 := by
        have e := congrArg (fun k => k.hom z) ((partialRel_zero C R a.2.2 b.2.2 K₃ k hk).eq_of_src (𝟙 _) 0)
        exact e
      simp only [hz, TensorProduct.tmul_zero, map_zero]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ) :=
      ⟨(d + (GA.dimE A.lab Finset.univ : ℤ) - i).toNat, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ) :=
      ⟨(e + (GA.dimE B.lab Finset.univ : ℤ) - j).toNat, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, k = f + (GA.dimE C.lab Finset.univ : ℤ) - (r : ℤ) :=
      ⟨(f + (GA.dimE C.lab Finset.univ : ℤ) - k).toNat, by omega⟩
    obtain ⟨x', rfl⟩ := exists_rin R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R a.1 b.1 K₁) i p hp x
    obtain ⟨y', rfl⟩ := exists_rin R (e + (GA.dimE B.lab Finset.univ : ℤ))
      (twistedChains B R a.2.1 b.2.1 K₂) j q hq y
    obtain ⟨z', rfl⟩ := exists_rin R (f + (GA.dimE C.lab Finset.univ : ℤ))
      (twistedChains C R a.2.2 b.2.2 K₃) k r hr z
    -- degrees
    have hn : n = d + e + f + (GA.dimE Q.lab Finset.univ : ℤ) - ((p + q + r : ℕ) : ℤ) := by
      rw [← hdim₂, ← hdim₁]
      push_cast
      omega
    have hn' : n = d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ) - ((p + q + r : ℕ) : ℤ) := by
      rw [hdim, ← hdim₂, ← hdim₁]
      push_cast
      omega
    have hPdeg : i + j = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) := by
      rw [← hdim₁]
      push_cast
      omega
    have hSdeg : j + k = e + f + (GA.dimE S.lab Finset.univ : ℤ) - ((q + r : ℕ) : ℤ) := by
      rw [← hdim₃]
      push_cast
      omega
    have hN : p + (q + r) = p + q + r := (Nat.add_assoc p q r).symm
    -- the left composite
    obtain ⟨w, hw⟩ := exists_rin R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
      (twistedChains P R (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) (productSupport K₁ K₂))
      (i + j) (p + q) hPdeg
      ((pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂).f (i + j)
        (HA.tensorIn _ _ (i + j) i j rfl
          (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R a.1 b.1 K₁) i p hp x' ⊗ₜ[R]
            rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R a.2.1 b.2.1 K₂) j q hq y')))
    have hLval : L (HA.tensorIn _ _ n (i + j) k hsk
          (HA.tensorIn _ _ (i + j) i j rfl
            (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R a.1 b.1 K₁) i p hp x'
              ⊗ₜ[R]
              rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R a.2.1 b.2.1 K₂) j q hq y')
            ⊗ₜ[R]
            rin R (f + (GA.dimE C.lab Finset.univ : ℤ)) (twistedChains C R a.2.2 b.2.2 K₃) k r hr z')) =
        (pp₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2
          (productSupport K₁ K₂) K₃).f n
          (HA.tensorIn _ _ n (i + j) k hsk
            (rin R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
              (twistedChains P R (productIndex a.1 a.2.1) (productIndex b.1 b.2.1)
                (productSupport K₁ K₂)) (i + j) (p + q) hPdeg w ⊗ₜ[R]
              rin R (f + (GA.dimE C.lab Finset.univ : ℤ)) (twistedChains C R a.2.2 b.2.2 K₃) k r hr z')) := by
      rw [hw]
      exact congrArg _ (HA.tensorMapAux_in (pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂) (𝟙 _) n (i + j) k hsk _ _)
    -- the right composite
    obtain ⟨v, hv⟩ := exists_rin R (e + f + (GA.dimE S.lab Finset.univ : ℤ))
      (twistedChains S R (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
        (productSupport K₂ K₃))
      (j + k) (q + r) hSdeg
      ((pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃).f (j + k)
        (HA.tensorIn _ _ (j + k) j k rfl
          (rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R a.2.1 b.2.1 K₂) j q hq y' ⊗ₜ[R]
            rin R (f + (GA.dimE C.lab Finset.univ : ℤ)) (twistedChains C R a.2.2 b.2.2 K₃) k r hr z')))
    have hMval : M (HA.tensorIn _ _ n (i + j) k hsk
          (HA.tensorIn _ _ (i + j) i j rfl
            (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R a.1 b.1 K₁) i p hp x'
              ⊗ₜ[R]
              rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R a.2.1 b.2.1 K₂) j q hq y')
            ⊗ₜ[R]
            rin R (f + (GA.dimE C.lab Finset.univ : ℤ)) (twistedChains C R a.2.2 b.2.2 K₃) k r hr z')) =
        g.f n ((pp₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2) K₁
          (productSupport K₂ K₃)).f n
          (HA.tensorIn _ _ n i (j + k) (by omega)
            (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R a.1 b.1 K₁) i p hp x' ⊗ₜ[R]
              rin R (e + f + (GA.dimE S.lab Finset.univ : ℤ))
                (twistedChains S R (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
                  (productSupport K₂ K₃)) (j + k) (q + r) hSdeg v))) := by
      have h1 := hα n i j k (by omega)
        (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R a.1 b.1 K₁) i p hp x')
        (rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R a.2.1 b.2.1 K₂) j q hq y')
        (rin R (f + (GA.dimE C.lab Finset.univ : ℤ)) (twistedChains C R a.2.2 b.2.2 K₃) k r hr z')
      rw [hv]
      refine congrArg (fun m => g.f n ((pp₄ a.1 b.1 (productIndex a.2.1 a.2.2)
        (productIndex b.2.1 b.2.2) K₁ (productSupport K₂ K₃)).f n m)) ?_
      refine (congrArg (HA.tensorMapAux (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) n) h1).trans ?_
      exact HA.tensorMapAux_in (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) n i (j + k) (by omega) _ _
    rw [hLval, hMval]
    apply rv_injective R (d + e + f + (GA.dimE Q.lab Finset.univ : ℤ))
      (twistedChains Q R (tripleLeft a) (tripleLeft b)
        (productSupport (productSupport K₁ K₂) K₃)) n (p + q + r) hn
    apply fixedVal_injective R Q.lab Finset.univ
    refine Eq.trans (F₂ (p + q) r (p + q + r) rfl w z' n (i + j) k hPdeg hr hsk hn) ?_
    refine Eq.trans ?_ (G' n (p + q + r) hn' hn _).symm
    have hwv := F₁ p q (p + q) rfl x' y' (i + j) i j hp hq rfl hPdeg
    rw [← hw, rv_rin] at hwv
    have hvv := F₃ q r (q + r) rfl y' z' (j + k) j k hq hr rfl hSdeg
    rw [← hv, rv_rin] at hvv
    have h4 := F₄ p (q + r) (p + q + r) hN x' v n i (j + k) hp hSdeg (by omega) hn'
    rw [hwv]
    refine Eq.trans ?_ (congrArg (TensorProduct.map _ _) h4).symm
    rw [hvv]
    generalize fixedVal R A.lab Finset.univ _ _ p x' = Xv
    generalize fixedVal R B.lab Finset.univ _ _ q y' = Yv
    generalize fixedVal R C.lab Finset.univ _ _ r z' = Zv
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    have hs : HA.shiftSign R ((d + e + (GA.dimE P.lab Finset.univ : ℤ)) *
              (f + (GA.dimE C.lab Finset.univ : ℤ) - (r : ℤ)) +
            (GA.dimE P.lab Finset.univ : ℤ) * f) *
          HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * e) =
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + f + (GA.dimE S.lab Finset.univ : ℤ) - ((q + r : ℕ) : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * (e + f)) *
          HA.shiftSign R ((e + (GA.dimE B.lab Finset.univ : ℤ)) *
              (f + (GA.dimE C.lab Finset.univ : ℤ) - (r : ℤ)) +
            (GA.dimE B.lab Finset.univ : ℤ) * f) := by
      rw [ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.shiftSign_mul_add,
        ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.shiftSign_mul_add]
      congr 1
      rw [← hdim₁, ← hdim₃]
      push_cast
      ring
    rw [hs]
    refine congrArg (fun m => (_ : R) • m) ?_
    induction Xv using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul xa u =>
      induction Yv using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul yb v₀ =>
        induction Zv using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | tmul zc w₀ =>
          simp only [TwistedShuffle.tensorPair_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
          have hdual : ExteriorDual.prodDual R Φ₂ (GA.dimE P.lab Finset.univ)
                (GA.dimE C.lab Finset.univ) (GA.dimE Q.lab Finset.univ) hdim₂
                (finrank_obstruction _ _) (finrank_obstruction _ _)
                (ExteriorDual.prodDual R Φ₁ (GA.dimE A.lab Finset.univ)
                  (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ) hdim₁
                  (finrank_obstruction _ _) (finrank_obstruction _ _) u v₀) w₀ =
              dualLineMap (R := R) Ψ _ _ hdim
                (ExteriorDual.prodDual R Φ₄ (GA.dimE A.lab Finset.univ)
                  (GA.dimE S.lab Finset.univ) (GA.dimE Q'.lab Finset.univ) hdim₄
                  (finrank_obstruction _ _) (finrank_obstruction _ _) u
                  (ExteriorDual.prodDual R Φ₃ (GA.dimE B.lab Finset.univ)
                    (GA.dimE C.lab Finset.univ) (GA.dimE S.lab Finset.univ) hdim₃
                    (finrank_obstruction _ _) (finrank_obstruction _ _) v₀ w₀)) := by
            rw [dualLineMap_prodDual]
            exact ImplicitAtlas.Full.FA.CycleProduct.prodDual_assoc R Φ₁ Φ₂ Φ₃ (Φ₄.trans Ψ) hE
              _ _ _ _ _ _ hdim₁ hdim₂ hdim₃ (hdim₄.trans hdim) _ _ _ _ _ u v₀ w₀
          refine congrArg₂ (fun m n => m ⊗ₜ[R] n) ?_ hdual
          exact chain_identity R _ _ _ _ _ _ _ ψ₁ hψ₁ ψ₂ hψ₂ ψ₃ hψ₃ ψ₄ hψ₄ ψ hψ hmap p q r
            xa yb zc hN
  exact LinearMap.congr_fun key t

end Main

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc

end
