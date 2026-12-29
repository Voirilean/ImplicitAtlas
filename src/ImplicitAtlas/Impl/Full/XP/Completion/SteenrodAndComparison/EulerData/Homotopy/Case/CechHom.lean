import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechNatural
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechPush

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 1000000

section OpenCompactNatural

variable {R : Type} [CommRing R]

/-- Special case on the same compact space `X`: `IsOpenCompactComparison` is natural with
respect to a morphism `v : G ⟶ F` of open modules. -/
theorem openCompact_natural_hom
    {U X : Type} [TopologicalSpace U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {H : HA.OpenModule R U} {G F : HA.OpenModule R X}
    (g : C(X, U)) (u : H.Hom (HA.directOpen g G)) (v : G.Hom F)
    (w : H.Hom (HA.directOpen g F)) (hw : w = u ≫ VA.directOpenMap g v)
    (p : ℕ)
    (ΦG : HA.openCechH G p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact G)) (p : ℤ))
    (hΦG : HA.CompactCech.IsOpenCompactComparison G p ΦG)
    (ΦF : HA.openCechH F p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) (p : ℤ))
    (hΦF : HA.CompactCech.IsOpenCompactComparison F p ΦF)
    (α : RelCechH H ⊥ p) :
    HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v)) (p : ℤ)
        (ΦG (toOpenCechH G ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) u p α))) =
      ΦF (toOpenCechH F ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) w p α)) := by
  obtain ⟨V, c, hc, rfl⟩ := exists_relClass (R := R) (F := H) (A := ⊥) (p := p) α
  let VX := PairCover.comap g (A := ⊥) (A' := ⊥) (fun _ h => h) V
  let cG := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull u p c
  have hcG := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull_cocycles u p c hc
  let cF := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull w p c
  have hcF := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull_cocycles w p c hc
  rw [relPull_relClass, toOpenCechH_relClass, relPull_relClass, toOpenCechH_relClass]
  obtain ⟨m, C, k, hk⟩ := ImplicitAtlas.Full.XP.CechAlpha.exists_data VX.cover
  have hdG := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := X) G VX.cover p cG hcG.1 C k hk
  have hdF := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := X) F VX.cover p cF hcF.1 C k hk
  rw [hΦG VX.cover cG hcG.1 C k hk hdG, hΦF VX.cover cF hcF.1 C k hk hdF,
    HA.CompactCech.cechHMap_in]
  congr 1
  congr 1
  let KG := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact G))
  let KF := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact F))
  let mapv : KG ⟶ KF :=
    HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v))
  let zG : KG.cycles (p : ℤ) :=
    (KG.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(KG.X (p : ℤ))
      (HA.CompactCech.topChain (HA.alphaToCompact G) C p
        (HA.CompactCech.germFamily G VX.cover C k hk p cG))))
      ((p : ℤ) + 1) (CochainComplex.next ℤ (p : ℤ)) (toSpan_comp_d_zero (p : ℤ) _ hdG)).hom 1
  let zF : KF.cycles (p : ℤ) :=
    (KF.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(KF.X (p : ℤ))
      (HA.CompactCech.topChain (HA.alphaToCompact F) C p
        (HA.CompactCech.germFamily F VX.cover C k hk p cF))))
      ((p : ℤ) + 1) (CochainComplex.next ℤ (p : ℤ)) (toSpan_comp_d_zero (p : ℤ) _ hdF)).hom 1
  have hcyc : (HomologicalComplex.cyclesMap mapv (p : ℤ)).hom zG = zF := by
    apply (ModuleCat.mono_iff_injective (KF.iCycles (p : ℤ))).mp inferInstance
    have h1 : (KF.iCycles (p : ℤ)).hom ((HomologicalComplex.cyclesMap mapv (p : ℤ)).hom zG) =
        (mapv.f (p : ℤ)).hom ((KG.iCycles (p : ℤ)).hom zG) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i mapv (p : ℤ)) zG
    rw [h1, liftCycles_apply_one (p : ℤ) _ hdG, liftCycles_apply_one (p : ℤ) _ hdF]
    funext q T
    have hmapv : ∀ (x : KG.X (p : ℤ)), (mapv.f (p : ℤ)).hom x q T =
        (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (HA.aroundStalkMap v (C.overlap T.val).1)).f ((p : ℤ) - q)).hom (x q T) :=
      fun _ => rfl
    rw [hmapv]
    by_cases hqp : q = p
    · subst hqp
      dsimp only [HA.CompactCech.topChain]
      rw [dif_pos rfl, dif_pos rfl]
      have hnat := singleObjXIsoOfEq_inv_nat
        (HA.aroundStalkMap v (C.overlap T.val).1) ((q : ℤ) - q) (by omega)
        (HA.CompactCech.germFamily G VX.cover C k hk q cG T)
      change (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap v (C.overlap T.val).1)).f ((q : ℤ) - q)).hom
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (HA.aroundSections G (C.overlap T.val).1) ((q : ℤ) - q) _).inv.hom
          (HA.CompactCech.germFamily G VX.cover C k hk q cG T)) =
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (HA.aroundSections F (C.overlap T.val).1) ((q : ℤ) - q) _).inv.hom
          (HA.CompactCech.germFamily F VX.cover C k hk q cF T)
      rw [hnat]
      congr 1
      unfold HA.CompactCech.germFamily
      rw [aroundStalkMap_aroundι]
      congr 1
      subst hw
      let t := k ∘ T.val.orderEmbOfFin T.property
      have hleVX : HA.cechPatch VX.cover t ≤
          Opens.comap g (HA.cechPatch V.cover
            ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)) :=
        fun x hx j => (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).le _ (hx j)
      change (v.app (op (HA.cechPatch VX.cover t))).hom
          ((G.res _ (HA.cechPatch VX.cover t) hleVX).hom ((u.app _).hom _)) =
        (F.res _ (HA.cechPatch VX.cover t) hleVX).hom ((v.app _).hom ((u.app _).hom _))
      exact ConcreteCategory.congr_hom (v.naturality (homOfLE hleVX).op) ((u.app _).hom _)
    · dsimp only [HA.CompactCech.topChain]
      rw [dif_neg hqp, dif_neg hqp]
      change (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap v (C.overlap T.val).1)).f ((p : ℤ) - q)).hom 0 = 0
      exact map_zero _
  change (HomologicalComplex.homologyMap mapv (p : ℤ)).hom ((KG.homologyπ (p : ℤ)).hom zG) =
    (KF.homologyπ (p : ℤ)).hom zF
  have hpi : (HomologicalComplex.homologyMap mapv (p : ℤ)).hom ((KG.homologyπ (p : ℤ)).hom zG) =
      (KF.homologyπ (p : ℤ)).hom ((HomologicalComplex.cyclesMap mapv (p : ℤ)).hom zG) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality mapv (p : ℤ)) zG
  rw [hpi, hcyc]

/-- Scalar multiplication of the coefficient map multiplies `relPull` by that integer. -/
theorem relPull_zsmul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {G : HA.OpenModule R Y} {F : HA.OpenModule R X}
    (f : C(X, Y)) {A : Opens X} {A' : Opens Y} (hf : ∀ x ∈ A, f x ∈ A')
    (φ : G.Hom (HA.directOpen f F)) (k : ℤ) (p : ℕ) (α : RelCechH G A' p) :
    relPull f hf (k • φ) p α = k • relPull f hf φ p α := by
  obtain ⟨V, c, hc, rfl⟩ := exists_relClass (R := R) (F := G) (A := A') (p := p) α
  rw [relPull_relClass, relPull_relClass]
  have h1 : (PairCover.comapMap f hf V).pull (k • φ) p c =
      k • (PairCover.comapMap f hf V).pull φ p c := by
    funext t
    change (F.res _ _ _).hom (((k • φ).app _).hom _) = k • (F.res _ _ _).hom ((φ.app _).hom _)
    rw [← map_zsmul]
    congr 1
    simp
  change ((relB F A p).comap (relZ F A p).subtype).mkQ _ =
    k • ((relB F A p).comap (relZ F A p).subtype).mkQ _
  rw [← map_zsmul]
  refine congrArg ((relB F A p).comap (relZ F A p).subtype).mkQ (Subtype.ext ?_)
  change relIn F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull (k • φ) p c) =
    k • relIn F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull φ p c)
  rw [h1, map_zsmul]

end OpenCompactNatural

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
