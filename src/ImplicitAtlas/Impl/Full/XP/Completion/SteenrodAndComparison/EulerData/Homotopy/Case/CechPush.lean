import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechNatural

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

/-- `IsOpenCompactComparison` intertwines `relPull` along `f : Y → X` with `PushCorresponds`. -/
theorem pushCorresponds_of_relPull
    {U X Y : Type} [TopologicalSpace U]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {H : HA.OpenModule R U} {G : HA.OpenModule R X} {F : HA.OpenModule R Y}
    (g : C(X, U)) (f : C(Y, X))
    (u : H.Hom (HA.directOpen g G)) (v : G.Hom (HA.directOpen f F))
    (w : H.Hom (HA.directOpen (g.comp f) F))
    (hw : w = u ≫ VA.directOpenMap g v)
    (p : ℕ)
    (ΦX : HA.openCechH G p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact G)) (p : ℤ))
    (hΦX : HA.CompactCech.IsOpenCompactComparison G p ΦX)
    (ΦY : HA.openCechH F p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) (p : ℤ))
    (hΦY : HA.CompactCech.IsOpenCompactComparison F p ΦY)
    (α : RelCechH H ⊥ p) :
    VA.PushCorresponds f F (p : ℤ)
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v)) (p : ℤ)
        (ΦX (toOpenCechH G ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) u p α))))
      (ΦY (toOpenCechH F ⊥ p (relPull (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) w p α))) := by
  obtain ⟨V, c, hc, rfl⟩ := exists_relClass (R := R) (F := H) (A := ⊥) (p := p) α
  let VX := PairCover.comap g (A := ⊥) (A' := ⊥) (fun _ h => h) V
  let VY := PairCover.comap (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) V
  let cX := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull u p c
  have hcX := (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull_cocycles u p c hc
  let cY := (PairCover.comapMap (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull w p c
  have hcY := (PairCover.comapMap (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) V).pull_cocycles w p c hc
  rw [relPull_relClass, toOpenCechH_relClass, relPull_relClass, toOpenCechH_relClass]
  obtain ⟨m, C, k, hk⟩ := ImplicitAtlas.Full.XP.CechAlpha.exists_data VX.cover
  have hkY : ∀ i : Fin m, ((VA.pullbackCover f C).piece i).1 ⊆ (VY.cover.set (k i) : Set Y) := by
    intro i y hy
    have h1 : f y ∈ (VX.cover.set (k i) : Set X) := hk i hy
    cases hki : k i with
    | inl a =>
      rw [hki] at h1
      exact h1
    | inr a =>
      rw [hki] at h1
      exact False.elim h1.2
  have hdX := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := X) G VX.cover p cX hcX.1 C k hk
  have hdY := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := Y) F VY.cover p cY hcY.1
    (VA.pullbackCover f C) k hkY
  rw [hΦX VX.cover cX hcX.1 C k hk hdX, hΦY VY.cover cY hcY.1 (VA.pullbackCover f C) k hkY hdY]
  rw [HA.CompactCech.cechHMap_in]
  let KX := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact G))
  let KXd := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F)))
  let KY := HA.compactTotal (VA.pullbackCover f C) (HA.CompactCech.moduleKComplex (HA.alphaToCompact F))
  let zX : KX.cycles (p : ℤ) :=
    (KX.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(KX.X (p : ℤ))
      (HA.CompactCech.topChain (HA.alphaToCompact G) C p
        (HA.CompactCech.germFamily G VX.cover C k hk p cX))))
      ((p : ℤ) + 1) (CochainComplex.next ℤ (p : ℤ)) (toSpan_comp_d_zero (p : ℤ) _ hdX)).hom 1
  let mapv : KX ⟶ KXd :=
    HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v))
  let η : KXd.cycles (p : ℤ) := (HomologicalComplex.cyclesMap mapv (p : ℤ)).hom zX
  let η' : KY.cycles (p : ℤ) :=
    (KY.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(KY.X (p : ℤ))
      (HA.CompactCech.topChain (HA.alphaToCompact F) (VA.pullbackCover f C) p
        (HA.CompactCech.germFamily F VY.cover (VA.pullbackCover f C) k hkY p cY))))
      ((p : ℤ) + 1) (CochainComplex.next ℤ (p : ℤ)) (toSpan_comp_d_zero (p : ℤ) _ hdY)).hom 1
  refine ⟨m, C, η, η', ?_, ?_, ?_⟩
  · intro q T
    have hiη' : (KY.iCycles (p : ℤ)).hom η' =
        HA.CompactCech.topChain (HA.alphaToCompact F) (VA.pullbackCover f C) p
          (HA.CompactCech.germFamily F VY.cover (VA.pullbackCover f C) k hkY p cY) :=
      liftCycles_apply_one (p : ℤ) _ hdY
    have hiη : (KXd.iCycles (p : ℤ)).hom η =
        (mapv.f (p : ℤ)).hom (HA.CompactCech.topChain (HA.alphaToCompact G) C p
          (HA.CompactCech.germFamily G VX.cover C k hk p cX)) := by
      have h1 : (KXd.iCycles (p : ℤ)).hom ((HomologicalComplex.cyclesMap mapv (p : ℤ)).hom zX) =
          (mapv.f (p : ℤ)).hom ((KX.iCycles (p : ℤ)).hom zX) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i mapv (p : ℤ)) zX
      exact h1.trans (congrArg (mapv.f (p : ℤ)).hom (liftCycles_apply_one (p : ℤ) _ hdX))
    rw [hiη', hiη]
    have hmapv : ∀ (x : KX.X (p : ℤ)), (mapv.f (p : ℤ)).hom x q T =
        (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (HA.aroundStalkMap v (C.overlap T.val).1)).f ((p : ℤ) - q)).hom (x q T) :=
      fun _ => rfl
    rw [hmapv]
    by_cases hqp : q = p
    · subst hqp
      dsimp only [HA.CompactCech.topChain]
      rw [dif_pos rfl, dif_pos rfl]
      have hnat1 := singleObjXIsoOfEq_inv_nat
        (HA.aroundStalkMap v (C.overlap T.val).1) ((q : ℤ) - q) (by omega)
        (HA.CompactCech.germFamily G VX.cover C k hk q cX T)
      have hnat2 := singleObjXIsoOfEq_inv_nat
        (VA.aroundPreimage f F (C.overlap T.val).1) ((q : ℤ) - q) (by omega)
        ((HA.aroundStalkMap v (C.overlap T.val).1).hom
          (HA.CompactCech.germFamily G VX.cover C k hk q cX T))
      change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          ((HA.alphaToCompact F).obj ((VA.pullbackCover f C).overlap T.val)) ((q : ℤ) - q) _).inv.hom
          (HA.CompactCech.germFamily F VY.cover (VA.pullbackCover f C) k hkY q cY T) =
        (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (VA.aroundPreimage f F (C.overlap T.val).1)).f ((q : ℤ) - q)).hom
          ((((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
              (HA.aroundStalkMap v (C.overlap T.val).1)).f ((q : ℤ) - q)).hom
            ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (HA.aroundSections G (C.overlap T.val).1) ((q : ℤ) - q) _).inv.hom
              (HA.CompactCech.germFamily G VX.cover C k hk q cX T)))
      rw [hnat1, hnat2]
      have hov : (VA.pullbackCover f C).overlap T.val =
          ⟨f ⁻¹' (C.overlap T.val).1, ((C.overlap T.val).2.isClosed.preimage f.continuous).isCompact⟩ := by
        apply Subtype.ext
        ext y
        simp only [CompactCover.overlap, VA.pullbackCover, Set.mem_setOf_eq, Set.mem_preimage]
      have hpatch : HA.cechPatch VY.cover (k ∘ T.val.orderEmbOfFin T.property) =
          Opens.comap f (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)) := by
        ext y
        simp only [HA.cechPatch, Opens.coe_comap, Set.mem_preimage, Opens.mem_mk, Set.mem_setOf_eq]
        refine forall_congr' fun j => ?_
        dsimp only [Function.comp_apply]
        cases k (T.val.orderEmbOfFin T.property j) <;> rfl
      have hcoeff : cY (k ∘ T.val.orderEmbOfFin T.property) =
          (F.res _ _ hpatch.le).hom
            ((v.app (op (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))).hom
              (cX (k ∘ T.val.orderEmbOfFin T.property))) := by
        subst hw
        let t := k ∘ T.val.orderEmbOfFin T.property
        have hleVX : HA.cechPatch VX.cover t ≤
            Opens.comap g (HA.cechPatch V.cover
              ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)) :=
          fun x hx j => (PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).le _ (hx j)
        have hnatv :
            (v.app (op (HA.cechPatch VX.cover t))).hom
              ((G.res (Opens.comap g (HA.cechPatch V.cover
                  ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))
                (HA.cechPatch VX.cover t) hleVX).hom
                ((u.app (op (HA.cechPatch V.cover
                  ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))).hom
                  (c ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))) =
            (F.res (Opens.comap f (Opens.comap g (HA.cechPatch V.cover
                ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t))))
              (Opens.comap f (HA.cechPatch VX.cover t)) (OrderHomClass.mono (Opens.comap f) hleVX)).hom
              ((v.app (op (Opens.comap g (HA.cechPatch V.cover
                ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t))))).hom
                ((u.app (op (HA.cechPatch V.cover
                  ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))).hom
                  (c ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))) :=
          ConcreteCategory.congr_hom (v.naturality (homOfLE hleVX).op)
            ((u.app (op (HA.cechPatch V.cover
              ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))).hom
              (c ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))
        change (F.res (Opens.comap (g.comp f) (HA.cechPatch V.cover
              ((PairCover.comapMap g (A := ⊥) (A' := ⊥) (fun _ h => h) V).toFun ∘ t)))
            (HA.cechPatch VY.cover t) _).hom _ =
          (F.res (Opens.comap f (HA.cechPatch VX.cover t)) (HA.cechPatch VY.cover t) hpatch.le).hom
            ((v.app (op (HA.cechPatch VX.cover t))).hom
              ((G.res _ (HA.cechPatch VX.cover t) hleVX).hom _))
        rw [hnatv]
        exact (ConcreteCategory.congr_hom (F.res_comp _ _ _ _ _) _).symm
      have hgerm :
          (VA.aroundPreimage f F (C.overlap T.val).1).hom
            ((HA.aroundStalkMap v (C.overlap T.val).1).hom
              (HA.CompactCech.germFamily G VX.cover C k hk q cX T)) =
          HA.CompactCech.germFamily F VY.cover (VA.pullbackCover f C) k hkY q cY T := by
        unfold HA.CompactCech.germFamily
        rw [aroundStalkMap_aroundι, aroundPreimage_aroundι]
        have hle : HA.cechPatch VY.cover (k ∘ T.val.orderEmbOfFin T.property) ≤
            Opens.comap f (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)) := hpatch.le
        have hres :
            (HA.aroundι F (HA.cechPatch VY.cover (k ∘ T.val.orderEmbOfFin T.property))
              ⟨f ⁻¹' (C.overlap T.val).1, ((C.overlap T.val).2.isClosed.preimage f.continuous).isCompact⟩
              (fun y hy j => hkY _ (hy _ (Finset.orderEmbOfFin_mem T.val T.property j)))).hom
              ((F.res _ _ hle).hom
                ((v.app (op (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))).hom
                  (cX (k ∘ T.val.orderEmbOfFin T.property)))) =
            (HA.aroundι F (Opens.comap f (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))
              ⟨f ⁻¹' (C.overlap T.val).1, ((C.overlap T.val).2.isClosed.preimage f.continuous).isCompact⟩
              (Set.preimage_mono (fun x hx j =>
                hk _ (hx _ (Finset.orderEmbOfFin_mem T.val T.property j))))).hom
              ((v.app (op (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))).hom
                (cX (k ∘ T.val.orderEmbOfFin T.property))) :=
          ConcreteCategory.congr_hom
            (colimit.w (HA.openAroundDiagram F (f ⁻¹' (C.overlap T.val).1))
              (homOfLE (show
                (⟨HA.cechPatch VY.cover (k ∘ T.val.orderEmbOfFin T.property),
                  fun y hy j => hkY _ (hy _ (Finset.orderEmbOfFin_mem T.val T.property j))⟩ :
                  HA.OpenAround (f ⁻¹' (C.overlap T.val).1)) ≤
                ⟨Opens.comap f (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)),
                  Set.preimage_mono (fun x hx j =>
                    hk _ (hx _ (Finset.orderEmbOfFin_mem T.val T.property j)))⟩ from hle)).op)
            ((v.app (op (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))).hom
              (cX (k ∘ T.val.orderEmbOfFin T.property)))
        rw [hcoeff]
        change (HA.aroundι F (Opens.comap f (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))
            ⟨f ⁻¹' (C.overlap T.val).1, _⟩ _).hom
            ((v.app (op (HA.cechPatch VX.cover (k ∘ T.val.orderEmbOfFin T.property)))).hom
              (cX (k ∘ T.val.orderEmbOfFin T.property))) = _
        rw [← hres]
        rfl
      rw [hgerm]
      rfl
    · dsimp only [HA.CompactCech.topChain]
      rw [dif_neg hqp, dif_neg hqp]
      change (0 : _) = (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (VA.aroundPreimage f F (C.overlap T.val).1)).f ((p : ℤ) - q)).hom
        ((((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (HA.aroundStalkMap v (C.overlap T.val).1)).f ((p : ℤ) - q)).hom 0)
      rw [map_zero, map_zero]
  · congr 1
    congr 1
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality mapv (p : ℤ)) zX
  · rfl


end OpenCompactNatural

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
