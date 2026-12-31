import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Mor

/-! Pardon, arXiv:1309.2370v6, §8.7: the two ways of multiplying three MF-sets agree after
reassociating, by the associativity law of the underlying F-module. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The associator of MF-sets -/

private theorem append_reindex_right (a b c : ℕ) (u : Fin a → ℝ) (v : Fin b → ℝ)
    (w : Fin c → ℝ) :
    Fin.append u (Fin.append v w) =
      LinearMap.funLeft ℝ ℝ (Fin.cast (Nat.add_assoc a b c).symm)
        (Fin.append (Fin.append u v) w) := by
  funext i
  rw [LinearMap.funLeft_apply, Fin.append_assoc]
  simp

private theorem append_reindex_left (a b c : ℕ) (u : Fin a → ℝ) (v : Fin b → ℝ)
    (w : Fin c → ℝ) :
    Fin.append (Fin.append u v) w =
      LinearMap.funLeft ℝ ℝ (Fin.cast (Nat.add_assoc a b c))
        (Fin.append u (Fin.append v w)) := by
  funext i
  rw [LinearMap.funLeft_apply, Fin.append_assoc]
  rfl

private theorem isPLMap_linear {X : Type*} {a b : ℕ} {e : X → Euc a} (he : IsPLMap e e)
    (f : X → Euc b) (L : Euc a →ₗ[ℝ] Euc b) (hf : ∀ x, f x = L (e x)) : IsPLMap e f := by
  obtain ⟨T, hcov, -⟩ := he
  exact ⟨T, hcov, fun σ _ => ⟨L.toAffineMap, fun x _ => hf x⟩⟩

theorem valid_assoc {I I' I'' : Type} (Y : MFSet I) (Y' : MFSet I') (Y'' : MFSet I'') :
    (FaceIndex.assoc Y.toFaceIndex Y'.toFaceIndex Y''.toFaceIndex).Valid := by
  refine ⟨fun p => ⟨?_, ?_, fun x => rfl, fun s => ?_⟩,
    fun p s => ⟨rfl, fun x => rfl, fun t => rfl⟩⟩
  · exact isPLMap_linear (IsPLMap.prod (IsPLMap.prod (isPLMap_emb Y p.1.1)
      (isPLMap_emb Y' p.1.2)) (isPLMap_emb Y'' p.2)) _ _
      (fun x => append_reindex_right _ _ _ _ _ _)
  · exact isPLMap_linear (IsPLMap.prod (isPLMap_emb Y p.1.1)
      (IsPLMap.prod (isPLMap_emb Y' p.1.2) (isPLMap_emb Y'' p.2))) _ _
      (fun y => append_reindex_left _ _ _ _ _ _)
  · exact (Nat.add_assoc _ _ _).symm

/-! ### Points of a triple product of spaces -/

theorem prod_fst_point {X Y : TopCat.{0}} (z : ↥(X ⊗ Y)) :
    (Limits.prod.fst : X ⨯ Y ⟶ X) z = (FA.TopCat.tensorHomeo X Y z).1 := by
  change _ = ((TopCat.prodIsoProd X Y).hom z).1
  rw [TopCat.prodIsoProd_hom_apply]

theorem prod_snd_point {X Y : TopCat.{0}} (z : ↥(X ⊗ Y)) :
    (Limits.prod.snd : X ⨯ Y ⟶ Y) z = (FA.TopCat.tensorHomeo X Y z).2 := by
  change _ = ((TopCat.prodIsoProd X Y).hom z).2
  rw [TopCat.prodIsoProd_hom_apply]

private theorem assoc_fst (A B D : TopCat.{0}) :
    (α_ A B D).hom ≫ (Limits.prod.fst : A ⨯ (B ⨯ D) ⟶ A) =
      (Limits.prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) ≫ Limits.prod.fst :=
  Limits.prod.lift_fst _ _

private theorem assoc_snd_fst (A B D : TopCat.{0}) :
    ((α_ A B D).hom ≫ (Limits.prod.snd : A ⨯ (B ⨯ D) ⟶ B ⨯ D)) ≫ Limits.prod.fst =
      (Limits.prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) ≫ Limits.prod.snd :=
  (congrArg (fun f => f ≫ (Limits.prod.fst : B ⨯ D ⟶ B)) (Limits.prod.lift_snd _ _)).trans
    (Limits.prod.lift_fst _ _)

private theorem assoc_snd_snd (A B D : TopCat.{0}) :
    ((α_ A B D).hom ≫ (Limits.prod.snd : A ⨯ (B ⨯ D) ⟶ B ⨯ D)) ≫ Limits.prod.snd =
      (Limits.prod.snd : (A ⨯ B) ⨯ D ⟶ D) :=
  (congrArg (fun f => f ≫ (Limits.prod.snd : B ⨯ D ⟶ D)) (Limits.prod.lift_snd _ _)).trans
    (Limits.prod.lift_snd _ _)

theorem associator_point {A B D : TopCat.{0}} (a : ↥A) (b : ↥B) (d : ↥D) :
    (α_ A B D).hom ((FA.TopCat.tensorHomeo (A ⊗ B) D).symm
        ((FA.TopCat.tensorHomeo A B).symm (a, b), d)) =
      (FA.TopCat.tensorHomeo A (B ⊗ D)).symm (a, (FA.TopCat.tensorHomeo B D).symm (b, d)) := by
  set z := (FA.TopCat.tensorHomeo (A ⊗ B) D).symm
    ((FA.TopCat.tensorHomeo A B).symm (a, b), d) with hz
  have h1 : FA.TopCat.tensorHomeo (A ⊗ B) D z =
      ((FA.TopCat.tensorHomeo A B).symm (a, b), d) := by
    rw [hz, Homeomorph.apply_symm_apply]
  have hfz : (Limits.prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) z =
      (FA.TopCat.tensorHomeo A B).symm (a, b) :=
    (prod_fst_point (X := A ⊗ B) (Y := D) z).trans (by rw [h1])
  have hsz : (Limits.prod.snd : (A ⨯ B) ⨯ D ⟶ D) z = d :=
    (prod_snd_point (X := A ⊗ B) (Y := D) z).trans (by rw [h1])
  have ha : (Limits.prod.fst : A ⨯ B ⟶ A) ((FA.TopCat.tensorHomeo A B).symm (a, b)) = a :=
    (prod_fst_point (X := A) (Y := B) _).trans (by rw [Homeomorph.apply_symm_apply])
  have hb : (Limits.prod.snd : A ⨯ B ⟶ B) ((FA.TopCat.tensorHomeo A B).symm (a, b)) = b :=
    (prod_snd_point (X := A) (Y := B) _).trans (by rw [Homeomorph.apply_symm_apply])
  have k1 : (Limits.prod.fst : A ⨯ (B ⨯ D) ⟶ A) ((α_ A B D).hom z) = a := by
    refine (ConcreteCategory.congr_hom (assoc_fst A B D) z).trans ?_
    change (Limits.prod.fst : A ⨯ B ⟶ A)
      ((Limits.prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) z) = a
    rw [hfz]
    exact ha
  have k2 : (Limits.prod.fst : B ⨯ D ⟶ B)
      ((Limits.prod.snd : A ⨯ (B ⨯ D) ⟶ B ⨯ D) ((α_ A B D).hom z)) = b := by
    refine (ConcreteCategory.congr_hom (assoc_snd_fst A B D) z).trans ?_
    change (Limits.prod.snd : A ⨯ B ⟶ B)
      ((Limits.prod.fst : (A ⨯ B) ⨯ D ⟶ A ⨯ B) z) = b
    rw [hfz]
    exact hb
  have k3 : (Limits.prod.snd : B ⨯ D ⟶ D)
      ((Limits.prod.snd : A ⨯ (B ⨯ D) ⟶ B ⨯ D) ((α_ A B D).hom z)) = d :=
    (ConcreteCategory.congr_hom (assoc_snd_snd A B D) z).trans hsz
  apply (FA.TopCat.tensorHomeo A (B ⊗ D)).injective
  rw [Homeomorph.apply_symm_apply]
  refine Prod.ext ((prod_fst_point (X := A) (Y := B ⊗ D) _).symm.trans k1) ?_
  apply (FA.TopCat.tensorHomeo B D).injective
  rw [Homeomorph.apply_symm_apply]
  have hs := (prod_snd_point (X := A) (Y := B ⊗ D) ((α_ A B D).hom z)).symm
  rw [hs]
  exact Prod.ext ((prod_fst_point (X := B) (Y := D) _).symm.trans k2)
    ((prod_snd_point (X := B) (Y := D) _).symm.trans k3)

/-! ### The two triple products -/

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

variable {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
  (d₄ : FA.ProdDatum T A₁ T₂)

theorem mor_prod_assoc :
    (pm c d₂).1.comp (prodHom (pm c d₁).1 (FaceIndex.Hom.id (c.Y.mf C).toFaceIndex)) =
      ((pm c d₄).1.comp
          (prodHom (FaceIndex.Hom.id (c.Y.mf A₁).toFaceIndex) (pm c d₃).1)).comp
        (FaceIndex.assoc (c.Y.mf A₁).toFaceIndex (c.Y.mf B).toFaceIndex
          (c.Y.mf C).toFaceIndex) := by
  have key : ∀ (i : c.Y.Idx A₁) (j : c.Y.Idx B) (l : c.Y.Idx C)
      (x : (c.Y.mf A₁).toFaceIndex.cell i) (y : (c.Y.mf B).toFaceIndex.cell j)
      (z : (c.Y.mf C).toFaceIndex.cell l),
      (⟨(pm c d₂).1.toFun ((pm c d₁).1.toFun (i, j), l),
          (pm c d₂).1.cellMap _ ((pm c d₁).1.cellMap (i, j) (x, y), z)⟩ :
          Σ k, (c.Y.mf T).toFaceIndex.cell k) =
        ⟨(pm c d₄).1.toFun (i, (pm c d₃).1.toFun (j, l)),
          (pm c d₄).1.cellMap _ (x, (pm c d₃).1.cellMap (j, l) (y, z))⟩ := by
    intro i j l x y z
    have e1 : (c.Y.point T₁).symm ⟨(pm c d₁).1.toFun (i, j), (pm c d₁).1.cellMap (i, j) (x, y)⟩ =
        c.Y.toFModuleData.prodMap d₁
          ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj A₁) (c.Y.toFModuleData.obj B)).symm
            ((c.Y.point A₁).symm ⟨i, x⟩, (c.Y.point B).symm ⟨j, y⟩)) := by
      rw [← pm_point c d₁, Homeomorph.symm_apply_apply]
    have e3 : (c.Y.point T₂).symm ⟨(pm c d₃).1.toFun (j, l), (pm c d₃).1.cellMap (j, l) (y, z)⟩ =
        c.Y.toFModuleData.prodMap d₃
          ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj B) (c.Y.toFModuleData.obj C)).symm
            ((c.Y.point B).symm ⟨j, y⟩, (c.Y.point C).symm ⟨l, z⟩)) := by
      rw [← pm_point c d₃, Homeomorph.symm_apply_apply]
    rw [← pm_point c d₂, ← pm_point c d₄, e1, e3,
      ← whiskerRight_point (c.Y.toFModuleData.prodMap d₁),
      ← whiskerLeft_point (c.Y.toFModuleData.prodMap d₃), ← associator_point]
    exact congrArg (c.Y.point T)
      (congrArg (fun f => f
        ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj A₁ ⊗ c.Y.toFModuleData.obj B)
            (c.Y.toFModuleData.obj C)).symm
          ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj A₁) (c.Y.toFModuleData.obj B)).symm
            ((c.Y.point A₁).symm ⟨i, x⟩, (c.Y.point B).symm ⟨j, y⟩),
            (c.Y.point C).symm ⟨l, z⟩)))
        (c.Y.toFModule.assoc d₁ d₂ d₃ d₄))
  have hs : ∀ p, Function.Surjective
      ((((c.Y.mf A₁).toFaceIndex.prod (c.Y.mf B).toFaceIndex).prod
        (c.Y.mf C).toFaceIndex).obj p).strat := by
    intro p s
    obtain ⟨x, hx⟩ := ((c.Y.mf A₁).valid.1 p.1.1).strat_surjective s.1.1
    obtain ⟨y, hy⟩ := ((c.Y.mf B).valid.1 p.1.2).strat_surjective s.1.2
    obtain ⟨z, hz⟩ := ((c.Y.mf C).valid.1 p.2).strat_surjective s.2
    exact ⟨((x, y), z), Prod.ext (Prod.ext hx hy) hz⟩
  have hne : ∀ p : (c.Y.Idx A₁ × c.Y.Idx B) × c.Y.Idx C,
      Nonempty (((c.Y.mf A₁).toFaceIndex.cell p.1.1 × (c.Y.mf B).toFaceIndex.cell p.1.2) ×
        (c.Y.mf C).toFaceIndex.cell p.2) := by
    intro p
    obtain ⟨x, _⟩ := ((c.Y.mf A₁).valid.1 p.1.1).strat_surjective
      ((c.Y.mf A₁).toFaceIndex.obj p.1.1).top
    obtain ⟨y, _⟩ := ((c.Y.mf B).valid.1 p.1.2).strat_surjective
      ((c.Y.mf B).toFaceIndex.obj p.1.2).top
    obtain ⟨z, _⟩ := ((c.Y.mf C).valid.1 p.2).strat_surjective
      ((c.Y.mf C).toFaceIndex.obj p.2).top
    exact ⟨((x, y), z)⟩
  refine faceHom_ext_of_surjective hs
    (valid_comp (pm c d₂).2 (valid_prodHom _ _ (pm c d₁).2 (valid_id (c.Y.mf C))))
    (valid_comp (valid_comp (pm c d₄).2
      (valid_prodHom _ _ (valid_id (c.Y.mf A₁)) (pm c d₃).2)) (valid_assoc _ _ _))
    (funext fun p => ?_) (fun p x => ?_)
  · obtain ⟨x⟩ := hne p
    exact (Sigma.mk.inj_iff.1 (key p.1.1 p.1.2 p.2 x.1.1 x.1.2 x.2)).1
  · exact (Sigma.mk.inj_iff.1 (key p.1.1 p.1.2 p.2 x.1.1 x.1.2 x.2)).2

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
