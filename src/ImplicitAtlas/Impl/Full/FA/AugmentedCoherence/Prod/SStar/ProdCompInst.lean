import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdComp

/-!
Instantiation of `virtualPush_prodComponent_gen` for `prodComponent`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 50000

variable {R : Type} [CommRing R]

private theorem comp3_apply {A B C D : HA.ComplexOf R}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (m : ℤ) (v : A.X m) :
    ((f ≫ g ≫ h).f m).hom v = (h.f m).hom ((g.f m).hom ((f.f m).hom v)) := by
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

private theorem prodComponent_eq
    {X₁ X₂ Y : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {d e f : ℤ}
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (Q : GA.Atlas Y μ f) (hQ : GA.UnitsAt Q.lab R)
    (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom
      z = 0) :
    prodComponent PA PB P hA hB hP ext Q hQ S hS hQS φ z hz =
      ext.rel (fullSupport X₁) (fullSupport X₂) ≫
        eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) ≫
        faceComponent P Q hP hQ S hS hQS φ z hz := rfl

private theorem virtualPush_ext_rel_vp_inst
    {X₁ X₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {d e : ℤ}
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (hlab : P.lab = productLabels PA.lab PB.lab)
    (I₁ : Finset ι) (I₂ : Finset κ) (n' i' j' : ℤ) (hij' : i' + j' = n')
    (hdij' : (d + i') + (e + j') = d + e + n')
    (x' : ((partialRel PA R I₁ I₁).obj (fullSupport X₁)).X (d + i'))
    (y' : ((partialRel PB R I₂ I₂).obj (fullSupport X₂)).X (e + j')) :
    ∃ v' : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (fullSupport (X₁ × X₂))).X (d + e + n'),
      ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f (d + e + n')).hom
        (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          (productIndex I₁ I₂)).f (d + e + n')).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n')).hom
            (HA.tensorIn ((partialRel PA R I₁ I₁).obj (fullSupport X₁))
              ((partialRel PB R I₂ I₂).obj (fullSupport X₂))
              (d + e + n') (d + i') (e + j') hdij' (x' ⊗ₜ[R] y')))) =
      ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂)))
        (productIndex I₁ I₂)).f (d + e + n')).hom v' ∧
      ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n').hom v' =
        HA.shiftSign R (d * (e + j')) •
          ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
              (vectorTransport (inrFinIso PA PB P hlab) R) ≫
            vectorProduct R P.lab (Set.range Sum.inl)).f n').hom
            (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
              n' i' j' hij'
              (((VA.partialPush PA R I₁ I₁).f i').hom x' ⊗ₜ[R]
                ((VA.partialPush PB R I₂ I₂).f j').hom y')) := by
  refine ⟨_, virtualPush_ext_rel_h2 P hP (productIndex I₁ I₂) (d + e + n') _, ?_⟩
  have h3 := virtualPush_ext_rel_h3 PA PB P hA hB hP ext hlab I₁ I₂ n' i' j' hij' x' y'
  exact (congrArg (fun (p : (d + i') + (e + j') = d + e + n') =>
    ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n').hom
      (((eqToHom (congrArg (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
          productSupport_fullSupport)).f (d + e + n')).hom
        (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n')).hom
          (HA.tensorIn ((partialRel PA R I₁ I₁).obj (fullSupport X₁))
            ((partialRel PB R I₂ I₂).obj (fullSupport X₂))
            (d + e + n') (d + i') (e + j') p (x' ⊗ₜ[R] y')))))
    (Subsingleton.elim hdij' _)).trans h3

private theorem virtualPush_of_eq
    {X₁ X₂ Y : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {d e f : ℤ} (hf : d + e = f)
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (hlab : P.lab = productLabels PA.lab PB.lab)
    (Q : GA.Atlas Y μ f) (hQ : GA.UnitsAt Q.lab R)
    (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom
      z = 0)
    (gV : (virtualRel P R hP).obj (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (virtualRel P R hP).obj (fullSupport (X₁ × X₂)))
    (hgV_in : ∀ (m : ℤ) (r : ℕ)
      (w : HA.flagColumn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
        r (m + (r : ℤ))),
      ∃ w' : HA.flagColumn (relDiagram P R hP (fullSupport (X₁ × X₂))) r (m + (r : ℤ)),
        (gV.f m).hom
          (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            r m w) =
        HA.flagSumIn (relDiagram P R hP (fullSupport (X₁ × X₂))) r m w')
    (hgV_vp : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (n i j : ℤ) (hij : i + j = n)
      (hdij' : (d + i) + (e + j) = d + e + n)
      (x : ((partialRel PA R I₁ I₁).obj (fullSupport X₁)).X (d + i))
      (y : ((partialRel PB R I₂ I₂).obj (fullSupport X₂)).X (e + j)),
      ∃ v' : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
          (fullSupport (X₁ × X₂))).X (d + e + n),
        (gV.f (d + e + n)).hom
          (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((partialRel PA R I₁ I₁).obj (fullSupport X₁))
                ((partialRel PB R I₂ I₂).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) hdij' (x ⊗ₜ[R] y)))) =
        ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂)))
          (productIndex I₁ I₂)).f (d + e + n)).hom v' ∧
        ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom v' =
          HA.shiftSign R (d * (e + j)) •
            ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
                (vectorTransport (inrFinIso PA PB P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
              (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
                n i j hij
                (((VA.partialPush PA R I₁ I₁).f i).hom x ⊗ₜ[R]
                  ((VA.partialPush PB R I₂ I₂).f j).hom y)))
    (F : HA.tensorCx ((virtualRel PA R hA).obj (fullSupport X₁))
        ((virtualRel PB R hB).obj (fullSupport X₂)) ⟶
      (virtualRel Q R hQ).obj (fullSupport Y))
    (hF : F = ext.rel (fullSupport X₁) (fullSupport X₂) ≫ gV ≫
      faceComponent P Q hP hQ S hS hQS φ z hz)
    (n i j : ℤ) (hij : i + j = n)
    (hdf : d + e + n = f + n) (hdij : (d + i) + (e + j) = d + e + n)
    (x : ((virtualRel PA R hA).obj (fullSupport X₁)).X (d + i))
    (y : ((virtualRel PB R hB).obj (fullSupport X₂)).X (e + j)) :
    ((VA.virtualPush Q R hQ).f n).hom
        ((((virtualRel Q R hQ).obj (fullSupport Y)).XIsoOfEq hdf).hom.hom
          ((F.f (d + e + n)).hom
            (HA.tensorIn ((virtualRel PA R hA).obj (fullSupport X₁))
              ((virtualRel PB R hB).obj (fullSupport X₂)) (d + e + n) (d + i) (e + j)
              hdij (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
            (vectorTransport (inrFinIso PA PB P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl) ≫
          vectorTransport (φ.fin _ _ φ.mem_univ) R ≫
          tensorCycle _ _ z hz ≫
          vectorProduct R Q.lab S).f n).hom
          (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
            n i j hij
            (((VA.virtualPush PA R hA).f i).hom x ⊗ₜ[R]
              ((VA.virtualPush PB R hB).f j).hom y)) := by
  have h1 : hdf = (show d + e + n = f + n by omega) := rfl
  have h2 : hdij = (by omega : (d + i) + (e + j) = d + e + n) := rfl
  rw [h1, h2]
  subst hF
  rw [comp3_apply]
  exact virtualPush_prodComponent_gen hf PA PB P hA hB hP ext hlab Q hQ S hS hQS φ z hz
    gV hgV_in (fun I₁ I₂ n' i' j' hij' x' y' => hgV_vp I₁ I₂ n' i' j' hij' (by omega) x' y')
    n i j hij x y

theorem virtualPush_prodComponent
    {X₁ X₂ Y : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {d e f : ℤ} (hf : d + e = f)
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (hlab : P.lab = productLabels PA.lab PB.lab)
    (Q : GA.Atlas Y μ f) (hQ : GA.UnitsAt Q.lab R)
    (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom
      z = 0)
    (n i j : ℤ) (hij : i + j = n)
    (hdf : d + e + n = f + n := by omega) (hdij : (d + i) + (e + j) = d + e + n := by omega)
    (x : ((virtualRel PA R hA).obj (fullSupport X₁)).X (d + i))
    (y : ((virtualRel PB R hB).obj (fullSupport X₂)).X (e + j)) :
    ((VA.virtualPush Q R hQ).f n).hom
        ((((virtualRel Q R hQ).obj (fullSupport Y)).XIsoOfEq hdf).hom.hom
          (((prodComponent PA PB P hA hB hP ext Q hQ S hS hQS φ z hz).f (d + e + n)).hom
            (HA.tensorIn ((virtualRel PA R hA).obj (fullSupport X₁))
              ((virtualRel PB R hB).obj (fullSupport X₂)) (d + e + n) (d + i) (e + j)
              hdij (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
            (vectorTransport (inrFinIso PA PB P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl) ≫
          vectorTransport (φ.fin _ _ φ.mem_univ) R ≫
          tensorCycle _ _ z hz ≫
          vectorProduct R Q.lab S).f n).hom
          (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
            n i j hij
            (((VA.virtualPush PA R hA).f i).hom x ⊗ₜ[R]
              ((VA.virtualPush PB R hB).f j).hom y)) :=
  virtualPush_of_eq hf PA PB P hA hB hP ext hlab Q hQ S hS hQS φ z hz
    (eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport))
    (virtualPush_ext_rel_h1 P hP)
    (virtualPush_ext_rel_vp_inst PA PB P hA hB hP ext hlab)
    (prodComponent PA PB P hA hB hP ext Q hQ S hS hQS φ z hz)
    (prodComponent_eq PA PB P hA hB hP ext Q hQ S hS hQS φ z hz)
    n i j hij hdf hdij x y

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
