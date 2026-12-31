import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Tot
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdSigns
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocIdx
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocAlg
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocChainH
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocMor

/-! Pardon, arXiv:1309.2370v6, §7.3: associativity of the product maps of an augmented resolution
cell, up to the sign of the shift of the right factor. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 2000000

/-- The orientation signs of the two bracketings of a triple product: the two composites differ by
the sign of the shift of the right factor. -/
theorem relProdSign_assoc (R : Type) [CommRing R] (a b c A B cy cz : ℤ)
    (mA mB mC q r k12 k23 : ℕ) :
    relProdSign R (a + b) c (mA + mB + k12) mC r (A + B + 1) cz *
        relProdSign R a b mA mB q A cy * (-1 : R) ^ (k12 * (r + mC)) =
      HA.shiftSign R (cz + A) *
        (relProdSign R a (b + c) mA (mB + mC + k23) (q + r + k23) A (cy + cz + 1) *
          relProdSign R b c mB mC r B cz) := by
  unfold relProdSign prodInternalSign FA.AugmentedFlow.prodSignValue
  rw [shiftSign_eq_nop, shiftSign_eq_nop, shiftSign_eq_nop, shiftSign_eq_nop,
    shiftSign_eq_nop, neg_one_pow_eq_nop]
  have key :
      ((a + b + ((mA + mB + k12 : ℕ) : ℤ)) * (c + (mC : ℤ) - (r : ℤ)) +
            ((mA + mB + k12 : ℕ) : ℤ) * c).negOnePow * ((A + B + 1) * cz).negOnePow *
          (((a + (mA : ℤ)) * (b + (mB : ℤ) - (q : ℤ)) + (mA : ℤ) * b).negOnePow *
            (A * cy).negOnePow) * ((k12 * (r + mC) : ℕ) : ℤ).negOnePow =
        (cz + A).negOnePow *
          ((((a + (mA : ℤ)) * (b + c + ((mB + mC + k23 : ℕ) : ℤ) - ((q + r + k23 : ℕ) : ℤ)) +
              (mA : ℤ) * (b + c)).negOnePow * (A * (cy + cz + 1)).negOnePow) *
            (((b + (mB : ℤ)) * (c + (mC : ℤ) - (r : ℤ)) + (mB : ℤ) * c).negOnePow *
              (B * cz).negOnePow)) := by
    simp only [← Int.negOnePow_add]
    rw [Int.negOnePow_eq_iff]
    refine ⟨(k12 : ℤ) * c + (k12 : ℤ) * (mC : ℤ) - A, ?_⟩
    push_cast
    ring
  have h := congrArg (fun z : ℤˣ => (((z : ℤ)) : R)) key
  simp only [Units.val_mul, Int.cast_mul] at h
  exact h

/-- `relProdSign_assoc` with the dimensions given by equations, so that no rewriting takes place
inside types depending on them. -/
theorem relProdSign_assoc' (R : Type) [CommRing R] {dxy dyz V1 Cyz : ℤ} {eT1 eT2 : ℕ}
    {a b c A B cy cz : ℤ} {mA mB mC q r k12 k23 : ℕ}
    (h1 : dxy = a + b) (h2 : eT1 = mA + mB + k12) (h3 : dyz = b + c)
    (h4 : eT2 = mB + mC + k23) (h5 : V1 = A + B + 1) (h6 : Cyz = cy + cz + 1) :
    relProdSign R dxy c eT1 mC r V1 cz * relProdSign R a b mA mB q A cy *
        (-1 : R) ^ (k12 * (r + mC)) =
      HA.shiftSign R (cz + A) *
        (relProdSign R a dyz mA eT2 (q + r + k23) A Cyz * relProdSign R b c mB mC r B cz) := by
  subst h1 h2 h3 h4 h5 h6
  exact relProdSign_assoc R a b c A B cy cz mA mB mC q r k12 k23

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- The two composites of the product steps of every triple are matched.  It is proved from the
matching of the atomic indices; it is a hypothesis here so that the comparison of total maps and
the matching are compiled independently. -/
def AsMatching : Prop :=
  ∀ {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
    (d₄ : FA.ProdDatum T A₁ T₂)
    (sA uA : (Dg c).X.Strata A₁) (hA : sA ≤ uA) (sB uB : (Dg c).X.Strata B) (hB : sB ≤ uB)
    (sC uC : (Dg c).X.Strata C) (hC : sC ≤ uC)
    (I1 J1 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA)) (hIJ1 : I1 ≤ J1)
    (I2 J2 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index B uB)) (hIJ2 : I2 ≤ J2)
    (I3 J3 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index C uC)) (hIJ3 : I3 ≤ J3)
    [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index A₁)]
    [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index B)]
    [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index C)],
    HMatching (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)
      (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)
      (asSigma c d₁ d₂ d₃ d₄ uA uB uC)

theorem totA (hm : AsMatching c) : TotA c := by
  intro T T₁ T₂ A₁ B C d₁ d₂ d₃ d₄ x x' y y' z z' u v w
  unfold tP MFAtlasProdStep.total
  refine prodA_abstract
    (G := fun i : {p : (Dg c).X.Strata T × (Dg c).X.Strata T // p.1 ≤ p.2} =>
      (c.localModel T i.1.1 i.1.2 i.2).relDiag)
    (t := ⟨(_, _), prodStratum_mono (Dg c).X d₂ (prodStratum_mono (Dg c).X d₁ u v) w⟩)
    (t' := ⟨(_, _), prodStratum_mono (Dg c).X d₄ u (prodStratum_mono (Dg c).X d₃ v w)⟩)
    (Subtype.ext (Prod.ext
      (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ x y z)
      (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ x' y' z')))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun I1 I2 I3 => as_finset c d₁ d₂ d₃ d₄ x' y' z' I1 I2 I3)
    (fun I1 J1 I2 J2 I3 J3 hIJ1 hIJ2 hIJ3 => ?_)
  refine (heq_of_eq (congrArg (fun m => (assocIso _ _ _).inv ≫ m)
      (congrArg₂ (fun f g => HA.tensorMap f
          (𝟙 ((c.localModel C z z' w).relDiag.obj I3 J3 hIJ3)) ≫ g)
        ((c.relProdStep d₁ x x' u y y' v).obj_eq (I1, I2) (J1, J2) ⟨hIJ1, hIJ2⟩)
        ((c.relProdStep d₂ _ _ (prodStratum_mono (Dg c).X d₁ u v) z z' w).obj_eq
          (pfin c d₁ x' y' I1 I2, I3) (pfin c d₁ x' y' J1 J2, J3)
          ⟨Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2), hIJ3⟩)))).trans
    (HEq.trans ?_ (heq_of_eq (congrArg
      (fun m => HA.shiftSign R ((z.codim : ℤ) + A₁.vdim) • m)
      (congrArg₂ (fun f g => HA.tensorMap
          (𝟙 ((c.localModel A₁ x x' u).relDiag.obj I1 J1 hIJ1)) f ≫ g)
        ((c.relProdStep d₃ y y' v z z' w).obj_eq (I2, I3) (J2, J3) ⟨hIJ2, hIJ3⟩)
        ((c.relProdStep d₄ x x' u _ _ (prodStratum_mono (Dg c).X d₃ v w)).obj_eq
          (I1, pfin c d₃ y' z' I2 I3) (J1, pfin c d₃ y' z' J2 J3)
          ⟨hIJ1, Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)⟩)))).symm)
  have hk : (⟨FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ x y) z,
        FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ x' y') z',
        prodStratum_mono (Dg c).X d₂ (prodStratum_mono (Dg c).X d₁ u v) w,
        pfin c d₂ (FA.prodStratum (Dg c).X d₁ x' y') z' (pfin c d₁ x' y' I1 I2) I3,
        pfin c d₂ (FA.prodStratum (Dg c).X d₁ x' y') z' (pfin c d₁ x' y' J1 J2) J3,
        Finset.map_subset_map.mpr (VA.productIndex_mono
          (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3)⟩ :
        TermIdx c T) =
      ⟨FA.prodStratum (Dg c).X d₄ x (FA.prodStratum (Dg c).X d₃ y z),
        FA.prodStratum (Dg c).X d₄ x' (FA.prodStratum (Dg c).X d₃ y' z'),
        prodStratum_mono (Dg c).X d₄ u (prodStratum_mono (Dg c).X d₃ v w),
        pfin c d₄ x' (FA.prodStratum (Dg c).X d₃ y' z') I1 (pfin c d₃ y' z' I2 I3),
        pfin c d₄ x' (FA.prodStratum (Dg c).X d₃ y' z') J1 (pfin c d₃ y' z' J2 J3),
        Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1
          (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)))⟩ :=
    TermIdx.ext_heq c _ _
      (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ x y z)
      (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ x' y' z')
      (as_finset c d₁ d₂ d₃ d₄ x' y' z' I1 I2 I3)
      (as_finset c d₁ d₂ d₃ d₄ x' y' z' J1 J2 J3)
  refine assoc_obj_heq
    (fun t : TermIdx c T => (c.localModel T t.S t.Q t.le).relDiag.obj t.I t.J t.sub)
    (fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).relCx)
    (fun t => (c.localModel T t.S t.Q t.le).relIso t.I t.J t.sub)
    _ _ _ _ _ _ _ hk _ _ _ ?_
  letI := ((c.localModel A₁ x x' u).term I1 J1).rel.horiz.indexOrder
  letI := ((c.localModel B y y' v).term I2 J2).rel.horiz.indexOrder
  letI := ((c.localModel C z z' w).term I3 J3).rel.horiz.indexOrder
  refine assoc_chain_heq (K := TermIdx c T)
    (ι4 := fun t => FA.cornerIndex (Dg c) c.subAtlas.index T t.Q)
    (LB4 := fun t => (closedA c.geom T t.le).lab)
    (V4 := fun t => ↥(VA.deform (closedA c.geom T t.le) t.I t.J))
    (U4 := fun t => (VA.supp (closedA c.geom T t.le) t.I t.J (VA.fullSupport _))ᶜ)
    (N4 := fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).rel)
    (act4 := fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).act)
    (col4 := fun t => (c.subAtlas.atlas T t.Q).baseStrata.dim ⟨t.S, t.le⟩ +
      (GA.dimE (closedA c.geom T t.le).lab Finset.univ : ℤ))
    hk
    ((c.relProdStep d₁ x x' u y y' v).term I1 J1 hIJ1 I2 J2 hIJ2)
    ((c.relProdStep d₃ y y' v z z' w).term I2 J2 hIJ2 I3 J3 hIJ3)
    ((c.relProdStep d₂ _ _ (prodStratum_mono (Dg c).X d₁ u v) z z' w).term
      (pfin c d₁ x' y' I1 I2) (pfin c d₁ x' y' J1 J2)
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) I3 J3 hIJ3)
    ((c.relProdStep d₄ x x' u _ _ (prodStratum_mono (Dg c).X d₃ v w)).term I1 J1 hIJ1
      (pfin c d₃ y' z' I2 I3) (pfin c d₃ y' z' J2 J3)
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)))
    (mor_prod_assoc c d₁ d₂ d₃ d₄) (asSigma c d₁ d₂ d₃ d₄ x' y' z')
    (hm d₁ d₂ d₃ d₄ x x' u y y' v z z' w I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)
    _ (fun q r => ?_)
  refine relProdSign_assoc' R ?_ ?_ ?_ ?_ ?_ ?_
  · rw [atlas_dim, atlas_dim, atlas_dim, FA.AugmentedFlow.codim_prodStratum,
      FA.AugmentedFlow.vdim_prod d₁]
    push_cast; ring
  · exact stepData_dim (k12 c d₁ x x' u y y' v I1 J1 hIJ1 I2 J2 hIJ2)
  · rw [atlas_dim, atlas_dim, atlas_dim, FA.AugmentedFlow.codim_prodStratum,
      FA.AugmentedFlow.vdim_prod d₃]
    push_cast; ring
  · exact stepData_dim (k23 c d₃ y y' v z z' w I2 J2 hIJ2 I3 J3 hIJ3)
  · exact FA.AugmentedFlow.vdim_prod d₁
  · rw [FA.AugmentedFlow.codim_prodStratum]
    push_cast; ring

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
