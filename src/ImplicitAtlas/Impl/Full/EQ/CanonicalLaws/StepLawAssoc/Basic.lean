import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.OrAssoc
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Second
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Plug

/-!
# Associativity of the product canonical step (Pardon Def. 6.3.2 and Def. 7.3.2)

`assocData` reassociates the triple product without any new chain index.  `prodAssocPre` is the
associativity of the external product of pair chains with orientation lines; it has no sign.
`prodAssocLaw` is the associativity of the product canonical step, with the Koszul sign
`(-1)^(n1 · (r + dim F3))`.

The signs are not written out in the paper; they are derived here from the Koszul signs of
`extCross` and `lineMul`.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The reassociation data -/

section Data

variable (R : Type) [CommRing R] {K K' A1 A2 A3 X1 X2 X3 : Type} [LinearOrder A1]
  [LinearOrder A2] [LinearOrder A3] [TopologicalSpace X1] [TopologicalSpace X2]
  [TopologicalSpace X3]

/-- The canonical step which reassociates a triple product; it has no new chain index. -/
def assocData (T1 : Set X1) (T2 : Set X2) (T3 : Set X3) (F1 F2 F3 : ObsSpace) (Z : MFSet K)
    (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid) :
    StepData R Z Z' ((A1 ⊕ₗ A2) ⊕ₗ A3) (A1 ⊕ₗ (A2 ⊕ₗ A3)) ((X1 × X2) × X3) (X1 × (X2 × X3))
      (prodSub (prodSub T1 T2) T3) (prodSub T1 (prodSub T2 T3)) ((F1.prod F2).prod F3)
      (F1.prod (F2.prod F3)) Empty where
  φ := ψ
  valid := hψ
  e := (OrderIso.sumLexAssoc A1 A2 A3).toEquiv.toEmbedding
  seed c := c.elim
  g := ⟨fun p => (p.1.1.1, (p.1.1.2, p.1.2)),
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).prod_mk
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk
        (continuous_snd.comp continuous_fst))⟩
  mapsTo x v h := by
    rcases h with h | h
    · rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl ⟨h, Set.mem_univ _⟩
        · exact Or.inr ⟨Set.mem_univ _, Or.inl ⟨h, Set.mem_univ _⟩⟩
      · exact Or.inr ⟨Set.mem_univ _, Or.inr ⟨Set.mem_univ _, h⟩⟩
    · exact absurd (funext fun c => c.elim) h
  obsEquiv :=
    { toFun := fun p => (p.1.1.1, (p.1.1.2, p.1.2))
      invFun := fun q => (((q.1, q.2.1), q.2.2), fun c => c.elim)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Prod.ext rfl (funext fun c => c.elim)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp (continuous_fst.comp continuous_fst)).prod_mk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk
          (continuous_snd.comp continuous_fst))
      continuous_invFun := ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
        (continuous_snd.comp continuous_snd)).prod_mk
          (continuous_pi fun c => c.elim) }

end Data

/-! ### Small tools -/

/-- The relabelling along a monotone embedding has no sign. -/
theorem koszulSign_of_monotone {A C : Type} [LinearOrder A] [LinearOrder C] (e : A ↪ C)
    (he : Monotone e) (k : A →₀ ℕ) : koszulSign e k = 1 := by
  have h0 : koszul e k = 0 := by
    unfold koszul invForm Finsupp.sum
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => ?_
    exact not_lt.2 (he h.1.le) h.2
  unfold koszulSign
  rw [h0, pow_zero]

/-- Two generators with the same member, multiplicities and maps carry the same chain. -/
theorem augGen_member {I : Type} {Y : MFSet I} {A Z : Type} [TopologicalSpace Z] {n : ℕ}
    (g g' : AugmentedGen Y A Z) (hi : g.i = g'.i) (hk : g.k = g'.k)
    (hf : ∀ (u : Y.toFaceIndex.cell g.i) (u' : Y.toFaceIndex.cell g'.i)
      (w : (b : A) → mfSimplex (g.k b)) (w' : (b : A) → mfSimplex (g'.k b)), HEq u u' →
      (∀ b, sval (w b) = sval (w' b)) → g.f (u, w) = g'.f (u', w'))
    (x : OrMod (Y.toFaceIndex.obj g.i).carrier) (x' : OrMod (Y.toFaceIndex.obj g'.i).carrier)
    (hx : HEq x x') : augGen n g x = augGen n g' x' := by
  obtain ⟨i, k, f, c⟩ := g
  obtain ⟨i', k', f', c'⟩ := g'
  dsimp only at hi hk hf x x' hx
  subst hi
  cases eq_of_heq hx
  exact augGen_congr hk (fun u w w' h => hf u u w w' HEq.rfl h) x

/-- Equal morphisms have the same maps of cells. -/
theorem hom_cellMap_heq {I I' : Type} {Y : FaceIndex I} {Y' : FaceIndex I'} {φ ψ : Y.Hom Y'}
    (h : φ = ψ) (i : I) (x : Y.cell i) : HEq (φ.cellMap i x) (ψ.cellMap i x) := by
  subst h
  rfl

/-- Transports of orientations along PL isomorphisms with the same values into equal members. -/
theorem heq_orLift_transport {J : Type} {Z : MFSet J} {M : PLCellsData}
    (hM : Function.Injective M.emb) {j j' : J} (hj : j = j')
    (E : PLEquiv M.emb (Z.toFaceIndex.obj j).emb) (E' : PLEquiv M.emb (Z.toFaceIndex.obj j').emb)
    (h : ∀ x, HEq (E.toEquiv x) (E'.toEquiv x)) (o : OrMod M.carrier) :
    HEq (orLift (transport E hM (obj_emb_injective Z j)) (transport_neg _ _ _) o)
      (orLift (transport E' hM (obj_emb_injective Z j')) (transport_neg _ _ _) o) := by
  subst hj
  have he : E.toEquiv = E'.toEquiv := Equiv.ext fun x => eq_of_heq (h x)
  have : E = E' := by
    obtain ⟨e, _, _⟩ := E
    obtain ⟨e', _, _⟩ := E'
    dsimp only at he
    subst he
    rfl
  subst this
  rfl

/-! ### The triple product on generators -/

section Gen

variable {I1 I2 I3 K12 K23 Ka Kb : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
  {Y3 : MFSet I3} {Z12 : MFSet K12} {Z23 : MFSet K23} {Za : MFSet Ka} {Zb : MFSet Kb}
  {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3]
  [LinearOrder A1] [LinearOrder A2] [LinearOrder A3]

/-- The reassociation of the deformation spaces. -/
def assocMap (X1 X2 X3 : Type) [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X3] : C((X1 × X2) × X3, X1 × (X2 × X3)) :=
  ⟨fun p => (p.1.1, (p.1.2, p.2)),
    (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩

/-- The reassociation of the chain index sets. -/
def assocEmb (A1 A2 A3 : Type) [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] :
    (A1 ⊕ₗ A2) ⊕ₗ A3 ↪ A1 ⊕ₗ (A2 ⊕ₗ A3) :=
  (OrderIso.sumLexAssoc A1 A2 A3).toEquiv.toEmbedding

omit [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] in
theorem embDomain_extK [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] (k1 : A1 →₀ ℕ)
    (k2 : A2 →₀ ℕ) (k3 : A3 →₀ ℕ) :
    Finsupp.embDomain (assocEmb A1 A2 A3) (extK (extK k1 k2) k3) = extK k1 (extK k2 k3) := by
  ext c
  obtain ⟨d, rfl⟩ := (OrderIso.sumLexAssoc A1 A2 A3).surjective c
  change Finsupp.embDomain (assocEmb A1 A2 A3) _ (assocEmb A1 A2 A3 d) = _
  rw [Finsupp.embDomain_apply]
  obtain ⟨d, rfl⟩ := toLex.surjective d
  rcases d with d | _
  · obtain ⟨d, rfl⟩ := toLex.surjective d
    rcases d with d | d <;> rfl
  · rfl

variable (μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex) (h12 : μ12.Valid)
  (ν : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Za.toFaceIndex) (hν : ν.Valid)
  (μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex) (h23 : μ23.Valid)
  (ν' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Zb.toFaceIndex) (hν' : ν'.Valid)
  (α : Za.toFaceIndex.Hom Zb.toFaceIndex) (hα : α.Valid)

omit [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] in
/-- The Koszul signs of the two bracketings agree. -/
theorem extSign_assoc (g1 : AugmentedGen Y1 A1 X1) (g2 : AugmentedGen Y2 A2 X2)
    (g3 : AugmentedGen Y3 A3 X3) :
    extSign g1 g2 * extSign (extG μ12 h12 g1 g2) g3 =
      extSign g2 g3 * extSign g1 (extG μ23 h23 g2 g3) := by
  unfold extSign
  change (-1 : ℤ) ^ (g1.k.sum (fun _ n => n) * (Y2.toFaceIndex.obj g2.i).topDim) *
      (-1) ^ ((extK g1.k g2.k).sum (fun _ n => n) * (Y3.toFaceIndex.obj g3.i).topDim) =
    (-1) ^ (g2.k.sum (fun _ n => n) * (Y3.toFaceIndex.obj g3.i).topDim) *
      (-1) ^ (g1.k.sum (fun _ n => n) * (Z23.toFaceIndex.obj (μ23.toFun (g2.i, g3.i))).topDim)
  rw [total_extK, topDim_ext μ23 h23, ← pow_add, ← pow_add]
  congr 1
  ring

/-- The orientations of the two bracketings correspond. -/
theorem assoc_or
    (hc : α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (i1 : I1) (i2 : I2) (i3 : I3) (x1 : OrMod (Y1.toFaceIndex.obj i1).carrier)
    (x2 : OrMod (Y2.toFaceIndex.obj i2).carrier) (x3 : OrMod (Y3.toFaceIndex.obj i3).carrier) :
    HEq (pushOr α hα (ν.toFun (μ12.toFun (i1, i2), i3))
        (extOr ν hν (μ12.toFun (i1, i2)) i3 (extOr μ12 h12 i1 i2 (x1 ⊗ₜ x2) ⊗ₜ x3)))
      (extOr ν' hν' i1 (μ23.toFun (i2, i3))
        (x1 ⊗ₜ extOr μ23 h23 i2 i3 (x2 ⊗ₜ x3))) := by
  let M1 := Y1.toFaceIndex.obj i1
  let M2 := Y2.toFaceIndex.obj i2
  let M3 := Y3.toFaceIndex.obj i3
  have h1 : M1.IsPLCells := Y1.valid.1 i1
  have h2 : M2.IsPLCells := Y2.valid.1 i2
  have h3 : M3.IsPLCells := Y3.valid.1 i3
  have h12c : (M1.prod M2).IsPLCells :=
    ImplicitAtlas.Full.EQ.MFCylHomotopy.isPLCells_prod_mf Y1 Y2 i1 i2
  have h23c : (M2.prod M3).IsPLCells :=
    ImplicitAtlas.Full.EQ.MFCylHomotopy.isPLCells_prod_mf Y2 Y3 i2 i3
  have hM12 : Function.Injective (M1.prod M2).emb := prod_emb_injective h1.1 h2.1
  have hM23 : Function.Injective (M2.prod M3).emb := prod_emb_injective h2.1 h3.1
  have hL : Function.Injective ((M1.prod M2).prod M3).emb := prod_emb_injective hM12 h3.1
  have hRr : Function.Injective (M1.prod (M2.prod M3)).emb := prod_emb_injective h1.1 hM23
  set E12 := extEquiv μ12 h12 i1 i2 with hE12
  set E23 := extEquiv μ23 h23 i2 i3 with hE23
  set Eν := extEquiv ν hν (μ12.toFun (i1, i2)) i3 with hEν
  set Eν' := extEquiv ν' hν' i1 (μ23.toFun (i2, i3)) with hEν'
  set Eα := cellEquiv α hα (ν.toFun (μ12.toFun (i1, i2), i3)) with hEα
  set R1 := cellEquiv (FaceIndex.Hom.id Y1.toFaceIndex) (valid_id Y1) i1 with hR1
  set R3 := cellEquiv (FaceIndex.Hom.id Y3.toFaceIndex) (valid_id Y3) i3 with hR3
  set y := prodOr M1 M2 (x1 ⊗ₜ x2) with hy
  set z := prodOr M2 M3 (x2 ⊗ₜ x3) with hz
  set Λ := prodOr (M1.prod M2) M3 (y ⊗ₜ x3) with hΛ
  have hZ12 : Function.Injective (Z12.toFaceIndex.obj (μ12.toFun (i1, i2))).emb :=
    obj_emb_injective Z12 _
  have hZ23 : Function.Injective (Z23.toFaceIndex.obj (μ23.toFun (i2, i3))).emb :=
    obj_emb_injective Z23 _
  have hid3 : orLift (transport R3 h3.1 h3.1) (transport_neg _ _ _) x3 = x3 :=
    LinearMap.congr_fun (pushOr_id (Y := Y3) i3) x3
  have hid1 : orLift (transport R1 h1.1 h1.1) (transport_neg _ _ _) x1 = x1 :=
    LinearMap.congr_fun (pushOr_id (Y := Y1) i1) x1
  have hA : prodOr (Z12.toFaceIndex.obj (μ12.toFun (i1, i2))) M3
        (orLift (transport E12 hM12 hZ12) (transport_neg _ _ _) y ⊗ₜ x3) =
      orLift (transport (prodEquiv E12 R3) hL (prod_emb_injective hZ12 h3.1))
        (transport_neg _ _ _) Λ := by
    have := LinearMap.congr_fun (prodOr_transport E12 R3 hM12 h3.1 hZ12 h3.1) (y ⊗ₜ x3)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hid3] at this
    exact this.symm
  have hB : prodOr M1 (Z23.toFaceIndex.obj (μ23.toFun (i2, i3)))
        (x1 ⊗ₜ orLift (transport E23 hM23 hZ23) (transport_neg _ _ _) z) =
      orLift (transport (prodEquiv R1 E23) hRr (prod_emb_injective h1.1 hZ23))
        (transport_neg _ _ _) (prodOr M1 (M2.prod M3) (x1 ⊗ₜ z)) := by
    have := LinearMap.congr_fun (prodOr_transport R1 E23 h1.1 hM23 h1.1 hZ23) (x1 ⊗ₜ z)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hid1] at this
    exact this.symm
  have hC : orLift (transport (assocPL h1 h2 h3) hL hRr) (transport_neg _ _ _) Λ =
      prodOr M1 (M2.prod M3) (x1 ⊗ₜ z) :=
    prodOr_assoc h1 h2 h3 h12c h23c x1 x2 x3
  set FL := plTrans (plTrans (prodEquiv E12 R3) Eν) Eα with hFL
  set FR := plTrans (plTrans (assocPL h1 h2 h3) (prodEquiv R1 E23)) Eν' with hFR
  have eL : pushOr α hα (ν.toFun (μ12.toFun (i1, i2), i3))
        (extOr ν hν (μ12.toFun (i1, i2)) i3 (extOr μ12 h12 i1 i2 (x1 ⊗ₜ x2) ⊗ₜ x3)) =
      orLift (transport FL hL (obj_emb_injective Zb _)) (transport_neg _ _ _) Λ := by
    have e12 : extOr μ12 h12 i1 i2 (x1 ⊗ₜ x2) =
        orLift (transport E12 hM12 hZ12) (transport_neg _ _ _) y := rfl
    have eν : ∀ w, extOr ν hν (μ12.toFun (i1, i2)) i3 w =
        orLift (transport Eν (prod_emb_injective hZ12 h3.1) (obj_emb_injective Za _))
          (transport_neg _ _ _) (prodOr (Z12.toFaceIndex.obj (μ12.toFun (i1, i2))) M3 w) :=
      fun _ => rfl
    have eα : ∀ w, pushOr α hα (ν.toFun (μ12.toFun (i1, i2), i3)) w =
        orLift (transport Eα (obj_emb_injective Za _) (obj_emb_injective Zb _))
          (transport_neg _ _ _) w := fun _ => rfl
    rw [e12, eν, hA, eα, hFL,
      orLift_transport_trans (plTrans (prodEquiv E12 R3) Eν) Eα hL (obj_emb_injective Za _)
        (obj_emb_injective Zb _),
      orLift_transport_trans (prodEquiv E12 R3) Eν hL (prod_emb_injective hZ12 h3.1)
        (obj_emb_injective Za _)]
    rfl
  have eR : extOr ν' hν' i1 (μ23.toFun (i2, i3)) (x1 ⊗ₜ extOr μ23 h23 i2 i3 (x2 ⊗ₜ x3)) =
      orLift (transport FR hL (obj_emb_injective Zb _)) (transport_neg _ _ _) Λ := by
    have e23 : extOr μ23 h23 i2 i3 (x2 ⊗ₜ x3) =
        orLift (transport E23 hM23 hZ23) (transport_neg _ _ _) z := rfl
    have eν' : ∀ w, extOr ν' hν' i1 (μ23.toFun (i2, i3)) w =
        orLift (transport Eν' (prod_emb_injective h1.1 hZ23) (obj_emb_injective Zb _))
          (transport_neg _ _ _) (prodOr M1 (Z23.toFaceIndex.obj (μ23.toFun (i2, i3))) w) :=
      fun _ => rfl
    rw [e23, eν', hB, ← hC, hFR,
      orLift_transport_trans (plTrans (assocPL h1 h2 h3) (prodEquiv R1 E23)) Eν' hL
        (prod_emb_injective h1.1 hZ23) (obj_emb_injective Zb _),
      orLift_transport_trans (assocPL h1 h2 h3) (prodEquiv R1 E23) hL hRr
        (prod_emb_injective h1.1 hZ23)]
    rfl
  rw [eL, eR]
  refine heq_orLift_transport hL ?_ FL FR (fun x => ?_) Λ
  · exact congrFun (congrArg FaceIndex.Hom.toFun hc) ((i1, i2), i3)
  · exact hom_cellMap_heq hc ((i1, i2), i3) x

include hα in
/-- Associativity of the external product on generators. -/
theorem assoc_gen
    (hc : α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (p q r n : ℕ) (g1 : AugmentedGen Y1 A1 X1) (x1 : AugmentedOr Y1 A1 X1 g1)
    (hp : AugmentedGen.degree Y1 A1 g1 = p) (g2 : AugmentedGen Y2 A2 X2)
    (x2 : AugmentedOr Y2 A2 X2 g2) (hq : AugmentedGen.degree Y2 A2 g2 = q)
    (g3 : AugmentedGen Y3 A3 X3) (x3 : AugmentedOr Y3 A3 X3 g3)
    (hr : AugmentedGen.degree Y3 A3 g3 = r) :
    augmentedPush Za Zb (A1 ⊕ₗ (A2 ⊕ₗ A3)) ((X1 × X2) × X3) (X1 × (X2 × X3)) α
        (assocMap X1 X2 X3) n (relabel (assocEmb A1 A2 A3) n
          (extCross ν hν (p + q) r n
            (extCross μ12 h12 p q (p + q) (augGen p g1 x1) (augGen q g2 x2)) (augGen r g3 x3))) =
      extCross ν' hν' p (q + r) n (augGen p g1 x1)
        (extCross μ23 h23 q r (q + r) (augGen q g2 x2) (augGen r g3 x3)) := by
  have d12 : AugmentedGen.degree Z12 (A1 ⊕ₗ A2) (extG μ12 h12 g1 g2) = p + q := by
    rw [degree_extG, hp, hq]
  have d23 : AugmentedGen.degree Z23 (A2 ⊕ₗ A3) (extG μ23 h23 g2 g3) = q + r := by
    rw [degree_extG, hq, hr]
  rw [extCross_augGen μ12 h12 p q (p + q) g1 hp x1 g2 hq x2, extGen_apply, map_smul,
    LinearMap.smul_apply,
    extCross_augGen ν hν (p + q) r n (extG μ12 h12 g1 g2) d12 _ g3 hr x3, extGen_apply,
    map_smul, map_smul, map_smul, map_smul, relabel_augGen,
    koszulSign_of_monotone (assocEmb A1 A2 A3) (OrderIso.sumLexAssoc A1 A2 A3).monotone,
    one_smul, augmentedPush_augGen α hα (assocMap X1 X2 X3),
    extCross_augGen μ23 h23 q r (q + r) g2 hq x2 g3 hr x3, extGen_apply, map_smul,
    extCross_augGen ν' hν' p (q + r) n g1 hp x1 (extG μ23 h23 g2 g3) d23, extGen_apply,
    smul_smul, smul_smul, extSign_assoc μ12 h12 μ23 h23]
  refine congrArg (fun t => (extSign g2 g3 * extSign g1 (extG μ23 h23 g2 g3)) • t) ?_
  refine augGen_member _ _ (congrFun (congrArg FaceIndex.Hom.toFun hc) ((g1.i, g2.i), g3.i))
    (embDomain_extK g1.k g2.k g3.k) ?_ _ _
    (assoc_or μ12 h12 ν hν μ23 h23 ν' hν' α hα hc g1.i g2.i g3.i x1 x2 x3)
  intro u u' w w' hu hw
  set y := (ν.cellMap (μ12.toFun (g1.i, g2.i), g3.i)).symm
    ((α.cellMap (ν.toFun (μ12.toFun (g1.i, g2.i), g3.i))).symm u) with hy
  set z12 := (μ12.cellMap (g1.i, g2.i)).symm y.1 with hz12
  have hL : (α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex)))).cellMap
      ((g1.i, g2.i), g3.i) (z12, y.2) = u := by
    change α.cellMap _ (ν.cellMap _ (μ12.cellMap (g1.i, g2.i) z12, y.2)) = u
    rw [show μ12.cellMap (g1.i, g2.i) z12 = y.1 from Equiv.apply_symm_apply _ _]
    change α.cellMap _ (ν.cellMap _ y) = u
    rw [hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hR : (((ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
      (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex)).cellMap
        ((g1.i, g2.i), g3.i) (z12, y.2)) = u' :=
    eq_of_heq (((hom_cellMap_heq hc ((g1.i, g2.i), g3.i) (z12, y.2)).symm.trans
      (heq_of_eq hL)).trans hu)
  have hR' : ν'.cellMap (g1.i, μ23.toFun (g2.i, g3.i))
      (z12.1, μ23.cellMap (g2.i, g3.i) (z12.2, y.2)) = u' := hR
  have hsymm : (ν'.cellMap (g1.i, μ23.toFun (g2.i, g3.i))).symm u' =
      (z12.1, μ23.cellMap (g2.i, g3.i) (z12.2, y.2)) := by
    rw [← hR', Equiv.symm_apply_apply]
  have e1 : ((ν'.cellMap (g1.i, μ23.toFun (g2.i, g3.i))).symm u').1 = z12.1 := by
    rw [hsymm]
  have e2 : (μ23.cellMap (g2.i, g3.i)).symm
      ((ν'.cellMap (g1.i, μ23.toFun (g2.i, g3.i))).symm u').2 = (z12.2, y.2) := by
    rw [hsymm]
    exact Equiv.symm_apply_apply _ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine congrArg g1.f (Prod.ext e1.symm (funext fun a => sval_injective ?_))
    exact (sval_cast _ _).trans (hw (toLex (Sum.inl a)))
  · refine congrArg g2.f (Prod.ext (congrArg Prod.fst e2).symm
      (funext fun b => sval_injective ?_))
    exact (sval_cast _ _).trans (hw (toLex (Sum.inr (toLex (Sum.inl b)))))
  · refine congrArg g3.f (Prod.ext (congrArg Prod.snd e2).symm
      (funext fun c => sval_injective ?_))
    exact (sval_cast _ _).trans (hw (toLex (Sum.inr (toLex (Sum.inr c)))))

include hα in
/-- Associativity of the external product of augmented chains. -/
theorem assoc_chain
    (hc : α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (p q r n : ℕ) (a : augmentedChain Y1 A1 X1 p) (b : augmentedChain Y2 A2 X2 q)
    (c : augmentedChain Y3 A3 X3 r) :
    augmentedPush Za Zb (A1 ⊕ₗ (A2 ⊕ₗ A3)) ((X1 × X2) × X3) (X1 × (X2 × X3)) α
        (assocMap X1 X2 X3) n (relabel (assocEmb A1 A2 A3) n
          (extCross ν hν (p + q) r n (extCross μ12 h12 p q (p + q) a b) c)) =
      extCross ν' hν' p (q + r) n a (extCross μ23 h23 q r (q + r) b c) := by
  have key : ∀ (g3 : AugmentedGen Y3 A3 X3) (x3 : AugmentedOr Y3 A3 X3 g3),
      AugmentedGen.degree Y3 A3 g3 = r →
      (extCross μ12 h12 p q (p + q)).compr₂
          (((augmentedPush Za Zb (A1 ⊕ₗ (A2 ⊕ₗ A3)) ((X1 × X2) × X3) (X1 × (X2 × X3)) α
            (assocMap X1 X2 X3) n).comp (relabel (assocEmb A1 A2 A3) n)).comp
              ((extCross ν hν (p + q) r n).flip (augGen r g3 x3))) =
        (extCross ν' hν' p (q + r) n).compl₂
          ((extCross μ23 h23 q r (q + r)).flip (augGen r g3 x3)) := by
    intro g3 x3 hr
    refine augChain_bilinear_ext _ _ fun g1 x1 hp g2 x2 hq => ?_
    exact assoc_gen μ12 h12 ν hν μ23 h23 ν' hν' α hα hc p q r n g1 x1 hp g2 x2 hq g3 x3 hr
  have lin : (((augmentedPush Za Zb (A1 ⊕ₗ (A2 ⊕ₗ A3)) ((X1 × X2) × X3) (X1 × (X2 × X3)) α
        (assocMap X1 X2 X3) n).comp (relabel (assocEmb A1 A2 A3) n)).comp
          (extCross ν hν (p + q) r n (extCross μ12 h12 p q (p + q) a b))) =
      (extCross ν' hν' p (q + r) n a).comp (extCross μ23 h23 q r (q + r) b) :=
    augChain_hom_ext _ _ fun g3 x3 hr => LinearMap.congr_fun₂ (key g3 x3 hr) a b
  exact LinearMap.congr_fun lin c

end Gen

/-! ### Reduction to pure tensors -/

section Pure

variable {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A W : Type} [TopologicalSpace W]
  {T : Set W} {n : ℕ} {F : ObsSpace} {M : Type} [AddCommGroup M] [Module R M]

/-- A map out of `PairChain ⊗ Line` is determined on the classes of chains with coefficient one. -/
theorem pairLine_ext (f g : PairChain R Y A W T n ⊗[R] Line R F →ₗ[R] M)
    (h : ∀ (a : augmentedChain Y A W n) (l : Line R F),
      f ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l) =
        g ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l)) : f = g := by
  refine TensorProduct.ext' fun c l => ?_
  have : f.comp ((TensorProduct.mk R _ _).flip l) = g.comp ((TensorProduct.mk R _ _).flip l) :=
    ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.pairChain_ext R _ _ fun a => h a l
  exact LinearMap.congr_fun this c

end Pure

section Pure3

variable {R : Type} [CommRing R] {I1 I2 I3 : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
  {A1 A2 A3 W1 W2 W3 : Type} [TopologicalSpace W1] [TopologicalSpace W2] [TopologicalSpace W3]
  {S1 : Set W1} {S2 : Set W2} {S3 : Set W3} {n1 n2 n3 : ℕ} {F1 F2 F3 : ObsSpace} {M : Type}
  [AddCommGroup M] [Module R M]

/-- A map out of a triple product is determined on the classes of chains with coefficient one. -/
theorem triple_ext
    (f g : ((PairChain R Y1 A1 W1 S1 n1 ⊗[R] Line R F1) ⊗[R]
        (PairChain R Y2 A2 W2 S2 n2 ⊗[R] Line R F2)) ⊗[R]
          (PairChain R Y3 A3 W3 S3 n3 ⊗[R] Line R F3) →ₗ[R] M)
    (h : ∀ (a : augmentedChain Y1 A1 W1 n1) (l1 : Line R F1) (b : augmentedChain Y2 A2 W2 n2)
      (l2 : Line R F2) (c : augmentedChain Y3 A3 W3 n3) (l3 : Line R F3),
      f ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) =
        g ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3))) : f = g := by
  let u1 : augmentedChain Y1 A1 W1 n1 → PairChain R Y1 A1 W1 S1 n1 :=
    fun a => (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk a
  let u2 : augmentedChain Y2 A2 W2 n2 → PairChain R Y2 A2 W2 S2 n2 :=
    fun b => (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk b
  have k3 : ∀ a l1 b l2 (t3 : PairChain R Y3 A3 W3 S3 n3 ⊗[R] Line R F3),
      f (((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] (u2 b ⊗ₜ[R] l2)) ⊗ₜ[R] t3) =
        g (((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] (u2 b ⊗ₜ[R] l2)) ⊗ₜ[R] t3) := by
    intro a l1 b l2 t3
    have e := pairLine_ext
      (f ∘ₗ TensorProduct.mk R _ _ ((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] (u2 b ⊗ₜ[R] l2)))
      (g ∘ₗ TensorProduct.mk R _ _ ((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] (u2 b ⊗ₜ[R] l2)))
      (fun c l3 => h a l1 b l2 c l3)
    exact LinearMap.congr_fun e t3
  have k2 : ∀ a l1 (t2 : PairChain R Y2 A2 W2 S2 n2 ⊗[R] Line R F2)
      (t3 : PairChain R Y3 A3 W3 S3 n3 ⊗[R] Line R F3),
      f (((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] t2) ⊗ₜ[R] t3) =
        g (((u1 a ⊗ₜ[R] l1) ⊗ₜ[R] t2) ⊗ₜ[R] t3) := by
    intro a l1 t2 t3
    have e := pairLine_ext
      (f ∘ₗ (TensorProduct.mk R _ _).flip t3 ∘ₗ TensorProduct.mk R _ _ (u1 a ⊗ₜ[R] l1))
      (g ∘ₗ (TensorProduct.mk R _ _).flip t3 ∘ₗ TensorProduct.mk R _ _ (u1 a ⊗ₜ[R] l1))
      (fun b l2 => k3 a l1 b l2 t3)
    exact LinearMap.congr_fun e t2
  refine TensorProduct.ext_threefold fun t1 t2 t3 => ?_
  have e := pairLine_ext
    (f ∘ₗ (TensorProduct.mk R _ _).flip t3 ∘ₗ (TensorProduct.mk R _ _).flip t2)
    (g ∘ₗ (TensorProduct.mk R _ _).flip t3 ∘ₗ (TensorProduct.mk R _ _).flip t2)
    (fun a l1 => k2 a l1 t2 t3)
  exact LinearMap.congr_fun e t1

end Pure3

/-! ### Associativity of the product before the crossings -/

private theorem pairCast_one {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A W : Type}
    [TopologicalSpace W] {T : Set W} {n m : ℕ} (h : n = m) (s : R)
    (f : ∀ k, augmentedChain Y A W k) :
    pairCast R (Y := Y) (A := A) (T := T) h (s ⊗ₜ[ℤ] Submodule.Quotient.mk (f n)) =
      s ⊗ₜ[ℤ] Submodule.Quotient.mk (f m) := by
  subst h
  rfl

theorem prodAssocPre (R : Type) [CommRing R] {I1 I2 I3 K12 K23 Ka Kb : Type} {Y1 : MFSet I1}
    {Y2 : MFSet I2} {Y3 : MFSet I3} {Z12 : MFSet K12} {Z23 : MFSet K23} {Za : MFSet Ka}
    {Zb : MFSet Kb} {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X3] [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] (T1 : Set X1)
    (T2 : Set X2) (T3 : Set X3) (F1 F2 F3 : ObsSpace)
    (μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex) (h12 : μ12.Valid)
    (ν : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Za.toFaceIndex) (hν : ν.Valid)
    (μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex) (h23 : μ23.Valid)
    (ν' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Zb.toFaceIndex) (hν' : ν'.Valid)
    (α : Za.toFaceIndex.Hom Zb.toFaceIndex) (hα : α.Valid)
    (hc : α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (p q r : ℕ) (en : Fin 0 ≃ Empty) (h : p + (q + r) = p + q + r +
        (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).degree) :
    (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).canonical en
          (p + q + r) ∘ₗ
        prodPre R ν hν (prodSub T1 T2) T3 (p + q) r (F1.prod F2) F3 ∘ₗ
          TensorProduct.map (prodPre R μ12 h12 T1 T2 p q F1 F2) LinearMap.id =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        prodPre R ν' hν' T1 (prodSub T2 T3) p (q + r) F1 (F2.prod F3) ∘ₗ
          TensorProduct.map LinearMap.id (prodPre R μ23 h23 T2 T3 q r F2 F3) ∘ₗ
            (TensorProduct.assoc R _ _ _).toLinearMap := by
  set κ := assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα with hκ
  have hdeg : κ.degree = 0 := by
    unfold StepData.degree
    exact Fintype.sum_empty _
  have h0 : p + q + r = p + q + r + κ.degree := by rw [hdeg, Nat.add_zero]
  rw [κ.canonical_nil en (p + q + r) h0]
  set L := (TensorProduct.map ((pairCast R h0).toLinearMap ∘ₗ κ.pushRelabel (p + q + r))
        (lineCast R ((F1.prod F2).prod F3) (F1.prod (F2.prod F3)) κ.baseObs)) ∘ₗ
      prodPre R ν hν (prodSub T1 T2) T3 (p + q) r (F1.prod F2) F3 ∘ₗ
        TensorProduct.map (prodPre R μ12 h12 T1 T2 p q F1 F2) LinearMap.id with hLd
  set M := TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
      prodPre R ν' hν' T1 (prodSub T2 T3) p (q + r) F1 (F2.prod F3) ∘ₗ
        TensorProduct.map LinearMap.id (prodPre R μ23 h23 T2 T3 q r F2 F3) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap with hMd
  change L = M
  have hω : ∀ (x : F1.V) (a : F2.V) (b : F3.V),
      κ.baseObs.symm (x, (a, b)) = ((x, a), b) :=
    fun x a b => (ContinuousLinearEquiv.symm_apply_eq _).2 rfl
  have hline : ∀ (l1 : Line R F1) (l2 : Line R F2) (l3 : Line R F3),
      lineCast R ((F1.prod F2).prod F3) (F1.prod (F2.prod F3)) κ.baseObs
          (lineMul R (F1.prod F2) F3 (lineMul R F1 F2 l1 l2) l3) =
        lineMul R F1 (F2.prod F3) l1 (lineMul R F2 F3 l2 l3) := by
    intro l1 l2 l3
    rw [← lineMul_assoc R F1 F2 F3 κ.baseObs.symm hω l1 l2 l3]
    have := LinearMap.congr_fun
      (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.lineCast_trans (R := R)
        (F1.prod (F2.prod F3)) ((F1.prod F2).prod F3) (F1.prod (F2.prod F3))
        κ.baseObs.symm κ.baseObs)
      (lineMul R F1 (F2.prod F3) l1 (lineMul R F2 F3 l2 l3))
    rw [LinearMap.comp_apply] at this
    have hid : κ.baseObs.symm.trans κ.baseObs = ContinuousLinearEquiv.refl ℝ _ :=
      ContinuousLinearEquiv.ext (funext fun v => κ.baseObs.apply_symm_apply v)
    rw [this, hid, lineCast_refl, LinearMap.id_apply]
  have hpure : ∀ (a : augmentedChain Y1 A1 X1 p) (l1 : Line R F1)
      (b : augmentedChain Y2 A2 X2 q) (l2 : Line R F2) (c : augmentedChain Y3 A3 X3 r)
      (l3 : Line R F3),
      L ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) =
        M ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) := by
    intro a l1 b l2 c l3
    have eL : prodPre R ν hν (prodSub T1 T2) T3 (p + q) r (F1.prod F2) F3
        (prodPre R μ12 h12 T1 T2 p q F1 F2
          (((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) =
        ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν hν (p + q) r (p + q + r)
            (extCross μ12 h12 p q (p + q) a b) c)) ⊗ₜ[R]
          lineMul R (F1.prod F2) F3 (lineMul R F1 F2 l1 l2) l3 := by
      rw [prodPre_tmul R μ12 h12, extPair_tmul R μ12 h12, prodPre_tmul R ν hν,
        extPair_tmul R ν hν]
      simp only [mul_one]
    have eR : prodPre R ν' hν' T1 (prodSub T2 T3) p (q + r) F1 (F2.prod F3)
        (((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          prodPre R μ23 h23 T2 T3 q r F2 F3
            (((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2) ⊗ₜ[R]
              ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3))) =
        ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν' hν' p (q + r) (p + (q + r)) a
            (extCross μ23 h23 q r (q + r) b c))) ⊗ₜ[R]
          lineMul R F1 (F2.prod F3) l1 (lineMul R F2 F3 l2 l3) := by
      rw [prodPre_tmul R μ23 h23, extPair_tmul R μ23 h23, prodPre_tmul R ν' hν',
        extPair_tmul R ν' hν']
      simp only [mul_one]
    have hpush : κ.pushRelabel (p + q + r)
        ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν hν (p + q) r (p + q + r)
          (extCross μ12 h12 p q (p + q) a b) c)) =
        (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν' hν' p (q + r) (p + q + r) a
          (extCross μ23 h23 q r (q + r) b c)) := by
      rw [← assoc_chain μ12 h12 ν hν μ23 h23 ν' hν' α hα hc p q r (p + q + r) a b c]
      rfl
    have eL' : L ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) =
        pairCast R h0 (κ.pushRelabel (p + q + r)
          ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν hν (p + q) r (p + q + r)
            (extCross μ12 h12 p q (p + q) a b) c))) ⊗ₜ[R]
          lineCast R ((F1.prod F2).prod F3) (F1.prod (F2.prod F3)) κ.baseObs
            (lineMul R (F1.prod F2) F3 (lineMul R F1 F2 l1 l2) l3) := by
      rw [hLd, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, eL, TensorProduct.map_tmul, LinearMap.comp_apply]
      rfl
    have eR' : M ((((1 ⊗ₜ[ℤ] Submodule.Quotient.mk a) ⊗ₜ[R] l1) ⊗ₜ[R]
          ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk b) ⊗ₜ[R] l2)) ⊗ₜ[R]
            ((1 ⊗ₜ[ℤ] Submodule.Quotient.mk c) ⊗ₜ[R] l3)) =
        pairCast R h ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross ν' hν' p (q + r)
            (p + (q + r)) a (extCross μ23 h23 q r (q + r) b c))) ⊗ₜ[R]
          lineMul R F1 (F2.prod F3) l1 (lineMul R F2 F3 l2 l3) := by
      rw [hMd, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, eR, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe]
    rw [eL', eR', hline, hpush,
      pairCast_one h0 (1 : R) (fun k => extCross ν' hν' p (q + r) k a
        (extCross μ23 h23 q r (q + r) b c)),
      pairCast_one h (1 : R) (fun k => extCross ν' hν' p (q + r) k a
        (extCross μ23 h23 q r (q + r) b c))]
  exact triple_ext (R := R) (Y1 := Y1) (Y2 := Y2) (Y3 := Y3) (A1 := A1) (A2 := A2) (A3 := A3)
    (W1 := X1) (W2 := X2) (W3 := X3) (S1 := T1) (S2 := T2) (S3 := T3) (n1 := p) (n2 := q)
    (n3 := r) (F1 := F1) (F2 := F2) (F3 := F3)
    (M := PairChain R Zb (A1 ⊕ₗ (A2 ⊕ₗ A3)) (X1 × (X2 × X3)) (prodSub T1 (prodSub T2 T3))
      (p + q + r + κ.degree) ⊗[R] Line R (F1.prod (F2.prod F3))) L M hpure

/-! ### Associativity of the product of canonical steps -/

private theorem castP_heq {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A W : Type}
    [TopologicalSpace W] {T : Set W} {V : Type} [AddCommGroup V] [Module R V] {a b : ℕ}
    (h : a = b) (y : PairChain R Y A W T a ⊗[R] V) :
    HEq (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id y) y := by
  subst h
  exact heq_of_eq (LinearMap.congr_fun TensorProduct.map_id y)

private theorem canonical_heq (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    {T : Set X} {T' : Set X'} {F F' : ObsSpace} {N : Type} [Fintype N]
    (κ : StepData R Y Y' A A' X X' T T' F F' N) {k : ℕ} (en : Fin k ≃ N) {m m' : ℕ} (h : m = m')
    {x : PairChain R Y A X T m ⊗[R] Line R F} {x' : PairChain R Y A X T m' ⊗[R] Line R F}
    (hx : HEq x x') : HEq (κ.canonical en m x) (κ.canonical en m' x') := by
  subst h
  rw [eq_of_heq hx]

theorem prodAssocLaw (R : Type) [CommRing R]
    {I1 I2 I3 K12 K23 Ka Kb J12 J23 K' K'' J : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
    {Y3 : MFSet I3} {Z12 : MFSet K12} {Z23 : MFSet K23} {Za : MFSet Ka} {Zb : MFSet Kb}
    {W12 : MFSet J12} {W23 : MFSet J23} {Z' : MFSet K'} {Z'' : MFSet K''} {W : MFSet J}
    {A1 A2 A3 B12 B23 B X1 X2 X3 V12 V23 V : Type} [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X3] [TopologicalSpace V12] [TopologicalSpace V23] [TopologicalSpace V]
    [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] [LinearOrder B12] [LinearOrder B23]
    [LinearOrder B] (T1 : Set X1) (T2 : Set X2) (T3 : Set X3) {U12 : Set V12} {U23 : Set V23}
    {U : Set V} (F1 F2 F3 : ObsSpace) {G12 G23 G : ObsSpace} {N12 N23 N3 N1 : Type}
    [Fintype N12] [Fintype N23] [Fintype N3] [Fintype N1]
    (μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex) (h12 : μ12.Valid)
    (κ12 : StepData R Z12 W12 (A1 ⊕ₗ A2) B12 (X1 × X2) V12 (prodSub T1 T2) U12 (F1.prod F2)
      G12 N12)
    (ν : (W12.toFaceIndex.prod Y3.toFaceIndex).Hom Z'.toFaceIndex) (hν : ν.Valid)
    (κ3 : StepData R Z' W (B12 ⊕ₗ A3) B (V12 × X3) V (prodSub U12 T3) U (G12.prod F3) G N3)
    (μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex) (h23 : μ23.Valid)
    (κ23 : StepData R Z23 W23 (A2 ⊕ₗ A3) B23 (X2 × X3) V23 (prodSub T2 T3) U23 (F2.prod F3)
      G23 N23)
    (ν' : (Y1.toFaceIndex.prod W23.toFaceIndex).Hom Z''.toFaceIndex) (hν' : ν'.Valid)
    (κ1 : StepData R Z'' W (A1 ⊕ₗ B23) B (X1 × V23) V (prodSub T1 U23) U (F1.prod G23) G N1)
    (ρ : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Za.toFaceIndex) (hρ : ρ.Valid)
    (ρ' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Zb.toFaceIndex) (hρ' : ρ'.Valid)
    (ψ : Za.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (ψ' : Zb.toFaceIndex.Hom Z''.toFaceIndex) (hψ' : ψ'.Valid)
    (α : Za.toFaceIndex.Hom Zb.toFaceIndex) (hα : α.Valid)
    (σ : N12 ⊕ N3 ≃ Empty ⊕ (N23 ⊕ N1)) :
    ψ.comp ρ = ν.comp (prodHom κ12.φ (FaceIndex.Hom.id Y3.toFaceIndex)) →
    ψ'.comp ρ' = ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ23.φ) →
    α.comp (ρ.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ρ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex) →
    Matching R ((timesRight (A2 := A3) κ12 T3 F3 Za Z' ψ hψ).comp κ3)
      ((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).comp
        ((timesLeft (A1 := A1) κ23 T1 F1 Zb Z'' ψ' hψ').comp κ1)) σ →
    ∀ {a b c d : ℕ} (e12 : Fin a ≃ N12) (e3 : Fin b ≃ N3) (e23 : Fin c ≃ N23)
      (e1 : Fin d ≃ N1) (p q r : ℕ)
      (h : p + (q + r + κ23.degree) + κ1.degree = p + q + κ12.degree + r + κ3.degree),
      canonicalProd R ν hν κ3 e3 (p + q + κ12.degree) r ∘ₗ
          TensorProduct.map (canonicalProd R μ12 h12 κ12 e12 p q) LinearMap.id =
        (-1 : R) ^ (κ12.degree * (r + F3.dim)) •
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            canonicalProd R ν' hν' κ1 e1 p (q + r + κ23.degree) ∘ₗ
              TensorProduct.map LinearMap.id (canonicalProd R μ23 h23 κ23 e23 q r) ∘ₗ
                (TensorProduct.assoc R _ _ _).toLinearMap) := by
  intro hc1 hc2 hc hm a b c d e12 e3 e23 e1 p q r h
  set κA := timesRight (A2 := A3) κ12 T3 F3 Za Z' ψ hψ with hκA
  set κB := assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα with hκB
  set κC := timesLeft (A1 := A1) κ23 T1 F1 Zb Z'' ψ' hψ' with hκC
  have hdA : κA.degree = κ12.degree := rfl
  have hdC : κC.degree = κ23.degree := rfl
  have hdB : κB.degree = 0 := by
    unfold StepData.degree
    exact Fintype.sum_empty _
  have hd1 : (κC.comp κ1).degree = κC.degree + κ1.degree := by
    show ∑ c : N23 ⊕ N1, ((κC.comp κ1).seed c).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  have hd : (κB.comp (κC.comp κ1)).degree = κB.degree + (κC.comp κ1).degree := by
    show ∑ c : Empty ⊕ (N23 ⊕ N1), ((κB.comp (κC.comp κ1)).seed c).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨e0, -⟩ : ∃ e : Fin 0 ≃ Empty, True := ⟨finZeroEquiv, trivial⟩
  set n := p + q + r with hn
  set e231 : Fin (c + d) ≃ N23 ⊕ N1 := finSumFinEquiv.symm.trans (Equiv.sumCongr e23 e1)
    with he231
  set en : Fin (0 + (c + d)) ≃ Empty ⊕ (N23 ⊕ N1) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr e0 e231) with hen
  have h1 : n + (κB.comp (κC.comp κ1)).degree = n + κA.degree + κ3.degree := by omega
  have h2 : n + (κB.comp (κC.comp κ1)).degree = n + κB.degree + (κC.comp κ1).degree := by omega
  have h3 : n + κB.degree + (κC.comp κ1).degree = n + κB.degree + κC.degree + κ1.degree := by
    omega
  have hA := faceFace R κA κ3 (κB.comp (κC.comp κ1)) σ hm e12 e3 en n h1
  have hB := faceFace R κB (κC.comp κ1) (κB.comp (κC.comp κ1)) (Equiv.refl _)
    (matching_refl R (κB.comp (κC.comp κ1))) e0 e231 en n h2
  have hC := faceFace R κC κ1 (κC.comp κ1) (Equiv.refl _) (matching_refl R (κC.comp κ1))
    e23 e1 e231 (n + κB.degree) h3
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ : ∃ y, y = TensorProduct.map (prodPre R μ12 h12 T1 T2 p q F1 F2)
    LinearMap.id x := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = TensorProduct.map LinearMap.id
    (prodPre R μ23 h23 T2 T3 q r F2 F3) (TensorProduct.assoc R _ _ _ x) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = prodPre R ρ hρ (prodSub T1 T2) T3 (p + q) r (F1.prod F2) F3 y :=
    ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = prodPre R ρ' hρ' T1 (prodSub T2 T3) p (q + r) F1
    (F2.prod F3) y' := ⟨_, rfl⟩
  have h4 : p + (q + r) = n + κB.degree := by omega
  have hP : κB.canonical e0 n z = TensorProduct.map (pairCast R h4).toLinearMap LinearMap.id z' := by
    rw [hz, hy, hz', hy']
    exact LinearMap.congr_fun (prodAssocPre R T1 T2 T3 F1 F2 F3 μ12 h12 ρ hρ μ23 h23 ρ' hρ' α hα
      hc p q r e0 h4) x
  have h0 : p + q + r + κ12.degree = p + q + κ12.degree + r := by omega
  have hL := LinearMap.congr_fun (faceProdLeft R T3 F3 κ12 ρ hρ ν hν ψ hψ hc1 e12 (p + q) r h0) y
  have h5 : p + (q + r) + κ23.degree = p + (q + r + κ23.degree) := by omega
  have hR := LinearMap.congr_fun (faceProdRight R T1 F1 κ23 ρ' hρ' ν' hν' ψ' hψ' hc2 e23 p (q + r)
    h5) y'
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hL hR
  rw [← hz] at hL
  rw [← hz'] at hR
  show κ3.canonical e3 (p + q + κ12.degree + r) (prodPre R ν hν U12 T3 (p + q + κ12.degree) r G12 F3
        (TensorProduct.map (κ12.canonical e12 (p + q) ∘ₗ prodPre R μ12 h12 T1 T2 p q F1 F2)
          LinearMap.id x)) =
      (-1 : R) ^ (κ12.degree * (r + F3.dim)) • TensorProduct.map (pairCast R h).toLinearMap
        LinearMap.id (κ1.canonical e1 (p + (q + r + κ23.degree))
          (prodPre R ν' hν' T1 U23 p (q + r + κ23.degree) F1 G23
            (TensorProduct.map LinearMap.id
              (κ23.canonical e23 (q + r) ∘ₗ prodPre R μ23 h23 T2 T3 q r F2 F3)
              (TensorProduct.assoc R _ _ _ x))))
  have eL : TensorProduct.map (κ12.canonical e12 (p + q) ∘ₗ prodPre R μ12 h12 T1 T2 p q F1 F2)
      LinearMap.id x = TensorProduct.map (κ12.canonical e12 (p + q)) LinearMap.id y := by
    rw [hy]
    exact LinearMap.rTensor_comp_apply _ _ _ x
  have eR : TensorProduct.map LinearMap.id
      (κ23.canonical e23 (q + r) ∘ₗ prodPre R μ23 h23 T2 T3 q r F2 F3)
      (TensorProduct.assoc R _ _ _ x) =
      TensorProduct.map LinearMap.id (κ23.canonical e23 (q + r)) y' := by
    rw [hy']
    exact LinearMap.lTensor_comp_apply _ _ _ _
  rw [eL, eR]
  refine (congrArg (κ3.canonical e3 (p + q + κ12.degree + r)) hL).trans ?_
  refine (map_smul (κ3.canonical e3 (p + q + κ12.degree + r)) _ _).trans ?_
  refine congrArg (fun w => (-1 : R) ^ (κ12.degree * (r + F3.dim)) • w) ?_
  refine eq_of_heq ?_
  have i1 : p + q + κ12.degree + r = n + κA.degree := by omega
  refine (canonical_heq R κ3 e3 i1 (castP_heq h0 _)).trans ?_
  refine (heq_of_eq (LinearMap.congr_fun hA z).symm).trans ?_
  refine (castP_heq h1 _).trans ?_
  refine HEq.symm ?_
  refine (castP_heq h _).trans ?_
  have i2 : p + (q + r + κ23.degree) = n + κB.degree + κC.degree := by omega
  refine (canonical_heq R κ1 e1 i2 (x' := κC.canonical e23 (n + κB.degree)
    (κB.canonical e0 n z)) ?_).trans ?_
  · rw [hR]
    refine (castP_heq h5 _).trans ?_
    refine canonical_heq R κC e23 h4 ?_
    rw [hP]
    exact (castP_heq h4 _).symm
  refine (heq_of_eq (LinearMap.congr_fun hC (κB.canonical e0 n z)).symm).trans ?_
  refine (castP_heq h3 _).trans ?_
  refine (heq_of_eq (LinearMap.congr_fun hB z).symm).trans ?_
  exact castP_heq h2 _

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc
