import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushDetect.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

/-!
# Homotopy invariance of the pushed canonical Steenrod virtual classes

Reduction of `SectionMatchHomotopyPush` (Pardon, arXiv:1309.2370v6, Prop. 5.3.4) to detection of
Steenrod classes on nerves, the nerve pairing with the virtual fundamental class functional, and
homotopy invariance of that functional. The Čech cocycle `c · gen` of the closed nerve cover is
constructed here.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-! ## The reduction of `SectionMatchHomotopyPush` -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.HomotopyPush

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

/-! ### Pushforward of constant-chain coordinates -/

section Push

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem XIsoOfEq_hom_comm {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : K ⟶ L) {i j : ℤ}
    (h : i = j) (x : K.X i) :
    (L.XIsoOfEq h).hom.hom ((φ.f i).hom x) = (φ.f j).hom ((K.XIsoOfEq h).hom.hom x) := by
  subst h
  rfl

theorem evalCoord_sub (P : Pieces X) (d : ℕ)
    (y z : (derivedLimit (nerveSystem ℚ X)).X (-(d : ℤ))) :
    evalCoord P d (y - z) = evalCoord P d y - evalCoord P d z := by
  simp only [evalCoord, map_sub, Pi.sub_apply]

theorem evalCoord_push (f : C(X, Y)) (P : Pieces Y) (d : ℕ)
    (y : (derivedLimit (nerveSystem ℚ X)).X (-(d : ℤ))) :
    evalCoord P d (((steenrodPush ℚ f).f (-(d : ℤ))).hom y) =
      nerveMap ℚ (NerveArrow.pull f P) d (evalCoord (Pieces.comap f P) d y) := by
  unfold evalCoord
  rw [← nerveChainMap_apply]
  refine congrArg (nerveCoordinates ℚ P d) ?_
  rw [← XIsoOfEq_hom_comm (nerveChainMap ℚ (NerveArrow.pull f P))]
  rfl

theorem cocycle_pull (f : C(X, Y)) (P : Pieces Y) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) :
    (c ∘ₗ nerveMap ℚ (NerveArrow.pull f P) d) ∘ₗ nerveBoundary ℚ (Pieces.comap f P) d = 0 := by
  apply LinearMap.ext
  intro z
  change c (nerveMap ℚ (NerveArrow.pull f P) d (nerveBoundary ℚ (Pieces.comap f P) d z)) = 0
  rw [← nerveMap_boundary]
  exact LinearMap.congr_fun hc _

theorem exists_cycle_rep {Z : Type} [TopologicalSpace Z] (d : ℕ) (w : SteenrodH ℚ Z (d : ℤ)) :
    ∃ y : (derivedLimit (nerveSystem ℚ Z)).cycles (-(d : ℤ)),
      ((derivedLimit (nerveSystem ℚ Z)).homologyπ (-(d : ℤ))).hom y = w :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance w

end Push

/-! ### The Čech cocycle of a nerve cocycle -/

section Cech

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem single_map_inv {A B : ModuleCat.{0} ℚ} (φ : A ⟶ B) (i : ℤ) (hi : i = 0) (a : A) :
    (((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map φ).f i).hom
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i hi).inv.hom a) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i hi).inv.hom (φ.hom a) := by
  have key : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i hi).inv ≫
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map φ).f i =
      φ ≫ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i hi).inv := by
    subst hi
    rw [HomologicalComplex.single_map_f_self]
    exact Iso.inv_hom_id_assoc _ _
  exact congrArg (fun m => m.hom a) key

/-- The alternating sum of a nerve cocycle over the faces of a Čech simplex of higher degree. -/
theorem sum_cechValue_face (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) (T : Finset (Fin P.parts.card))
    (hT : T.card = d + 1 + 1) (h : ∃ x : X, ∀ i ∈ T, x ∈ closure (nerveEnum P i).val)
    (hface : ∀ a : ↥T, (T.erase a.val).card = d + 1) :
    ∑ a : ↥T, (-1 : ℚ) ^ (T.filter (fun b => b < a.val)).card *
        cechValue P d c (T.erase a.val) (hface a) = 0 := by
  classical
  letI := nerveOrder P
  have hlt : ∀ x y : Fin P.parts.card,
      @LT.lt _ (nerveOrder P).toLT (nerveEnum P x) (nerveEnum P y) ↔ x < y := fun x y => by
    exact @OrderIso.lt_iff_lt (Fin P.parts.card) ↥P.parts _ (nerveOrder P).toPartialOrder.toPreorder
      (@monoEquivOfFin ↥P.parts _ (nerveOrder P) P.parts.card (Fintype.card_coe _)) x y
  have h0 : c (nerveBoundary ℚ P d (Finsupp.single (cechFace P (d+1) T hT h) 1)) = 0 :=
    LinearMap.congr_fun hc _
  simp only [nerveBoundary] at h0
  rw [Finsupp.linearCombination_single, one_smul, map_sum] at h0
  let φ : ↥T → ↥(cechFace P (d+1) T hT h).val := fun a =>
    ⟨nerveEnum P a.val, Finset.mem_map_of_mem (nerveEnum P).toEmbedding a.property⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h' : nerveEnum P a.val = nerveEnum P b.val :=
        congrArg (fun z : ↥(cechFace P (d+1) T hT h).val => z.val) hab
      exact Subtype.ext ((nerveEnum P).injective h')
    · rintro ⟨F, hF⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hF
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← Function.Bijective.sum_comp hφ] at h0
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h0
  have h' : ∃ x : X, ∀ i ∈ T.erase a.val, x ∈ closure (nerveEnum P i).val := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun i hi => hx i (Finset.mem_of_mem_erase hi)⟩
  have hdel : nerveDelete (cechFace P (d+1) T hT h) (φ a) =
      cechFace P d (T.erase a.val) (hface a) h' := by
    apply Subtype.ext
    refine Finset.ext fun F => ?_
    simp only [nerveDelete, cechFace, Finset.map_erase]
    simp only [Finset.mem_erase] <;> exact Iff.rfl
  have hsign : ImplicitAtlas.Full.SA.faceSign ℚ (T.map (nerveEnum P).toEmbedding)
        (nerveEnum P a.val) = (-1 : ℚ) ^ (T.filter (fun b => b < a.val)).card := by
    unfold ImplicitAtlas.Full.SA.faceSign
    rw [Finset.filter_map, Finset.card_map]
    congr 2
    exact Finset.filter_congr fun x _ => hlt x a.val
  have hsingle : ∀ (y : nerveFaces P d) (s : ℚ),
      c (Finsupp.single y s) = s * c (Finsupp.single y 1) := fun y s => by
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hdel, hsingle]
  congr 1
  · exact hsign.symm
  · unfold cechValue
    rw [dif_pos h']

variable (P : Pieces X) (G : HA.CompactModule ℚ X) (g : G.obj ⟨Set.univ, isCompact_univ⟩)
  (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (q : ℤ) (hq : q = (d : ℤ))

/-- The only nonzero column of the Čech cochain `c · g`. -/
def nerveColumn (p : ℕ) (hp : p = d) :
    HA.CompactCech.CechColumn (nerveCover P) (HA.CompactCech.moduleKComplex G) p (q - (p : ℤ)) :=
  fun T =>
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (G.obj ((nerveCover P).overlap T.val)) (q - (p : ℤ)) (by omega)).inv.hom
      (cechValue P d c T.val (by rw [T.property, hp]) •
        (G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
          (show ((nerveCover P).overlap T.val).1 ⊆ Set.univ from Set.subset_univ _)).hom g)

/-- The Čech cochain `c · g` of the closed nerve cover. -/
def nerveCochain :
    HA.CompactCech.CechGraded (nerveCover P) (HA.CompactCech.moduleKComplex G) q :=
  fun p => if h : p = d then nerveColumn P G g d c q hq p h else 0

theorem cast_column_zero {n : ℕ} (C : ImplicitAtlas.CompactCover X n) (F : HA.KComplex ℚ X) (p : ℕ)
    {i j : ℤ} (h : i = j) :
    cast (congrArg (HA.CompactCech.CechColumn C F p) h) 0 = 0 := by
  subst h
  rfl

theorem nerveCochain_closed (hG : Subsingleton (G.obj ⟨∅, isCompact_empty⟩))
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) :
    HA.CompactCech.cechD (nerveCover P) (HA.CompactCech.moduleKComplex G) q
      (nerveCochain P G g d c q hq) = 0 := by
  classical
  have hd : ∀ (K : ImplicitAtlas.KSet X) (i j : ℤ),
      ((HA.CompactCech.moduleKComplex G).obj K).d i j = 0 := fun _ _ _ => rfl
  funext p
  cases p with
  | zero =>
    funext T
    rw [HA.CompactCech.cechD_zero, hd]
    rfl
  | succ p =>
    rw [HA.CompactCech.cechD_succ]
    have hH : HA.CompactCech.cechHorizontal (nerveCover P) (HA.CompactCech.moduleKComplex G) p
        (q - (p : ℤ)) (nerveCochain P G g d c q hq p) = 0 := by
      by_cases hp : p = d
      swap
      · rw [show nerveCochain P G g d c q hq p = 0 from dif_neg hp, map_zero]
      rw [show nerveCochain P G g d c q hq p = nerveColumn P G g d c q hq p hp from dif_pos hp]
      funext T
      have hface : ∀ a : ↥T.val, (T.val.erase a.val).card = p + 1 := fun a => by
        rw [Finset.card_erase_of_mem a.property, T.property]
        rfl
      have hface' : ∀ a : ↥T.val, (T.val.erase a.val).card = d + 1 := fun a =>
        (hface a).trans (by rw [hp])
      change (∑ a : ↥T.val, ((-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card) •
        ((HA.CompactCech.compactFaceRes (nerveCover P) (HA.CompactCech.moduleKComplex G)
          (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f (q - (p : ℤ))).hom
          (nerveColumn P G g d c q hq p hp ⟨T.val.erase a.val, hface a⟩)) = 0
      have hterm : ∀ a : ↥T.val,
          ((HA.CompactCech.compactFaceRes (nerveCover P) (HA.CompactCech.moduleKComplex G)
            (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f (q - (p : ℤ))).hom
            (nerveColumn P G g d c q hq p hp ⟨T.val.erase a.val, hface a⟩) =
          (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (G.obj ((nerveCover P).overlap T.val)) (q - (p : ℤ)) (by omega)).inv.hom
            (cechValue P d c (T.val.erase a.val) (hface' a) •
              (G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
                (show ((nerveCover P).overlap T.val).1 ⊆ Set.univ from
                  Set.subset_univ _)).hom g) := by
        intro a
        refine (single_map_inv (G.res ((nerveCover P).overlap (T.val.erase a.val))
          ((nerveCover P).overlap T.val)
          ((nerveCover P).overlap_antitone (Finset.erase_subset _ _)))
          (q - (p : ℤ)) (by omega) _).trans ?_
        rw [map_smul]
        congr 2
        have hcomp := G.res_comp ⟨Set.univ, isCompact_univ⟩
          ((nerveCover P).overlap (T.val.erase a.val)) ((nerveCover P).overlap T.val)
          (Set.subset_univ _) ((nerveCover P).overlap_antitone (Finset.erase_subset _ _))
        exact congrArg (fun m => m.hom g) hcomp
      have hz : (∑ a : ↥T.val, (-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card *
            cechValue P d c (T.val.erase a.val) (hface' a)) •
          (G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
            (show ((nerveCover P).overlap T.val).1 ⊆ Set.univ from Set.subset_univ _)).hom g
          = 0 := by
        by_cases h : ∃ x : X, ∀ i ∈ T.val, x ∈ closure (nerveEnum P i).val
        · rw [sum_cechValue_face P d c hc T.val (by rw [T.property, hp]) h hface', zero_smul]
        · have he : (nerveCover P).overlap T.val = ⟨∅, isCompact_empty⟩ :=
            Subtype.ext (Set.eq_empty_of_forall_not_mem fun x hx => h ⟨x, hx⟩)
          have : Subsingleton (G.obj ((nerveCover P).overlap T.val)) := by
            rw [he]
            exact hG
          rw [Subsingleton.elim ((G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
            (show ((nerveCover P).overlap T.val).1 ⊆ Set.univ from Set.subset_univ _)).hom g) 0,
            smul_zero]
      have hz' := congrArg (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (G.obj ((nerveCover P).overlap T.val)) (q - (p : ℤ)) (by omega)).inv.hom hz
      rw [map_zero, Finset.sum_smul, map_sum] at hz'
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hz'
      rw [hterm a]
      exact ((LinearMap.map_smul _ _ _).symm).trans (congrArg _ (smul_smul _ _ _))
    rw [hH, cast_column_zero _ _ _ (by omega), zero_add]
    funext T
    rw [hd]
    exact smul_zero _

theorem exists_cech_cycle (hG : Subsingleton (G.obj ⟨∅, isCompact_empty⟩))
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) (hq : q = (d : ℤ)) :
    ∃ x : (HA.CompactCech.compactTotal (nerveCover P) (HA.CompactCech.moduleKComplex G)).cycles q,
      NerveRepresents P G g d c q hq
        (((HA.CompactCech.compactTotal (nerveCover P)
          (HA.CompactCech.moduleKComplex G)).iCycles q).hom x) := by
  have hx0 := nerveCochain_closed P G g d c q hq hG hc
  let x : (HA.CompactCech.compactTotal (nerveCover P) (HA.CompactCech.moduleKComplex G)).X q :=
    nerveCochain P G g d c q hq
  let m : ModuleCat.of ℚ ℚ ⟶
      (HA.CompactCech.compactTotal (nerveCover P) (HA.CompactCech.moduleKComplex G)).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)
  have hm : m ≫ (HA.CompactCech.compactTotal (nerveCover P)
      (HA.CompactCech.moduleKComplex G)).d q (q + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ((HA.CompactCech.compactTotal (nerveCover P)
      (HA.CompactCech.moduleKComplex G)).d q (q + 1)).hom ((1 : ℚ) • x) = 0
    rw [one_smul]
    exact (congrArg (fun f => f.hom x) (HA.CompactCech.cechTotal_d (nerveCover P)
      (HA.CompactCech.moduleKComplex G) q)).trans hx0
  have hn : (ComplexShape.up ℤ).next q = q + 1 := by simp
  refine ⟨((HA.CompactCech.compactTotal (nerveCover P)
    (HA.CompactCech.moduleKComplex G)).liftCycles m (q + 1) hn hm).hom 1, ?_⟩
  have hi : ((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G)).iCycles q).hom
      (((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G)).liftCycles m (q + 1) hn hm).hom 1) = x := by
    change ((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G)).liftCycles m (q + 1) hn hm ≫
      (HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G)).iCycles q).hom 1 = x
    rw [HomologicalComplex.liftCycles_i]
    exact one_smul ℚ x
  rw [hi]
  intro T
  change nerveCochain P G g d c q hq d T = _
  rw [show nerveCochain P G g d c q hq d = nerveColumn P G g d c q hq d rfl from dif_pos rfl]
  rfl

end Cech

/-! ### The reduction -/

theorem reduction (hA : SteenrodNerveDetectionStatement) (hB : SectionMatchNervePairingStatement)
    (hC : SectionMatchNerveHomotopyStatement) : ShadowPertParts.SectionMatchHomotopyPush := by
  obtain ⟨sign, hB⟩ := hB
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor ι₁ ι₂ _ _ _ _ s₁ s₂ _ _ A₁ _ A₂ _ D₁ D₂ d
    hdr H h0 h1 htrack L hL hLsub h1L h2L
  have hq : (n : ℤ) - r = (d : ℤ) := by omega
  obtain ⟨y₁, hy₁⟩ := exists_cycle_rep d (D₁.z d hdr)
  obtain ⟨y₂, hy₂⟩ := exists_cycle_rep d (D₂.z d hdr)
  have e₁ := congrArg (fun m => m.hom y₁)
    (HomologicalComplex.homologyπ_naturality (steenrodPush ℚ (VFC.incl h1L)) (-(d : ℤ)))
  have e₂ := congrArg (fun m => m.hom y₂)
    (HomologicalComplex.homologyπ_naturality (steenrodPush ℚ (VFC.incl h2L)) (-(d : ℤ)))
  change (HomologicalComplex.homologyMap (steenrodPush ℚ (VFC.incl h1L)) (-(d : ℤ))).hom
      (D₁.z d hdr) =
    (HomologicalComplex.homologyMap (steenrodPush ℚ (VFC.incl h2L)) (-(d : ℤ))).hom (D₂.z d hdr)
  rw [← hy₁, ← hy₂]
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  change ((derivedLimit (nerveSystem ℚ ↥L)).homologyπ (-(d : ℤ))).hom
      ((HomologicalComplex.cyclesMap (steenrodPush ℚ (VFC.incl h1L)) (-(d : ℤ))).hom y₁) =
    ((derivedLimit (nerveSystem ℚ ↥L)).homologyπ (-(d : ℤ))).hom
      ((HomologicalComplex.cyclesMap (steenrodPush ℚ (VFC.incl h2L)) (-(d : ℤ))).hom y₂)
  rw [← sub_eq_zero, ← map_sub]
  apply hA
  intro P c hc
  rw [map_sub, evalCoord_sub, map_sub, sub_eq_zero]
  have i₁ : ((derivedLimit (nerveSystem ℚ ↥L)).iCycles (-(d : ℤ))).hom
        ((HomologicalComplex.cyclesMap (steenrodPush ℚ (VFC.incl h1L)) (-(d : ℤ))).hom y₁) =
      ((steenrodPush ℚ (VFC.incl h1L)).f (-(d : ℤ))).hom
        (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s₁))).iCycles (-(d : ℤ))).hom y₁) :=
    congrArg (fun m => m.hom y₁)
      (HomologicalComplex.cyclesMap_i (steenrodPush ℚ (VFC.incl h1L)) (-(d : ℤ)))
  have i₂ : ((derivedLimit (nerveSystem ℚ ↥L)).iCycles (-(d : ℤ))).hom
        ((HomologicalComplex.cyclesMap (steenrodPush ℚ (VFC.incl h2L)) (-(d : ℤ))).hom y₂) =
      ((steenrodPush ℚ (VFC.incl h2L)).f (-(d : ℤ))).hom
        (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s₂))).iCycles (-(d : ℤ))).hom y₂) :=
    congrArg (fun m => m.hom y₂)
      (HomologicalComplex.cyclesMap_i (steenrodPush ℚ (VFC.incl h2L)) (-(d : ℤ)))
  rw [i₁, i₂, evalCoord_push, evalCoord_push]
  have hc₁ := cocycle_pull (VFC.incl h1L) P d c hc
  have hc₂ := cocycle_pull (VFC.incl h2L) P d c hc
  obtain ⟨v₁, hv₁⟩ : ∃ v, VA.IsVFCWith A₁.toGA ℚ D₁.h' D₁.O D₁.e v := by
    have hlo : GA.LocallyOrientable A₁.toGA :=
      GA.locallyOrientableOver_of_subsingleton A₁.toGA ℤ fun I => by
        change Subsingleton ((a : ↥I) → Unit)
        infer_instance
    exact ((ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.proved
      A₁.toGA ℚ D₁.h' D₁.O).1 hlo D₁.e D₁.hci).exists
  obtain ⟨v₂, hv₂⟩ : ∃ v, VA.IsVFCWith A₂.toGA ℚ D₂.h' D₂.O D₂.e v := by
    have hlo : GA.LocallyOrientable A₂.toGA :=
      GA.locallyOrientableOver_of_subsingleton A₂.toGA ℤ fun I => by
        change Subsingleton ((a : ↥I) → Unit)
        infer_instance
    exact ((ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.proved
      A₂.toGA ℚ D₂.h' D₂.O).1 hlo D₂.e D₂.hci).exists
  have hG₁ : Subsingleton ((VA.orientationSections D₁.O A₁.toGA.boundary).obj
      ⟨∅, isCompact_empty⟩) :=
    ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf D₁.O A₁.toGA.boundary)
  have hG₂ : Subsingleton ((VA.orientationSections D₂.O A₂.toGA.boundary).obj
      ⟨∅, isCompact_empty⟩) :=
    ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf D₂.O A₂.toGA.boundary)
  obtain ⟨x₁, hx₁⟩ := exists_cech_cycle (Pieces.comap (VFC.incl h1L) P)
    (VA.orientationSections D₁.O A₁.toGA.boundary) (boundaryGen D₁) d
    (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl h1L) P) d) ((n : ℤ) - r) hG₁ hc₁ hq
  obtain ⟨x₂, hx₂⟩ := exists_cech_cycle (Pieces.comap (VFC.incl h2L) P)
    (VA.orientationSections D₂.O A₂.toGA.boundary) (boundaryGen D₂) d
    (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl h2L) P) d) ((n : ℤ) - r) hG₂ hc₂ hq
  have p₁ := hB B n r E oB oE hor ι₁ s₁ A₁ D₁ d hdr hq v₁ hv₁ _ _ hc₁ y₁ hy₁ x₁ hx₁
  have p₂ := hB B n r E oB oE hor ι₂ s₂ A₂ D₂ d hdr hq v₂ hv₂ _ _ hc₂ y₂ hy₂ x₂ hx₂
  have p := hC B n r E oB oE hor ι₁ ι₂ s₁ s₂ A₁ A₂ D₁ D₂ d hdr hq H h0 h1 htrack L hL hLsub
    h1L h2L v₁ v₂ hv₁ hv₂ P c hc x₁ x₂ hx₁ hx₂
  exact p₁.trans ((congrArg (fun t => ((sign n r : ℤ) : ℚ) * t) p).trans p₂.symm)

/-- The pushed canonical Steenrod virtual classes are invariant under section homotopies. -/
theorem proved : ShadowPertParts.SectionMatchHomotopyPush :=
  reduction ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushDetect.proved
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair.proved
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.proved

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.HomotopyPush
end
