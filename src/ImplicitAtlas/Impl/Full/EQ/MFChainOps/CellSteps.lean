import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.VA.AdjoinObstructions.Coordinates
import ImplicitAtlas.Specs.Full.VA.AdjoinObstructions

/-!
The step data of the §7.3 maps of the MF cells (Pardon (7.3.3)--(7.3.9)): transitions, faces and
products, all as data of the one canonical step `Canonical.StepData`.

The map of deformation spaces of a subatlas inclusion `φ : P → Q|_S` is: identify with the
deformation space of the subatlas, add the new obstruction coordinates with zero time
((4.2.1)), and push along the stratum inclusion (6.2.5).
-/

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Full.EQ.MFChainOps.CellSteps

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-- The obstruction space of a finite set of labels, with its dimension. -/
def obsSpace {ι : Type} [Fintype ι] (L : GA.Labels.{0,0} ι) : ObsSpace where
  V := GA.E L Finset.univ
  dim := GA.dimE L Finset.univ
  finrank_eq := VA.finrank_obstruction L Finset.univ

/-- The obstruction space of one label over one point is that label. -/
def unitCLE (l : FA.IndexLabel) :
    GA.E (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit) ≃L[ℝ] l.E where
  toFun v := v ⟨(), Finset.mem_univ _⟩
  invFun x := fun _ => x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun a => by obtain ⟨⟨⟩, _⟩ := a; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_id

section Adjoin
variable {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `E_S × E_{κ ∖ S} ≃ E_κ`, the identification of (4.2.1). -/
def adjoinCLE (L : GA.Labels.{0,0} κ) (S : Set κ) [Fintype ↥S] :
    (GA.E (L.restrict S) Finset.univ ×
        GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) ≃L[ℝ]
      GA.E L Finset.univ where
  toFun p := Adjoin.vec S L p.1 p.2
  invFun w := (fun a => w ⟨a.1.1, Finset.mem_univ _⟩, fun b => w ⟨b.1, Finset.mem_univ _⟩)
  map_add' p q := funext fun a => by
    show Adjoin.vec S L (p + q).1 (p + q).2 a =
      Adjoin.vec S L p.1 p.2 a + Adjoin.vec S L q.1 q.2 a
    by_cases h : a.1 ∈ S
    · rw [Adjoin.vec_in S L _ _ a h, Adjoin.vec_in S L _ _ a h, Adjoin.vec_in S L _ _ a h]
      rfl
    · rw [Adjoin.vec_out S L _ _ a h, Adjoin.vec_out S L _ _ a h, Adjoin.vec_out S L _ _ a h]
      rfl
  map_smul' c p := funext fun a => by
    show Adjoin.vec S L (c • p).1 (c • p).2 a = c • Adjoin.vec S L p.1 p.2 a
    by_cases h : a.1 ∈ S
    · rw [Adjoin.vec_in S L _ _ a h, Adjoin.vec_in S L _ _ a h]
      rfl
    · rw [Adjoin.vec_out S L _ _ a h, Adjoin.vec_out S L _ _ a h]
      rfl
  left_inv p := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · exact Adjoin.vec_in S L p.1 p.2 ⟨a.1.1, Finset.mem_univ _⟩ a.1.2
    · exact Adjoin.vec_out S L p.1 p.2 ⟨b.1, Finset.mem_univ _⟩ (Adjoin.not_old S b)
  right_inv w := funext fun a => by
    by_cases h : a.1 ∈ S
    · exact Adjoin.vec_in S L _ _ a h
    · exact Adjoin.vec_out S L _ _ a h
  continuous_toFun := Adjoin.vec_continuous S L
  continuous_invFun := (continuous_pi fun _ => continuous_apply _).prod_mk
    (continuous_pi fun _ => continuous_apply _)

end Adjoin

section Cast
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ}

/-- Transport of the deformation space along equalities of index sets. -/
def deformCast (P : GA.Atlas X ι d) {I I' J J' : Finset ι} (h : I = I') (h' : J = J') :
    C(↥(VA.deform P I J), ↥(VA.deform P I' J')) := by
  subst h h'
  exact ContinuousMap.id _

theorem deformCast_mem_supp (P : GA.Atlas X ι d) {I I' J J' : Finset ι} (h : I = I') (h' : J = J')
    (K : KSet X) (p : ↥(VA.deform P I J)) :
    deformCast P h h' p ∈ VA.supp P I' J' K ↔ p ∈ VA.supp P I J K := by
  subst h h'
  exact Iff.rfl

end Cast

/-! ### The step of a subatlas inclusion -/

section Atlas
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Z κ e} {S : Set κ} [Fintype ↥S]
  {hS : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S hS))

/-- The new indices of a subatlas inclusion. -/
abbrev NewIdx (S : Set κ) [Fintype ↥S] : Type := ↥(Finset.univ \ GA.upSet S Finset.univ : Finset κ)

/-- The new obstruction spaces, one factor for every new index. -/
def newCLE (L : GA.Labels.{0,0} κ) :
    ((c : NewIdx S) → GA.E (FA.CycleProduct.unitLabels (FA.labelAt L c.1))
        (Finset.univ : Finset Unit)) ≃L[ℝ]
      GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset κ) :=
  ContinuousLinearEquiv.piCongrRight fun c => unitCLE (FA.labelAt L c.1)

/-- `E_P × E_{new} ≃ E_Q`. -/
def obsStepEquiv : (GA.E P.lab Finset.univ ×
      GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) ≃L[ℝ]
    GA.E Q.lab Finset.univ :=
  (ContinuousLinearEquiv.prod (obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ))
      (ContinuousLinearEquiv.refl ℝ _)).trans (adjoinCLE Q.lab S)

variable {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
  (hφY : φY.Valid) {J J' : Type} (eJ : J ↪ J') (idx : NewIdx S → J') (R : Type) [CommRing R]
  (sd : (c : NewIdx S) → (VA.vectorMinus R (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1))
    (Finset.univ : Finset Unit)).X 0)

/-- **The canonical step of a subatlas inclusion** on the deformation spaces: `ψ` identifies the
source space with a deformation space of `P`, `emb` is the stratum inclusion. -/
def atlasStep (U V : Finset ι) (hUV : U ⊆ V) (U' V' : Finset κ)
    (hU : GA.upSet S (U.map φ.idx.toEmbedding) = U')
    (hV : GA.upSet S (V.map φ.idx.toEmbedding) = V')
    {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] (ψ : C(W, ↥(VA.deform P U V)))
    (T : Set W) (hψ : ∀ w, ψ w ∈ VA.supp P U V (VA.fullSupport X) → w ∉ T)
    (emb : C(↥(VA.deform Q U' V'), W')) (T' : Set W')
    (hemb : ∀ q, emb q ∉ T' → q ∈ VA.supp Q U' V' (VA.fullSupport Z))
    (F : ObsSpace) (χ : F.V ≃L[ℝ] GA.E P.lab Finset.univ) :
    StepData R Y Y' J J' W W' T T' F (obsSpace Q.lab) (NewIdx S) where
  φ := φY
  valid := hφY
  e := eJ
  seed c := Seed.ofVector R (idx c) (FA.labelAt Q.lab c.1) (sd c)
  g := ⟨fun p => emb (deformCast Q hU hV (VA.extendDeformation Q S hS (U.map φ.idx.toEmbedding)
          (V.map φ.idx.toEmbedding) (Finset.map_subset_map.2 hUV)
          (deformTo φ U V _ _ (fun a => φ.mem_image U a) (fun a => φ.mem_image V a) (ψ p.1),
            newCLE Q.lab p.2))),
    emb.continuous.comp ((deformCast Q hU hV).continuous.comp
      ((VA.extendDeformation Q S hS (U.map φ.idx.toEmbedding) (V.map φ.idx.toEmbedding)
          (Finset.map_subset_map.2 hUV)).continuous.comp
        (((deformTo φ U V _ _ (fun a => φ.mem_image U a)
            (fun a => φ.mem_image V a)).continuous.comp (ψ.continuous.comp continuous_fst)).prod_mk
          ((newCLE Q.lab).continuous.comp continuous_snd))))⟩
  mapsTo x v h := by
    by_contra hc
    have h1 := hemb _ hc
    rw [deformCast_mem_supp] at h1
    rw [VA.extendDeformation_supp] at h1
    obtain ⟨h2, h3⟩ := h1
    rw [deformTo_mem_supp_iff] at h2
    have hv : v = 0 := (newCLE Q.lab).map_eq_zero_iff.1 h3
    rcases h with h | h
    · exact hψ x h2 h
    · exact h hv
  obsEquiv := (ContinuousLinearEquiv.prod χ (newCLE Q.lab)).trans (obsStepEquiv φ)

/-- The step on the obstruction pairs `(E, E ∖ 0)`, (7.3.7)--(7.3.9). -/
def linearStep (F : ObsSpace) (χ : F.V ≃L[ℝ] GA.E P.lab Finset.univ)
    (T : Set F.V) (hT : T ⊆ {0}ᶜ) :
    StepData R Y Y' J J' F.V (GA.E Q.lab Finset.univ) T ({0}ᶜ) F (obsSpace Q.lab) (NewIdx S) where
  φ := φY
  valid := hφY
  e := eJ
  seed c := Seed.ofVector R (idx c) (FA.labelAt Q.lab c.1) (sd c)
  g := ⟨fun p => ((ContinuousLinearEquiv.prod χ (newCLE Q.lab)).trans (obsStepEquiv φ)) p,
    ((ContinuousLinearEquiv.prod χ (newCLE Q.lab)).trans (obsStepEquiv φ)).continuous⟩
  mapsTo x v h := by
    intro h0
    have h1 : (x, v) = 0 :=
      (((ContinuousLinearEquiv.prod χ (newCLE Q.lab)).trans
        (obsStepEquiv φ)).map_eq_zero_iff).1 h0
    obtain ⟨hx, hv⟩ := Prod.mk_eq_zero.1 h1
    rcases h with h | h
    · exact hT h hx
    · exact h hv
  obsEquiv := (ContinuousLinearEquiv.prod χ (newCLE Q.lab)).trans (obsStepEquiv φ)

/-- The images of the index sets under `j = φ.idx`, read in the ambient atlas. -/
theorem upSet_idx (j : ι → κ) (hj : Function.Injective j) (h : ∀ a, (φ.idx a).val = j a)
    (U : Finset ι) : GA.upSet S (U.map φ.idx.toEmbedding) = U.map ⟨j, hj⟩ := by
  unfold GA.upSet
  rw [Finset.map_map]
  congr 1
  ext a
  exact h a

end Atlas

/-! ### Flow categories -/

section Flow
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : AugmentationData Ab R)

theorem lt_of_top {t : FA.FlowTriple P} {s u s' : D.X.Strata t} (h : s ≤ u) (l : s ≤ s')
    (hnt : ¬ (s.codim = 0 ∧ u.codim = 0)) (hs' : s'.codim = 0) : s < s' := by
  refine lt_of_le_of_ne l fun e => hnt ?_
  subst e
  refine ⟨hs', ?_⟩
  rcases eq_or_lt_of_le h with rfl | h'
  · exact hs'
  · have := FA.FModule.Strata.codim_strictAnti h'
    omega

/-- (7.3.3)--(7.3.4): the step of the transition `(s,u) → (s',u')`, on the terms `(U,V)`. -/
def transStep {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t} (h : s ≤ u) (i : s' ≤ u')
    (l : s ≤ s') (r : u' ≤ u) {I : Type} (Y : MFSet I)
    (U V : Finset (FA.cornerIndex D Ab.index t u)) (hUV : U ⊆ V)
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a) :
    StepData R Y Y (implicitAtlasIndex D Ab.index t) (implicitAtlasIndex D Ab.index t)
      ↥(VA.deform (closedA geom t h) U V)
      ↥(VA.deform (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩))
      (VA.supp (closedA geom t h) U V (VA.fullSupport _))ᶜ
      (VA.supp (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) (VA.fullSupport _))ᶜ
      (obsSpace (closedA geom t h).lab) (obsSpace (closedA geom t i).lab)
      (NewIdx (Set.range (FA.restrIdx Ab.index r))) :=
  atlasStep (P := closedA geom t h) (Q := closedA geom t (l.trans i))
    (hS := geom.restrValid t s u u' (l.trans i) r) (restrMap geom t (l.trans i) r)
    Y Y (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (Function.Embedding.refl _)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt t u' c.1)
    U V hUV (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)
    (upSet_idx _ j hj (fun a => (hjr a).symm) U) (upSet_idx _ j hj (fun a => (hjr a).symm) V)
    (ContinuousMap.id _) _ (fun w hw => Set.not_mem_compl_iff.2 hw)
    (inclStratum (Ab.atlas t u') (geom.valid t u') (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)
      (show (⟨s, l.trans i⟩ : {v // v ≤ u'}) ≤ ⟨s', i⟩ from l)) _
    (fun q hq => (mem_supp_inclStratum (Ab.atlas t u') (geom.valid t u') _ _ _
      (VA.fullSupport _) q).1 (Set.not_mem_compl_iff.1 hq))
    (obsSpace (closedA geom t h).lab) (ContinuousLinearEquiv.refl ℝ _)

/-- (7.3.4): the step into the boundary of the top pair. -/
def topStep {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t} (h : s ≤ u) (i : s' ≤ u')
    (lt : s < s') (r : u' ≤ u) {I : Type} (Y : MFSet I)
    (U V : Finset (FA.cornerIndex D Ab.index t u)) (hUV : U ⊆ V)
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a) :
    StepData R Y Y (implicitAtlasIndex D Ab.index t) (implicitAtlasIndex D Ab.index t)
      ↥(VA.deform (closedA geom t h) U V)
      ↥(VA.boundaryPart (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩))
      (VA.supp (closedA geom t h) U V (VA.fullSupport _))ᶜ
      (VA.boundarySupport (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) (VA.fullSupport _))ᶜ
      (obsSpace (closedA geom t h).lab) (obsSpace (closedA geom t i).lab)
      (NewIdx (Set.range (FA.restrIdx Ab.index r))) :=
  atlasStep (P := closedA geom t h) (Q := closedA geom t (lt.le.trans i))
    (hS := geom.restrValid t s u u' (lt.le.trans i) r) (restrMap geom t (lt.le.trans i) r)
    Y Y (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (Function.Embedding.refl _)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt t u' c.1)
    U V hUV (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)
    (upSet_idx _ j hj (fun a => (hjr a).symm) U) (upSet_idx _ j hj (fun a => (hjr a).symm) V)
    (ContinuousMap.id _) _ (fun w hw => Set.not_mem_compl_iff.2 hw)
    (inclStratumBdy (Ab.atlas t u') (geom.valid t u')
      (show (⟨s, lt.le.trans i⟩ : {v // v ≤ u'}) < ⟨s', i⟩ from lt)
      (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)) _
    (fun q hq => (mem_supp_inclStratum (Ab.atlas t u') (geom.valid t u') _ _ _
      (VA.fullSupport _) q).1 (Set.not_mem_compl_iff.1 hq))
    (obsSpace (closedA geom t h).lab) (ContinuousLinearEquiv.refl ℝ _)

/-- (7.3.9): the obstruction step of the transition. -/
def transObsStep {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t} (h : s ≤ u) (i : s' ≤ u')
    (l : s ≤ s') (r : u' ≤ u) {I : Type} (Y : MFSet I) :
    StepData R Y Y (implicitAtlasIndex D Ab.index t) (implicitAtlasIndex D Ab.index t)
      (GA.E (Ab.atlas t u).atlas.lab Finset.univ) (GA.E (Ab.atlas t u').atlas.lab Finset.univ)
      ({0}ᶜ) ({0}ᶜ) (obsSpace (Ab.atlas t u).atlas.lab) (obsSpace (Ab.atlas t u').atlas.lab)
      (NewIdx (Set.range (FA.restrIdx Ab.index r))) :=
  linearStep (P := closedA geom t h) (Q := closedA geom t (l.trans i))
    (hS := geom.restrValid t s u u' (l.trans i) r) (restrMap geom t (l.trans i) r)
    Y Y (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (Function.Embedding.refl _)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt t u' c.1)
    (obsSpace (Ab.atlas t u).atlas.lab) (ContinuousLinearEquiv.refl ℝ _) ({0}ᶜ) subset_rfl

/-- (7.3.7): the face step on the terms `(U,V)` of `(s,u)`. -/
def faceStep {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) {s u : D.X.Strata X} (h : s ≤ u)
    {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid) (U V : Finset (FA.cornerIndex D Ab.index X u)) (hUV : U ⊆ V)
    (j : FA.cornerIndex D Ab.index X u →
      FA.cornerIndex D Ab.index T (FA.faceStratum D.X d u))
    (hj : Function.Injective j) (hjf : ∀ a, j a = FA.faceIdx Ab.index d u a) :
    StepData R Y Y' (implicitAtlasIndex D Ab.index X) (implicitAtlasIndex D Ab.index T)
      ↥(VA.deform (closedA geom X h) U V)
      ↥(VA.deform (closedA geom T (FA.faceStratum_mono D.X d h)) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩))
      (VA.supp (closedA geom X h) U V (VA.fullSupport _))ᶜ
      (VA.supp (closedA geom T (FA.faceStratum_mono D.X d h)) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)
        (VA.fullSupport _))ᶜ
      (obsSpace (closedA geom X h).lab)
      (obsSpace (closedA geom T (FA.faceStratum_mono D.X d h)).lab)
      (NewIdx (Set.range (FA.faceIdx Ab.index d u))) :=
  atlasStep (P := closedA geom X h) (Q := closedA geom T (FA.faceStratum_mono D.X d h))
    (hS := geom.faceValid d s u h) (faceRestrMap geom d h)
    Y Y' φY hφY (chainFaceIdx D Ab.index d)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt T (FA.faceStratum D.X d u) c.1)
    U V hUV (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩)
    (upSet_idx _ j hj (fun a => (hjf a).symm) U) (upSet_idx _ j hj (fun a => (hjf a).symm) V)
    (ContinuousMap.id _) _ (fun w hw => Set.not_mem_compl_iff.2 hw)
    (ContinuousMap.id _) _ (fun q hq => Set.not_mem_compl_iff.1 hq)
    (obsSpace (closedA geom X h).lab) (ContinuousLinearEquiv.refl ℝ _)

/-- (7.3.7): the obstruction face step. -/
def faceObsStep {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (u : D.X.Strata X)
    {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid) :
    StepData R Y Y' (implicitAtlasIndex D Ab.index X) (implicitAtlasIndex D Ab.index T)
      (GA.E (Ab.atlas X u).atlas.lab Finset.univ)
      (GA.E (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab Finset.univ)
      ({0}ᶜ) ({0}ᶜ) (obsSpace (Ab.atlas X u).atlas.lab)
      (obsSpace (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab)
      (NewIdx (Set.range (FA.faceIdx Ab.index d u))) :=
  linearStep (P := closedA geom X (le_refl u))
    (Q := closedA geom T (FA.faceStratum_mono D.X d (le_refl u)))
    (hS := geom.faceValid d u u (le_refl u)) (faceRestrMap geom d (le_refl u))
    Y Y' φY hφY (chainFaceIdx D Ab.index d)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt T (FA.faceStratum D.X d u) c.1)
    (obsSpace (Ab.atlas X u).atlas.lab) (ContinuousLinearEquiv.refl ℝ _) ({0}ᶜ) subset_rfl

end Flow

/-! ### Products -/

section Product
variable {N : ℕ} {P : FA.Generators.{0,0} (FA.SemiBase.stdSimplex N)}
  {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  {geom : AugmentationData Ab R} {T X Y : FA.FlowTriple P} {d : FA.ProdDatum T X Y}
  (pin : ProductInput geom d)

include pin in
theorem prodIdx_injective {sX uX : D.X.Strata X} {sY uY : D.X.Strata Y} (hX : sX ≤ uX)
    (hY : sY ≤ uY) : Function.Injective (FA.prodIdx Ab.index d uX uY) := fun a b hab =>
  (pin.ident hX hY).idx.injective (Subtype.ext
    ((pin.ident_idx hX hY a).trans (hab.trans (pin.ident_idx hX hY b).symm)))

/-- (7.3.6): the product step on the terms `(U₁,V₁)`, `(U₂,V₂)`; `M` is the codomain MF-set of
the MF product morphism. -/
def prodStep {sX uX : D.X.Strata X} {sY uY : D.X.Strata Y} (hX : sX ≤ uX) (hY : sY ≤ uY)
    {I : Type} (M : MFSet I) (U₁ V₁ : Finset (FA.cornerIndex D Ab.index X uX))
    (U₂ V₂ : Finset (FA.cornerIndex D Ab.index Y uY)) (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂)
    (j : FA.cornerIndex D Ab.index X uX ⊕ FA.cornerIndex D Ab.index Y uY →
      FA.cornerIndex D Ab.index T (FA.prodStratum D.X d uX uY))
    (hj : Function.Injective j) (hjp : ∀ a, j a = FA.prodIdx Ab.index d uX uY a) :
    StepData R M M
      (implicitAtlasIndex D Ab.index X ⊕ₗ implicitAtlasIndex D Ab.index Y)
      (implicitAtlasIndex D Ab.index T)
      (↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
      ↥(VA.deform (closedA geom T (FA.prodStratum_mono D.X d hX hY))
        ((VA.productIndex U₁ U₂).map ⟨j, hj⟩) ((VA.productIndex V₁ V₂).map ⟨j, hj⟩))
      (prodSub (VA.supp (closedA geom X hX) U₁ V₁ (VA.fullSupport _))ᶜ
        (VA.supp (closedA geom Y hY) U₂ V₂ (VA.fullSupport _))ᶜ)
      (VA.supp (closedA geom T (FA.prodStratum_mono D.X d hX hY))
        ((VA.productIndex U₁ U₂).map ⟨j, hj⟩) ((VA.productIndex V₁ V₂).map ⟨j, hj⟩)
        (VA.fullSupport _))ᶜ
      ((obsSpace (closedA geom X hX).lab).prod (obsSpace (closedA geom Y hY).lab))
      (obsSpace (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab)
      (NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) :=
  atlasStep (P := pin.atlas hX hY) (Q := closedA geom T (FA.prodStratum_mono D.X d hX hY))
    (hS := pin.valid hX hY) (pin.ident hX hY)
    M M (FaceIndex.Hom.id M.toFaceIndex) (valid_id M) (chainProdIdx D Ab.index d uX uY)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt T (FA.prodStratum D.X d uX uY) c.1)
    (VA.productIndex U₁ U₂) (VA.productIndex V₁ V₂) (VA.productIndex_mono h₁ h₂)
    ((VA.productIndex U₁ U₂).map ⟨j, hj⟩) ((VA.productIndex V₁ V₂).map ⟨j, hj⟩)
    (upSet_idx _ j hj (fun a => (pin.ident_idx hX hY a).trans (hjp a).symm) _)
    (upSet_idx _ j hj (fun a => (pin.ident_idx hX hY a).trans (hjp a).symm) _)
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.prodDeform
      (pin.exterior hX hY).isProduct U₁ V₁ U₂ V₂ : C(_, _)) _
    (fun w hw hc => by
      have hK : VA.productSupport (VA.fullSupport ↥(closedStratum (Ab.atlas X uX).baseStrata ⟨sX, hX⟩))
          (VA.fullSupport ↥(closedStratum (Ab.atlas Y uY).baseStrata ⟨sY, hY⟩)) =
          VA.fullSupport _ := Subtype.ext Set.univ_prod_univ
      have hw' := (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.prodDeform_supp
        (pin.exterior hX hY).isProduct U₁ V₁ U₂ V₂ (VA.fullSupport _) (VA.fullSupport _) w).1
          (by rw [hK]; exact hw)
      rcases hc with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact hc hw'.1
      · exact hc hw'.2)
    (ContinuousMap.id _) _ (fun q hq => Set.not_mem_compl_iff.1 hq)
    ((obsSpace (closedA geom X hX).lab).prod (obsSpace (closedA geom Y hY).lab))
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.obsE
      (pin.exterior hX hY).isProduct.lab)

/-- (7.3.8): the obstruction product step. -/
def prodObsStep (uX : D.X.Strata X) (uY : D.X.Strata Y) {I : Type} (M : MFSet I) :
    StepData R M M
      (implicitAtlasIndex D Ab.index X ⊕ₗ implicitAtlasIndex D Ab.index Y)
      (implicitAtlasIndex D Ab.index T)
      (GA.E (Ab.atlas X uX).atlas.lab Finset.univ × GA.E (Ab.atlas Y uY).atlas.lab Finset.univ)
      (GA.E (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab Finset.univ)
      (prodSub ({0}ᶜ) ({0}ᶜ)) ({0}ᶜ)
      ((obsSpace (Ab.atlas X uX).atlas.lab).prod (obsSpace (Ab.atlas Y uY).atlas.lab))
      (obsSpace (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab)
      (NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) :=
  linearStep (P := pin.atlas (le_refl uX) (le_refl uY))
    (Q := closedA geom T (FA.prodStratum_mono D.X d (le_refl uX) (le_refl uY)))
    (hS := pin.valid (le_refl uX) (le_refl uY)) (pin.ident (le_refl uX) (le_refl uY))
    M M (FaceIndex.Hom.id M.toFaceIndex) (valid_id M) (chainProdIdx D Ab.index d uX uY)
    (fun c => chainIdx D Ab.index c.1) R (fun c => geom.seedAt T (FA.prodStratum D.X d uX uY) c.1)
    ((obsSpace (Ab.atlas X uX).atlas.lab).prod (obsSpace (Ab.atlas Y uY).atlas.lab))
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.obsE
      (pin.exterior (le_refl uX) (le_refl uY)).isProduct.lab)
    (prodSub ({0}ᶜ) ({0}ᶜ)) (fun p hp h0 => by
      have h1 : p = 0 := h0
      rcases hp with ⟨hp, -⟩ | ⟨-, hp⟩
      · exact hp (congrArg Prod.fst h1)
      · exact hp (congrArg Prod.snd h1))

end Product

end ImplicitAtlas.Full.EQ.MFChainOps.CellSteps
