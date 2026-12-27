/-
XT3_FLOER_AUG_FACE_EXT_REDUCE.

Pardon, arXiv:1309.2370v6, Definition 7.2.4, (7.3.3), (7.3.7): reduction of the commutation
of face maps with atlas enlargements to the geometric compatibility bundle.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Specs.Full.FA.FaceExtendCompositeBundle
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Push.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence
namespace FaceExtendReduce

open ImplicitAtlas.Full
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.GA
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
open ImplicitAtlas.Full.FA.AugmentedCoherence.FacePush
open ImplicitAtlas.Full.FA.AugmentedCoherence.ExtendPush

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- Membership in the enlargement of a finite set of indices. -/
theorem mem_enlI
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype S]
    {g : GA.RestrictionValid Q S}
    (φ : AtlasMap P (Q.restrict S g)) (I : Finset ι) (b : κ) :
    b ∈ enlI φ I ↔ ∃ a ∈ I, (φ.idx a).val = b := by
  rw [enlI, GA.mem_upSet]
  constructor
  · rintro ⟨hbS, hmem⟩
    have hmem' : φ.idx (φ.idx.symm ⟨b, hbS⟩) ∈ φ.intervalEmb I := by
      simpa using hmem
    refine ⟨φ.idx.symm ⟨b, hbS⟩, (φ.mem_intervalEmb I (φ.idx.symm ⟨b, hbS⟩)).2 hmem', ?_⟩
    simp
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(φ.idx a).property, ?_⟩
    exact (φ.mem_intervalEmb I a).1 ha

/-- The enlargement of intervals is monotone. -/
theorem enlI_mono
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype S]
    {g : GA.RestrictionValid Q S}
    (φ : AtlasMap P (Q.restrict S g)) {I J : Finset ι} (ee : I ⊆ J) :
    enlI φ I ⊆ enlI φ J := by
  intro b hb
  rw [mem_enlI] at hb ⊢
  rcases hb with ⟨a, ha, rfl⟩
  exact ⟨a, ee ha, rfl⟩

/-- The enlargement of intervals is compatible with composition of index maps. -/
theorem enlI_comp_of_idx
    {X Y W : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ] {d e f : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas W μ f}
    {S : Set κ} [Fintype S] {g : GA.RestrictionValid Q S}
    {S' : Set μ} [Fintype S'] {g' : GA.RestrictionValid T S'}
    {S'' : Set μ} [Fintype S''] {g'' : GA.RestrictionValid T S''}
    (φ₁ : AtlasMap P (Q.restrict S g)) (φ₂ : AtlasMap Q (T.restrict S' g'))
    (φ₃ : AtlasMap P (T.restrict S'' g''))
    (hidx : ∀ a : ι, (φ₃.idx a).val = (φ₂.idx (φ₁.idx a).val).val)
    (I : Finset ι) : enlI φ₂ (enlI φ₁ I) = enlI φ₃ I := by
  ext b
  simp only [mem_enlI]
  constructor
  · rintro ⟨c, ⟨a, ha, rfl⟩, hcb⟩
    exact ⟨a, ha, (hidx a).trans hcb⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(φ₁.idx a).val, ⟨a, ha, rfl⟩, ?_⟩
    exact (hidx a).symm

/-- The enlargement of flags is compatible with composition of index maps. -/
theorem enlFlag_comp_of_idx
    {X Y W : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ] {d e f : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas W μ f}
    {S : Set κ} [Fintype S] {g : GA.RestrictionValid Q S}
    {S' : Set μ} [Fintype S'] {g' : GA.RestrictionValid T S'}
    {S'' : Set μ} [Fintype S''] {g'' : GA.RestrictionValid T S''}
    (φ₁ : AtlasMap P (Q.restrict S g)) (φ₂ : AtlasMap Q (T.restrict S' g'))
    (φ₃ : AtlasMap P (T.restrict S'' g''))
    (hidx : ∀ a : ι, (φ₃.idx a).val = (φ₂.idx (φ₁.idx a).val).val)
    {p : ℕ} (σ : HA.BarFlag (Finset ι) p) :
    enlFlag φ₂ (enlFlag φ₁ σ) = enlFlag φ₃ σ := by
  apply DFunLike.ext
  intro k
  exact enlI_comp_of_idx φ₁ φ₂ φ₃ hidx (σ k)

theorem enlFlag_apply
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype S]
    {g : GA.RestrictionValid Q S}
    (φ : AtlasMap P (Q.restrict S g)) {p : ℕ} (σ : HA.BarFlag (Finset ι) p) (k : Fin (p + 1)) :
    enlFlag φ σ k = enlI φ (σ k) := rfl

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]

/-- The unsigned core maps commute on every flag under the composite bundle hypothesis. -/
theorem core_flag_comm (data : AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
    {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u)
    (hB : FaceExtendCompositeBundle data d hs h)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset (cornerIndex D A.index X u)) p)
    (y : (HA.flagValue (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
      (fullSupport _)) σ).X (q + (p : ℤ))) :
    ((faceCore data d hs).f q).hom
        (((extendMap data X hs h).f q).hom
          (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
            (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y))) =
      ((extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h)).f q).hom
        (((faceCore data d (hs.trans h)).f q).hom
          (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
            (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y))) := by
  rcases hB with ⟨g_c, φ_c, hφ_c_idx, hB1, hB2⟩
  let φ₁ := AugmentedFlow.restrMap data X hs h
  let φ₂ := AugmentedFlow.faceRestrMap data d hs
  let ψ₁ := AugmentedFlow.faceRestrMap data d (hs.trans h)
  let ψ₂ := AugmentedFlow.restrMap data T (faceStratum_mono D.X d hs)
      (faceStratum_mono D.X d h)
  let z₁ := data.restrCycle X u' u h
  let z₂ := data.faceCycle d u'
  let z₁' := data.faceCycle d u
  let z₂' := data.restrCycle T (faceStratum D.X d u') (faceStratum D.X d u)
      (faceStratum_mono D.X d h)
  let z₃ := data.cycleOn T (faceStratum D.X d u')
      (Finset.univ \ GA.upSet (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h))
        Finset.univ)
  have hφ₁ : ∀ c : cornerIndex D A.index X u,
      (φ₁.idx c).val = restrIdx A.index h c := fun c => rfl
  have hφ₂ : ∀ c : cornerIndex D A.index X u',
      (φ₂.idx c).val = faceIdx A.index d u' c := fun c => rfl
  have hψ₁ : ∀ c : cornerIndex D A.index X u,
      (ψ₁.idx c).val = faceIdx A.index d u c := fun c => rfl
  have hψ₂ : ∀ c : cornerIndex D A.index T (faceStratum D.X d u),
      (ψ₂.idx c).val = restrIdx A.index (faceStratum_mono D.X d h) c := fun c => rfl
  have hidxL : ∀ c : cornerIndex D A.index X u,
      (φ_c.idx c).val = (φ₂.idx (φ₁.idx c).val).val := by
    intro c
    rw [hφ_c_idx c, hφ₁ c, hφ₂]
    rfl
  have hidxR : ∀ c : cornerIndex D A.index X u,
      (φ_c.idx c).val = (ψ₂.idx (ψ₁.idx c).val).val := by
    intro c
    rw [hφ_c_idx c, hψ₁ c, hψ₂]
    rcases c with ⟨⟨slot, occ⟩, a⟩
    rfl
  let ee : (σ 0) ⊆ (σ (Fin.last p)) := σ.monotone (Fin.zero_le _)
  let eeL := enlI_mono φ₁ ee
  let eeR := enlI_mono ψ₁ ee
  let eeC := enlI_mono φ_c ee
  let wL₁ := enlMap R φ₁ z₁.val (σ 0) (σ (Fin.last p)) ee (q + (p : ℤ)) y
  let wR₁ := enlMap R ψ₁ z₁'.val (σ 0) (σ (Fin.last p)) ee (q + (p : ℤ)) y
  let wL₂ := enlMap R φ₂ z₂.val (enlI φ₁ (σ 0)) (enlI φ₁ (σ (Fin.last p))) eeL
      (q + (p : ℤ)) wL₁
  let wR₂ := enlMap R ψ₂ z₂'.val (enlI ψ₁ (σ 0)) (enlI ψ₁ (σ (Fin.last p))) eeR
      (q + (p : ℤ)) wR₁
  let wC := enlMap R φ_c z₃.val (σ 0) (σ (Fin.last p)) ee (q + (p : ℤ)) y
  have eL₁ := enl_flag R φ₁ z₁.val (data.units X u) (data.units X u') z₁.closed p q σ y
  have eL₂ := enl_flag R φ₂ z₂.val (data.units X u') (data.units T (faceStratum D.X d u'))
      z₂.closed p q (enlFlag φ₁ σ) wL₁
  have eR₁ := enl_flag R ψ₁ z₁'.val (data.units X u) (data.units T (faceStratum D.X d u))
      z₁'.closed p q σ y
  have eR₂ := enl_flag R ψ₂ z₂'.val (data.units T (faceStratum D.X d u))
      (data.units T (faceStratum D.X d u')) z₂'.closed p q (enlFlag ψ₁ σ) wR₁
  let Dsrc := relDiagram (closedA data X (hs.trans h)) R (data.units X u) (fullSupport _)
  let Dtgt := relDiagram (closedA data T (faceStratum_mono D.X d hs)) R
      (data.units T (faceStratum D.X d u')) (fullSupport _)
  have eL₁' : ((extendMap data X hs h).f q).hom
        (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
          (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn (relDiagram (closedA data X hs) R (data.units X u') (fullSupport _)) p q
        (HA.flagIn _ p (q + (p : ℤ)) (enlFlag φ₁ σ) wL₁) := by
    simpa only [extendMap, φ₁, z₁] using eL₁
  have eL₂' : ((faceCore data d hs).f q).hom
      (HA.flagSumIn (relDiagram (closedA data X hs) R (data.units X u') (fullSupport _)) p q
        (HA.flagIn _ p (q + (p : ℤ)) (enlFlag φ₁ σ) wL₁)) =
      HA.flagSumIn Dtgt p q
        (HA.flagIn Dtgt p (q + (p : ℤ)) (enlFlag φ₂ (enlFlag φ₁ σ)) wL₂) := by
    simpa only [faceCore, faceComponent, φ₂, z₂, wL₂, enlFlag_apply] using eL₂
  have eR₁' : ((faceCore data d (hs.trans h)).f q).hom
        (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
          (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn (relDiagram (closedA data T (faceStratum_mono D.X d (hs.trans h))) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)) p q
        (HA.flagIn _ p (q + (p : ℤ)) (enlFlag ψ₁ σ) wR₁) := by
    simpa only [faceCore, faceComponent, ψ₁, z₁'] using eR₁
  have eR₂' : ((extendMap data T (faceStratum_mono D.X d hs)
        (faceStratum_mono D.X d h)).f q).hom
      (HA.flagSumIn (relDiagram (closedA data T (faceStratum_mono D.X d (hs.trans h))) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)) p q
        (HA.flagIn _ p (q + (p : ℤ)) (enlFlag ψ₁ σ) wR₁)) =
      HA.flagSumIn Dtgt p q
        (HA.flagIn Dtgt p (q + (p : ℤ)) (enlFlag ψ₂ (enlFlag ψ₁ σ)) wR₂) := by
    simpa only [extendMap, ψ₂, z₂', wR₂, enlFlag_apply] using eR₂
  have hL : ((faceCore data d hs).f q).hom
        (((extendMap data X hs h).f q).hom
          (HA.flagSumIn Dsrc p q (HA.flagIn Dsrc p (q + (p : ℤ)) σ y))) =
      HA.flagSumIn Dtgt p q
        (HA.flagIn Dtgt p (q + (p : ℤ)) (enlFlag φ₂ (enlFlag φ₁ σ)) wL₂) := by
    exact (congrArg (((faceCore data d hs).f q).hom) eL₁').trans eL₂'
  have hR : ((extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h)).f q).hom
        (((faceCore data d (hs.trans h)).f q).hom
          (HA.flagSumIn Dsrc p q (HA.flagIn Dsrc p (q + (p : ℤ)) σ y))) =
      HA.flagSumIn Dtgt p q
        (HA.flagIn Dtgt p (q + (p : ℤ)) (enlFlag ψ₂ (enlFlag ψ₁ σ)) wR₂) := by
    exact (congrArg (((extendMap data T (faceStratum_mono D.X d hs)
      (faceStratum_mono D.X d h)).f q).hom) eR₁').trans eR₂'
  have hFlagL : enlFlag φ₂ (enlFlag φ₁ σ) = enlFlag φ_c σ :=
    enlFlag_comp_of_idx φ₁ φ₂ φ_c hidxL σ
  have hFlagR : enlFlag ψ₂ (enlFlag ψ₁ σ) = enlFlag φ_c σ :=
    enlFlag_comp_of_idx ψ₁ ψ₂ φ_c hidxR σ
  have hB1' : HEq wL₂ wC := by
    exact hB1 (σ 0) (σ (Fin.last p)) ee eeL (q + (p : ℤ)) y
  have hB2' : HEq wR₂ wC := by
    exact hB2 (σ 0) (σ (Fin.last p)) ee eeR (q + (p : ℤ)) y
  refine (hL.trans (flag_congr R Dtgt p q hFlagL wL₂ wC hB1')).trans ?_
  exact (flag_congr R Dtgt p q hFlagR wR₂ wC hB2').symm.trans hR.symm

/-- §7.3: the face maps commute with the atlas enlargements, given the composite bundle. -/
theorem faceExtendComm_of_bundle :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u),
      FaceExtendCompositeBundle data d hs h →
      AugmentedFlow.extendMap data X hs h ≫ AugmentedFlow.faceVirtual data d hs =
        AugmentedFlow.faceVirtual data d (hs.trans h) ≫
          AugmentedFlow.extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h) := by
  intro Z P D A _ R _ data T X d s u' u hs h hB
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
    (fullSupport _)) q _ _ ?_
  intro p σ y
  change (faceSignValue : ℤ) • ((faceCore data d hs).f q).hom
      (((extendMap data X hs h).f q).hom
        (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
          (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y))) =
    ((extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h)).f q).hom
      ((faceSignValue : ℤ) • ((faceCore data d (hs.trans h)).f q).hom
        (HA.flagSumIn (relDiagram (closedA data X (hs.trans h)) R (data.units X u)
          (fullSupport _)) p q (HA.flagIn _ p (q + (p : ℤ)) σ y)))
  rw [map_zsmul]
  exact congrArg ((faceSignValue : ℤ) • ·)
    (core_flag_comm data d hs h hB q p σ y)

end FaceExtendReduce
end ImplicitAtlas.Full.FA.AugmentedCoherence
