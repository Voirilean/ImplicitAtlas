import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Slice

/-!
Forward transport of the relative virtual cochains along a map of implicit atlases over a
homeomorphism of the base spaces (Pardon, arXiv:1309.2370v6, Lemma 4.3.2). Unlike
`AugAction.Iso` the regular loci are only required to be preserved in the forward direction.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- A map of atlases over a homeomorphism `σ` of the base spaces which reflects footprints. -/
structure Fwd {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] {d e : ℤ} (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e)
    extends AtlasMap P Q where
  σ : X ≃ₜ Y
  foot_of : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K) (J : Finset ι)
    (L : Finset κ) (h' : ∀ a, a ∈ J ↔ idx a ∈ L) (y : P.charts.space J) (x : P.charts.space I),
    GA.Foot Q.transitions K L (chart J L h' y) (chart I K h x) →
      GA.Foot P.transitions I J y x
  base : ∀ (h : ∀ a, a ∈ (∅ : Finset ι) ↔ idx a ∈ (∅ : Finset κ)) (x : X),
    chart ∅ ∅ h (P.base x) = Q.base (σ x)

section Rel

variable {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}

/-- Reflection of footprints follows from injectivity of the chart maps. -/
theorem foot_of_injective (φ : AtlasMap P Q)
    (hinj : ∀ I K h, Function.Injective (φ.chart I K h))
    (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (J : Finset ι)
    (L : Finset κ) (h' : ∀ a, a ∈ J ↔ φ.idx a ∈ L) (y : P.charts.space J) (x : P.charts.space I)
    (hf : GA.Foot Q.transitions K L (φ.chart J L h' y) (φ.chart I K h x)) :
    GA.Foot P.transitions I J y x := by
  have hKL : K ⊆ L := hf.choose
  have hIJ : I ⊆ J := fun a ha => (h' a).2 (hKL ((h a).1 ha))
  have hz : y ∈ GA.extraZero P.charts I J := by
    intro a ha
    have hK : φ.idx a.val ∉ K := fun hk => ha ((h a.val).2 hk)
    have hc : Q.charts.coord L (memEquiv φ.idx J L h' a) (φ.chart J L h' y) = 0 :=
      GA.Foot.mem_extraZero Q.transitions hf _ hK
    rw [φ.chart_coord] at hc
    exact (φ.obs a.val).map_eq_zero_iff.mp hc
  have hp : GA.Foot P.transitions I J y (P.transitions.psi I J hIJ ⟨y, hz⟩).val :=
    ⟨hIJ, hz, rfl⟩
  have hq := φ.chart_foot I K h J L h' _ _ hp
  have := hinj I K h (Full.VA.foot_unique Q hq hf)
  rwa [this] at hp

variable (Φ : Fwd P Q)

/-- The index image of an interval. -/
abbrev emb (I : Finset ι) : Finset κ := Φ.toAtlasMap.intervalEmb I

theorem memEmb (I : Finset ι) (a : ι) : a ∈ I ↔ Φ.idx a ∈ emb Φ I :=
  Φ.toAtlasMap.mem_intervalEmb I a

theorem memEmpty (a : ι) : a ∈ (∅ : Finset ι) ↔ Φ.idx a ∈ (∅ : Finset κ) := by simp

theorem emb_surj (K : Finset κ) : ∃ I : Finset ι, K = emb Φ I := by
  refine ⟨K.map Φ.idx.symm.toEmbedding, ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := Φ.idx.surjective b
  rw [← memEmb, Finset.mem_map]
  constructor
  · intro h
    exact ⟨Φ.idx a, h, Φ.idx.symm_apply_apply a⟩
  · rintro ⟨c, hc, h⟩
    rw [← h]
    exact (show Φ.idx (Φ.idx.symm c) = c from Φ.idx.apply_symm_apply c).symm ▸ hc

/-- The map of deformation spaces over the induced map of intervals. -/
abbrev dmap (I J : Finset ι) :
    C(↥(deform P I J), ↥(deform Q (emb Φ I) (emb Φ J))) :=
  deformTo Φ.toAtlasMap I J (emb Φ I) (emb Φ J) (memEmb Φ I) (memEmb Φ J)


/-- Compacta corresponding under `σ`. -/
def Corr (Z : KSet X) (Z' : KSet Y) : Prop := ∀ x, Φ.σ x ∈ Z'.1 ↔ x ∈ Z.1

theorem supp_iff (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (p : ↥(deform P I J)) :
    dmap Φ I J p ∈ supp Q (emb Φ I) (emb Φ J) Z' ↔ p ∈ supp P I J Z := by
  have hE := memEmpty Φ
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  constructor
  · rintro ⟨h0, y, hy, hf⟩
    have hy' : Φ.σ (Φ.σ.symm y) = y := Φ.σ.apply_symm_apply y
    refine ⟨(obsEq _).map_eq_zero_iff.mp h0, Φ.σ.symm y, (hZ _).mp (by rw [hy']; exact hy), ?_⟩
    rw [← hy', ← Φ.base hE] at hf
    exact Φ.foot_of ∅ ∅ hE J (emb Φ J) (memEmb Φ J) _ _ hf
  · rintro ⟨h0, x, hx, hf⟩
    refine ⟨by rw [h0, map_zero], Φ.σ x, (hZ x).mpr hx, ?_⟩
    rw [← Φ.base hE]
    exact Φ.chart_foot ∅ ∅ hE J (emb Φ J) (memEmb Φ J) _ _ hf

variable (R : Type) [CommRing R]

/-- The map of relative singular chains. -/
def raw (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.singularPair R (supp P I J Z)ᶜ ⟶ HA.singularPair R (supp Q (emb Φ I) (emb Φ J) Z')ᶜ :=
  HA.pairMap R _ _ (dmap Φ I J) (fun p hp hq => hp ((supp_iff Φ I J Z Z' hZ p).1 hq))

theorem raw_equivariant (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (g : GA.Gamma P.lab Finset.univ) :
    deformChainAct P R I J Z g ≫ raw Φ R I J Z Z' hZ =
      raw Φ R I J Z Z' hZ ≫ deformChainAct Q R (emb Φ I) (emb Φ J) Z'
        (gamEq (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) g) := by
  unfold deformChainAct raw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (deformTo_act Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J) g)


/-- The map of invariant twisted chains. -/
def twisted (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    twistedChains P R I J Z ⟶ twistedChains Q R (emb Φ I) (emb Φ J) Z' :=
  fixedTransport (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) R _
    (deformChainAct P R I J Z) _ (deformChainAct Q R (emb Φ I) (emb Φ J) Z')
    (raw Φ R I J Z Z' hZ) (raw_equivariant Φ R I J Z Z' hZ)


theorem twisted_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    twisted Φ R I J K K' hK ≫ twistedRestrict Q R (emb Φ I) (emb Φ J) K' L' h' =
      twistedRestrict P R I J K L h ≫ twisted Φ R I J L L' hL := by
  unfold twisted twistedRestrict
  apply fixedTransport_natural
  unfold raw rawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem twisted_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    twisted Φ R I J Z Z' hZ ≫
        twistedTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
          (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z' =
      twistedTransfer P R I J a b c Z ≫ twisted Φ R I' J' Z Z' hZ := by
  unfold twisted twistedTransfer
  apply fixedTransport_natural
  unfold raw rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => (deformTo_deformMap Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J)
      (memEmb Φ I') (memEmb Φ J') a b c _ _ _ p).symm)

/-- The map of relative partial virtual cochains. -/
def part (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (partialRel P R I J).obj Z ⟶ (partialRel Q R (emb Φ I) (emb Φ J)).obj Z' :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map (twisted Φ R I J Z Z' hZ) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (twistedChains Q R (emb Φ I) (emb Φ J) Z')) Φ.toAtlasMap.total_eq)


theorem part_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (partialRel P R I J).res K L h ≫ part Φ R I J L L' hL =
      part Φ R I J K K' hK ≫ (partialRel Q R (emb Φ I) (emb Φ J)).res K' L' h' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_restrict Φ R I J K L h K' L' h' hK hL)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (twistedRestrict Q R (emb Φ I) (emb Φ J) K' L' h') Φ.toAtlasMap.total_eq
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (emb Φ I) (emb Φ J) L')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted Φ R I J K K' hK) ≫ m) e2

theorem part_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (relTransfer P R I J a b c).app Z ≫ part Φ R I' J' Z Z' hZ =
      part Φ R I J Z Z' hZ ≫ (relTransfer Q R (emb Φ I) (emb Φ J)
        (Φ.toAtlasMap.intervalEmb.monotone a) (Φ.toAtlasMap.intervalEmb.monotone b)
        (Φ.toAtlasMap.intervalEmb.monotone c)).app Z' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_transfer Φ R I J a b c Z Z' hZ)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (twistedTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
      (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z')
    Φ.toAtlasMap.total_eq
  rw [relTransfer_app, relTransfer_app]
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (emb Φ I') (emb Φ J') Z')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted Φ R I J Z Z' hZ) ≫ m) e2

variable (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

/-- The morphism of normalized interval diagrams. -/
def diagHom (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.DiagramHom (relDiagram P R hP Z)
      (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
        (relDiagram Q R hQ Z')) where
  app I J _ := part Φ R I J Z Z' hZ
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (relTransfer P R I J l i r).app Z) ≫
        part Φ R I' J' Z Z' hZ =
      part Φ R I J Z Z' hZ ≫
        (transitionWeight Q.lab R hQ (emb Φ J) (emb Φ J') •
          (relTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone l)
            (Φ.toAtlasMap.intervalEmb.monotone i) (Φ.toAtlasMap.intervalEmb.monotone r)).app Z')
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport Φ.toAtlasMap R hP hQ J J' _ _ (memEmb Φ J) (memEmb Φ J'),
      part_transfer Φ R I J l i r Z Z' hZ]

/-- The map of relative virtual cochains over corresponding compacta. -/
def phiZ (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (virtualRel P R hP).obj Z ⟶ (virtualRel Q R hQ).obj Z' :=
  HA.totalMap (diagHom Φ R hP hQ Z Z' hZ) ≫
    reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
      (relDiagram Q R hQ Z')

theorem phiZ_res (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y) (h' : L'.1 ⊆ K'.1)
    (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (virtualRel P R hP).res K L h ≫ phiZ Φ R hP hQ L L' hL =
      phiZ Φ R hP hQ K K' hK ≫ (virtualRel Q R hQ).res K' L' h' := by
  have hsq : HA.DiagramHom.comp (relDiagramRes P R hP K L h) (diagHom Φ R hP hQ L L' hL) =
      HA.DiagramHom.comp (diagHom Φ R hP hQ K K' hK)
        (comapHom Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagramRes Q R hQ K' L' h')) :=
    HA.DiagramHom.ext _ _ fun I J _ => part_restrict Φ R I J K L h K' L' h' hK hL
  change HA.totalMap (relDiagramRes P R hP K L h) ≫
      HA.totalMap (diagHom Φ R hP hQ L L' hL) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ L') =
    (HA.totalMap (diagHom Φ R hP hQ K K' hK) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ K')) ≫
      HA.totalMap (relDiagramRes Q R hQ K' L' h')
  rw [← Category.assoc, ← HA.totalMap_comp, hsq, HA.totalMap_comp, Category.assoc,
    Category.assoc, reindexTotal_natural]

theorem vertex_reindex (G : HA.Diagram R (Finset κ)) (I : Finset ι) :
    HA.vertexIncl (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G) I ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G =
      HA.vertexIncl G (emb Φ I) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show reindexSum Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G q
      (HA.vertexInclAux _ I q x) = HA.vertexInclAux G (emb Φ I) q x
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [reindexSum_in, reindexColumn_in]
  have hv : pushFlag Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
      (HA.vertexFlag I) = HA.vertexFlag (emb Φ I) := DFunLike.ext _ _ fun _ => rfl
  have key : ∀ (σ τ : HA.BarFlag (Finset κ) 0) (e : σ = τ) (m : ℤ)
      (z : (HA.flagValue G σ).X m) (w : (HA.flagValue G τ).X m), HEq z w →
      HA.flagIn G 0 m σ z = HA.flagIn G 0 m τ w := by
    intro σ τ e m z w h
    subst e
    rw [eq_of_heq h]
  exact congrArg (HA.flagSumIn G 0 q) (key _ _ hv _ _ _ HEq.rfl)

theorem phiZ_vertex (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') (I : Finset ι) :
    HA.vertexIncl (relDiagram P R hP Z) I ≫ phiZ Φ R hP hQ Z Z' hZ =
      part Φ R I I Z Z' hZ ≫ HA.vertexIncl (relDiagram Q R hQ Z') (emb Φ I) := by
  have h1 : HA.vertexIncl (relDiagram P R hP Z) I ≫ HA.totalMap (diagHom Φ R hP hQ Z Z' hZ) =
      part Φ R I I Z Z' hZ ≫ HA.vertexIncl
        (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ Z')) I :=
    (HA.vertexIncl_naturality (diagHom Φ R hP hQ Z Z' hZ) I).symm
  unfold phiZ
  rw [← Category.assoc, h1, Category.assoc, vertex_reindex]


end Rel

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

end
