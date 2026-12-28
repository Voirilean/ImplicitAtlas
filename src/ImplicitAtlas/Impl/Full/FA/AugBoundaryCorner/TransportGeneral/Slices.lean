import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Forward

/-!
Transport of the diagonal slices, of the evaluation of orientation lines on twisted slice chains,
and of the orientation cross product along a forward map of atlases.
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

section Slice

variable {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
  (Φ : Fwd P Q)

theorem mem_compl_emb (I : Finset ι) (a : ι) :
    a ∈ Finset.univ \ I ↔ Φ.idx a ∈ Finset.univ \ emb Φ I := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ← memEmb Φ]

/-- The labels of an interval. -/
abbrev finI (I : Finset ι) : FinIso P.lab I Q.lab (emb Φ I) :=
  Φ.toAtlasMap.fin I (emb Φ I) (memEmb Φ I)

/-- The complementary labels. -/
abbrev finC (I : Finset ι) :
    FinIso P.lab (Finset.univ \ I) Q.lab (Finset.univ \ emb Φ I) :=
  Φ.toAtlasMap.fin _ _ (mem_compl_emb Φ I)

/-- All labels. -/
abbrev finU : FinIso P.lab Finset.univ Q.lab Finset.univ :=
  Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ

/-- The map of regular loci. -/
def regMap (I : Finset ι) : C(P.Regular I, Q.Regular (emb Φ I)) :=
  ⟨fun y => ⟨Φ.chart I _ (memEmb Φ I) y.val, Φ.chart_reg I _ _ y.val y.property⟩,
    Continuous.subtype_mk ((Φ.chart I _ _).continuous.comp continuous_subtype_val) _⟩

/-- The map of diagonal slices. -/
def sliceIncl (I : Finset ι) : C(SliceSpace P I, SliceSpace Q (emb Φ I)) :=
  ContinuousMap.prodMap (regMap Φ I) (obsMapC (finC Φ I))

theorem slice_dmap (I : Finset ι) (m : SliceSpace P I) :
    sliceMap Q (emb Φ I) (sliceIncl Φ I m) = dmap Φ I I (sliceMap P I m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext b
    obtain ⟨a, rfl⟩ := (finU Φ).idx.surjective b
    refine Eq.trans ?_ (obsEq_apply (finU Φ) (sliceVec P I m.1 m.2) a).symm
    show sliceVec Q (emb Φ I) (regMap Φ I m.1) (obsEq (finC Φ I) m.2) ((finU Φ).idx a) =
      Φ.obs a.val (sliceVec P I m.1 m.2 a)
    unfold sliceVec
    by_cases ha : a.val ∈ I
    · have hb : Φ.idx a.val ∈ emb Φ I := (memEmb Φ I a.val).1 ha
      rw [dif_pos ha]
      refine (dif_pos hb).trans ?_
      exact Φ.chart_coord I _ (memEmb Φ I) ⟨a.val, ha⟩ m.1.val
    · have hb : Φ.idx a.val ∉ emb Φ I := fun h => ha ((memEmb Φ I a.val).2 h)
      rw [dif_neg ha]
      refine (dif_neg hb).trans ?_
      exact obsEq_apply (finC Φ I) m.2
        ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩
  · funext b
    obtain ⟨a, rfl⟩ := Φ.idx.surjective b
    show sliceTime (emb Φ I) (Φ.idx a) = sliceTime I (Φ.idx.symm (Φ.idx a))
    rw [Φ.idx.symm_apply_apply]
    unfold sliceTime
    exact if_congr (memEmb Φ I a).symm rfl rfl

variable (R : Type) [CommRing R]

theorem slice_supp (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (m : SliceSpace P I) :
    sliceIncl Φ I m ∈ sliceSupport Q (emb Φ I) Z' ↔ m ∈ sliceSupport P I Z := by
  show sliceMap Q (emb Φ I) (sliceIncl Φ I m) ∈ supp Q (emb Φ I) (emb Φ I) Z' ↔
    sliceMap P I m ∈ supp P I I Z
  rw [slice_dmap]
  exact supp_iff Φ I I Z Z' hZ _

def sliceRaw (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.singularPair R (sliceSupport P I Z)ᶜ ⟶
      HA.singularPair R (sliceSupport Q (emb Φ I) Z')ᶜ :=
  HA.pairMap R _ _ (sliceIncl Φ I) (fun m hm h => hm ((slice_supp Φ I Z Z' hZ m).1 h))

theorem sliceIncl_act (I : Finset ι) (g : GA.Gamma P.lab Finset.univ) (m : SliceSpace P I) :
    sliceIncl Φ I (sliceAct P I g m) =
      sliceAct Q (emb Φ I) (gamEq (finU Φ) g) (sliceIncl Φ I m) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show Φ.chart I _ (memEmb Φ I)
        (P.charts.act I (GA.gammaRes P.lab (Finset.subset_univ I) g) m.1.val) =
      Q.charts.act (emb Φ I)
        (GA.gammaRes Q.lab (Finset.subset_univ (emb Φ I)) (gamEq (finU Φ) g))
        (Φ.chart I _ (memEmb Φ I) m.1.val)
    rw [Φ.chart_act I _ (memEmb Φ I), gamEq_gammaRes]
  · have hg : gamEq (finC Φ I) (GA.gammaRes P.lab Finset.sdiff_subset g) =
        GA.gammaRes Q.lab Finset.sdiff_subset (gamEq (finU Φ) g) :=
      gamEq_gammaRes Φ.toAtlasMap (Finset.univ \ I) (Finset.univ \ emb Φ I)
        (mem_compl_emb Φ I) g
    show obsEq (finC Φ I) (GA.rhoI P.lab (Finset.univ \ I)
          (GA.gammaRes P.lab Finset.sdiff_subset g) m.2) =
      GA.rhoI Q.lab (Finset.univ \ emb Φ I)
        (GA.gammaRes Q.lab Finset.sdiff_subset (gamEq (finU Φ) g)) (obsEq (finC Φ I) m.2)
    rw [← hg]
    exact (obsEq_rho (finC Φ I) _ _).symm

theorem sliceRaw_equivariant (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (g : GA.Gamma P.lab Finset.univ) :
    sliceChainAct P R I Z g ≫ sliceRaw Φ R I Z Z' hZ =
      sliceRaw Φ R I Z Z' hZ ≫ sliceChainAct Q R (emb Φ I) Z' (gamEq (finU Φ) g) := by
  unfold sliceChainAct sliceRaw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => sliceIncl_act Φ I g m


/-- The map of invariant slice chains. -/
def sliceTw (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    sliceChains P R I Z ⟶ sliceChains Q R (emb Φ I) Z' :=
  fixedTransport (finU Φ) R _ (sliceChainAct P R I Z) _
    (sliceChainAct Q R (emb Φ I) Z') (sliceRaw Φ R I Z Z' hZ)
    (sliceRaw_equivariant Φ R I Z Z' hZ)

theorem slice_natural (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    sliceTw Φ R I Z Z' hZ ≫ sliceChainMap Q R (emb Φ I) Z' =
      sliceChainMap P R I Z ≫ twisted Φ R I I Z Z' hZ := by
  unfold sliceTw sliceChainMap twisted
  apply fixedTransport_natural
  unfold sliceRaw sliceRawMap raw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => slice_dmap Φ I m

theorem eval_natural (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (ω : GA.ObsLine P.lab Finset.univ R)
    (m : SliceSpace P I) (hm : m ∈ sliceSupport P I Z) (m' : SliceSpace Q (emb Φ I))
    (em : sliceIncl Φ I m = m') (hm' : m' ∈ sliceSupport Q (emb Φ I) Z')
    (hfg : Set.MapsTo (sliceIncl Φ I) {m}ᶜ {m'}ᶜ) :
    sliceTw Φ R I Z Z' hZ ≫
        evalChains Q.lab Finset.univ _ (sliceChainAct Q R (emb Φ I) Z')
          ((obsLineIso (finU Φ) R).hom ω) ≫
        toPoint (sliceSupport Q (emb Φ I) Z') m' hm' =
      (evalChains P.lab Finset.univ _ (sliceChainAct P R I Z) ω ≫
          toPoint (sliceSupport P I Z) m hm) ≫
        HA.pairMap R _ _ (sliceIncl Φ I) hfg := by
  subst em
  have e1 : sliceTw Φ R I Z Z' hZ ≫
        evalChains Q.lab Finset.univ _ (sliceChainAct Q R (emb Φ I) Z')
          ((obsLineIso (finU Φ) R).hom ω) =
      evalChains P.lab Finset.univ _ (sliceChainAct P R I Z) ω ≫ sliceRaw Φ R I Z Z' hZ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact twist_eval (finU Φ) R (sliceRaw Φ R I Z Z' hZ) ω n
      (fixedVal R P.lab Finset.univ _ (sliceChainAct P R I Z) n z)
  have e2 : sliceRaw Φ R I Z Z' hZ ≫
        toPoint (sliceSupport Q (emb Φ I) Z') (sliceIncl Φ I m) hm' =
      toPoint (sliceSupport P I Z) m hm ≫ HA.pairMap R _ _ (sliceIncl Φ I) hfg := by
    unfold sliceRaw toPoint
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]

/-! ### The orientation cross product -/

theorem obsDecomposition_natural (uP : GA.NormalProductLaws P R)
    (uQ : GA.NormalProductLaws Q R) (I : Finset ι) (o : GA.ObsLine P.lab Finset.univ R) :
    GA.obsDecomposition Q R uQ (emb Φ I) Finset.univ (Finset.subset_univ _)
        ((obsLineIso (finU Φ) R).hom o) =
      TensorProduct.map (obsLineIso (finI Φ I) R).hom.hom (obsLineIso (finC Φ I) R).hom.hom
        (GA.obsDecomposition P R uP I Finset.univ (Finset.subset_univ I) o) := by
  unfold GA.obsDecomposition
  simp only [LinearEquiv.trans_apply]
  have hc : ∀ w : GA.E P.lab Finset.univ,
      GA.NormalProduct.coordinates Q.lab (Finset.subset_univ (emb Φ I))
          (obsEq (finU Φ) w) =
        (obsEq (finI Φ I)
            (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I) w).1,
          obsEq (finC Φ I)
            (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I) w).2) := by
    intro w
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · obtain ⟨a, rfl⟩ := (finI Φ I).idx.surjective b
      refine Eq.trans ?_ (obsEq_apply (finI Φ I) _ a).symm
      exact obsEq_apply (finU Φ) w ⟨a.val, Finset.mem_univ _⟩
    · obtain ⟨a, rfl⟩ := (finC Φ I).idx.surjective b
      refine Eq.trans ?_ (obsEq_apply (finC Φ I) _ a).symm
      exact obsEq_apply (finU Φ) w ⟨a.val, Finset.mem_univ _⟩
  exact obsAbstract (R := R) uP.leibniz
    (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I))
    (GA.NormalProduct.coordinates Q.lab (Finset.subset_univ (emb Φ I)))
    (obsEq (finU Φ)).toHomeomorph (obsEq (finI Φ I)).toHomeomorph
    (obsEq (finC Φ I)).toHomeomorph hc 0 0 0 0 0 0
    (GA.NormalProduct.coordinates_zero _ (Finset.subset_univ I))
    (GA.NormalProduct.coordinates_zero _ (Finset.subset_univ (emb Φ I)))
    (map_zero (obsEq (finU Φ))) (map_zero (obsEq (finI Φ I))) (map_zero (obsEq (finC Φ I)))
    (GA.dimE P.lab Finset.univ) (GA.dimE P.lab I) (GA.dimE P.lab (Finset.univ \ I))
    (GA.dimE Q.lab Finset.univ) (GA.dimE Q.lab (emb Φ I))
    (GA.dimE Q.lab (Finset.univ \ emb Φ I))
    (GA.NormalProduct.sum_dim _ (Finset.subset_univ I))
    (GA.NormalProduct.sum_dim _ (Finset.subset_univ (emb Φ I)))
    (dimE_eq (finU Φ)) (dimE_eq (finI Φ I)) (dimE_eq (finC Φ I))
    (uP.obs I _ (Finset.subset_univ I)) (uQ.obs _ _ (Finset.subset_univ (emb Φ I)))
    (obsLineIso (finU Φ) R).hom.hom (obsLineIso (finI Φ I) R).hom.hom
    (obsLineIso (finC Φ I) R).hom.hom
    (obsMapC_mapsTo (finU Φ)) (obsMapC_mapsTo (finI Φ I)) (obsMapC_mapsTo (finC Φ I))
    (obsLineIso_heq (finU Φ) R) (obsLineIso_heq (finI Φ I) R) (obsLineIso_heq (finC Φ I) R) o

theorem obsCross_natural (uP : GA.NormalProductLaws P R) (uQ : GA.NormalProductLaws Q R)
    (I : Finset ι) (w : GA.ObsLine P.lab I R) (v : GA.ObsLine P.lab (Finset.univ \ I) R) :
    obsCross Q R uQ (emb Φ I) ((obsLineIso (finI Φ I) R).hom w)
        ((obsLineIso (finC Φ I) R).hom v) =
      (obsLineIso (finU Φ) R).hom (obsCross P R uP I w v) := by
  unfold obsCross
  rw [LinearEquiv.symm_apply_eq, obsDecomposition_natural Φ R uP uQ I,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]

end Slice

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

end
