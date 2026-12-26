import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic

/-!
Pardon, arXiv:1309.2370v6, (4.2.7), (4.2.12) and Definition 4.2.4: the obstruction pushforward
and the fundamental class of the obstruction space are unchanged under the identification of the
subatlases `(A|_T)|_{S'}` and `A|_S`.
-/
open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Abstract

variable (R : Type) [CommRing R]

theorem map_postcomp (d m : ℤ) {C D E : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D)
    (g : D ⟶ E) :
    Offset.map d m f ≫ (HA.regradeFunctor R m).map g = Offset.map d m (f ≫ g) := by
  apply HomologicalComplex.Hom.ext
  funext q
  change Offset.component d m f q ≫ (HomologicalComplex.extendMap g (chainIndex m)).f q =
    Offset.component d m (f ≫ g) q
  by_cases h : q ≤ m
  · unfold Offset.component
    rw [dif_pos h, dif_pos h,
      HomologicalComplex.extendMap_f g (chainIndex m) (Offset.targetEq m h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.comp_f]
  · exact (HA.regrade_isZero_of_lt R m q E (by omega)).eq_of_tgt _ _

theorem offset_natural (d : ℤ) {e e' : ℕ} (he : e = e')
    {C D C' D' : ChainComplex (ModuleCat.{0} R) ℕ} (t : C ⟶ D) (o : C ⟶ C') (o' : D ⟶ D')
    (u : C' ⟶ D') (sq : t ≫ o' = o ≫ u) (ht : d + (e : ℤ) = d + (e' : ℤ)) :
    Offset.translateMap d ((HA.regradeFunctor R (d + (e : ℤ))).map t ≫
          eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj D) ht)) ≫
        Offset.map d (e' : ℤ) o' =
      Offset.map d (e : ℤ) o ≫ (HA.regradeFunctor R (e : ℤ)).map u ≫
        eqToHom (congrArg (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj D') he) := by
  subst he
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, Offset.map_precomp, sq,
    map_postcomp]

theorem top_natural {N N' : ℕ} (hN : N = N') {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : C ⟶ D) (h1 : (chainIndex (N : ℤ)).f N = 0) (h2 : (chainIndex (N' : ℤ)).f N' = 0)
    (x : C.homology N) (y : D.homology N')
    (hy : HEq y ((HomologicalComplex.homologyMap f N).hom x)) :
    (HomologicalComplex.homologyMap ((HA.regradeFunctor R (N : ℤ)).map f ≫
          eqToHom (congrArg (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj D) hN)) 0).hom
        ((C.extendHomologyIso (chainIndex (N : ℤ)) h1).inv.hom x) =
      (D.extendHomologyIso (chainIndex (N' : ℤ)) h2).inv.hom y := by
  have key := ext_inv_natural R (congrArg (fun k : ℕ => (k : ℤ)) hN) f N h1
    (by subst hN; exact h2)
  subst hN
  obtain rfl := eq_of_heq hy
  exact congrArg (fun g => g.hom x) key

theorem castX_castX {C : HA.ComplexOf R} {a b : ℤ} (h : a = b) (h' : b = a) (z : C.X a) :
    HA.castX C h' (HA.castX C h z) = z := by
  subst h
  rfl

theorem castX_map {C D : HA.ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (z : C.X a) :
    (f.f b).hom (HA.castX C h z) = HA.castX D h ((f.f a).hom z) := by
  subst h
  rfl

theorem flag_vertex {S : Type} [PartialOrder S] [Fintype S] [DecidableEq S] (F : HA.Diagram R S) (s : S) (q : ℤ)
    (z : (HA.flagValue F (HA.vertexFlag s)).X (q + ((0 : ℕ) : ℤ))) (h : q + ((0 : ℕ) : ℤ) = q) :
    HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) z) =
      ((HA.vertexIncl F s).f q).hom (HA.castX (F.obj s s le_rfl) h z) := by
  change _ = HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s)
    (HA.castX (HA.flagValue F (HA.vertexFlag s)) h.symm (HA.castX (F.obj s s le_rfl) h z)))
  exact congrArg (fun w => HA.flagSumIn F 0 q
    (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) w)) (castX_castX R h h.symm z).symm

end Abstract

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas X κ d} (φ : AtlasMap P Q) (hs : SuppIff φ)
  (R : Type) [CommRing R]

theorem obstruction_natural (I : Finset ι) :
    twisted φ hs R I I (fullSupport X) ≫
        twistedObstruction Q R (φ.intervalEmb I) (φ.intervalEmb I) =
      twistedObstruction P R I I ≫ vectorChainsTransport (finU φ) R := by
  unfold twisted twistedObstruction vectorChainsTransport
  apply fixedTransport_natural
  unfold raw rawObstruction originPairIso
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl
  exact obsMapC_mapsTo (finU φ)

theorem partialPush_natural (I : Finset ι) :
    Offset.translateMap d (part φ hs R I I (fullSupport X)) ≫
        ImplicitAtlas.Full.VA.partialPush Q R (φ.intervalEmb I) (φ.intervalEmb I) =
      ImplicitAtlas.Full.VA.partialPush P R I I ≫ vectorTransport (finU φ) R :=
  offset_natural R d (dimE_eq (finU φ)) (twisted φ hs R I I (fullSupport X))
    (twistedObstruction P R I I) (twistedObstruction Q R (φ.intervalEmb I) (φ.intervalEmb I))
    (vectorChainsTransport (finU φ) R) (obstruction_natural φ hs R I) φ.total_eq

variable (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

theorem phi_flag (Z : KSet X) (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram P R hP Z) σ).X (q + (p : ℤ))) :
    (((phi φ hs R hP hQ).app Z).f q).hom
        (HA.flagSumIn (relDiagram P R hP Z) p q
          (HA.flagIn (relDiagram P R hP Z) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram Q R hQ Z) p q
        (HA.flagIn (relDiagram Q R hQ Z) p (q + (p : ℤ))
          (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ)
          (((part φ hs R (σ 0) (σ (Fin.last p)) Z).f (q + (p : ℤ))).hom x)) := by
  change reindexSum φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z) q
    (HA.flagSumMap (diagHom φ hs R hP hQ Z) q
      (HA.flagSumIn (relDiagram P R hP Z) p q
        (HA.flagIn (relDiagram P R hP Z) p (q + (p : ℤ)) σ x))) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rfl

theorem virtualPush_natural :
    Offset.translateMap d ((phi φ hs R hP hQ).app (fullSupport X)) ≫ ImplicitAtlas.Full.VA.virtualPush Q R hQ =
      ImplicitAtlas.Full.VA.virtualPush P R hP ≫ vectorTransport (finU φ) R := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((ImplicitAtlas.Full.VA.virtualPush Q R hQ).f q).hom
      ((((phi φ hs R hP hQ).app (fullSupport X)).f (d + q)).hom x) =
    ((vectorTransport (finU φ) R).f q).hom (((ImplicitAtlas.Full.VA.virtualPush P R hP).f q).hom x)
  refine ImplicitAtlas.Full.VA.flagSum_induction (relDiagram P R hP (fullSupport X)) (d + q)
    (P := fun x => ((ImplicitAtlas.Full.VA.virtualPush Q R hQ).f q).hom
        ((((phi φ hs R hP hQ).app (fullSupport X)).f (d + q)).hom x) =
      ((vectorTransport (finU φ) R).f q).hom (((ImplicitAtlas.Full.VA.virtualPush P R hP).f q).hom x)) ?_ ?_ ?_ x
  · beta_reduce
    simp only [map_zero]
  · intro a b ha hb
    beta_reduce at ha hb ⊢
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  · intro p σ z
    beta_reduce
    rw [phi_flag]
    match p, σ, z with
    | p + 1, σ, z =>
      erw [ImplicitAtlas.Full.VA.virtualPush_positive Q R hQ q p, ImplicitAtlas.Full.VA.virtualPush_positive P R hP q p, map_zero]
    | 0, σ, z =>
      obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I :=
        ⟨σ 0, RelEmbedding.ext fun i => by rw [Fin.eq_zero i]; rfl⟩
      have h0 : d + q + ((0 : ℕ) : ℤ) = d + q := by simp
      set w := HA.castX ((relDiagram P R hP (fullSupport X)).obj I I le_rfl) h0 z with hw
      have e1 := flag_vertex R (relDiagram P R hP (fullSupport X)) I (d + q) z h0
      have e2 : HA.flagSumIn (relDiagram Q R hQ (fullSupport X)) 0 (d + q)
            (HA.flagIn (relDiagram Q R hQ (fullSupport X)) 0 (d + q + ((0 : ℕ) : ℤ))
              (pushFlag φ.intervalEmb φ.intervalEmb.strictMono (HA.vertexFlag I))
              (((part φ hs R I I (fullSupport X)).f (d + q + ((0 : ℕ) : ℤ))).hom z)) =
          ((HA.vertexIncl (relDiagram Q R hQ (fullSupport X)) (φ.intervalEmb I)).f (d + q)).hom
            (((part φ hs R I I (fullSupport X)).f (d + q)).hom w) := by
        refine (flag_vertex R (relDiagram Q R hQ (fullSupport X)) (φ.intervalEmb I) (d + q)
          (((part φ hs R I I (fullSupport X)).f (d + q + ((0 : ℕ) : ℤ))).hom z) h0).trans ?_
        exact congrArg
          (((HA.vertexIncl (relDiagram Q R hQ (fullSupport X)) (φ.intervalEmb I)).f (d + q)).hom)
          (castX_map R (part φ hs R I I (fullSupport X)) h0 z).symm
      have vQ := congrArg (fun f => (f.f q).hom
          (((part φ hs R I I (fullSupport X)).f (d + q)).hom w))
        (ImplicitAtlas.Full.VA.virtualPush_vertex Q R hQ (φ.intervalEmb I))
      have vP := congrArg (fun f => (f.f q).hom w) (ImplicitAtlas.Full.VA.virtualPush_vertex P R hP I)
      have hwt : transitionWeight Q.lab R hQ (φ.intervalEmb I) ∅ =
          transitionWeight P.lab R hP I ∅ :=
        (transitionWeight_transport φ R hP hQ I ∅ _ ∅ (φ.mem_intervalEmb I)
          (fun a => by simp)).symm
      have pn := congrArg (fun f => (f.f q).hom w) (partialPush_natural φ hs R I)
      refine (congrArg (((ImplicitAtlas.Full.VA.virtualPush Q R hQ).f q).hom) e2).trans (vQ.trans ?_)
      refine Eq.trans ?_
        (congrArg (((vectorTransport (finU φ) R).f q).hom)
          (vP.symm.trans (congrArg (((ImplicitAtlas.Full.VA.virtualPush P R hP).f q).hom) e1.symm)))
      change transitionWeight Q.lab R hQ (φ.intervalEmb I) ∅ •
          ((ImplicitAtlas.Full.VA.partialPush Q R (φ.intervalEmb I) (φ.intervalEmb I)).f q).hom
            (((part φ hs R I I (fullSupport X)).f (d + q)).hom w) =
        ((vectorTransport (finU φ) R).f q).hom
          (transitionWeight P.lab R hP I ∅ • ((ImplicitAtlas.Full.VA.partialPush P R I I).f q).hom w)
      rw [hwt]
      erw [map_smul]
      exact congrArg (fun m => transitionWeight P.lab R hP I ∅ • m) pn

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional in
theorem virtualPushClass_natural
    (x : ((virtualRel P R hP).obj (fullSupport X)).homology d) :
    ImplicitAtlas.Full.VA.virtualPushClass Q R hQ
        ((HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app (fullSupport X)) d).hom x) =
      (HomologicalComplex.homologyMap (vectorTransport (finU φ) R) 0).hom
        (ImplicitAtlas.Full.VA.virtualPushClass P R hP x) := by
  have key : (translateHomologyIso ((virtualRel P R hP).obj (fullSupport X)) d).inv ≫
        HomologicalComplex.homologyMap
          (Offset.translateMap d ((phi φ hs R hP hQ).app (fullSupport X))) 0 =
      HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app (fullSupport X)) d ≫
        (translateHomologyIso ((virtualRel Q R hQ).obj (fullSupport X)) d).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact Shc.translate_natural R ((phi φ hs R hP hQ).app (fullSupport X)) d
  have h2 : HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app (fullSupport X)) d ≫
        (translateHomologyIso ((virtualRel Q R hQ).obj (fullSupport X)) d).inv ≫
          HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush Q R hQ) 0 =
      ((translateHomologyIso ((virtualRel P R hP).obj (fullSupport X)) d).inv ≫
          HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush P R hP) 0) ≫
        HomologicalComplex.homologyMap (vectorTransport (finU φ) R) 0 := by
    rw [← Category.assoc, ← key, Category.assoc, Category.assoc,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      virtualPush_natural]
  exact congrArg (fun g => g.hom x) h2

theorem vectorEval_natural (w : GA.ObsLine P.lab Finset.univ R) :
    vectorChainsTransport (finU φ) R ≫
        ImplicitAtlas.Full.VA.vectorEval R Q.lab Finset.univ ((obsLineIso (finU φ) R).hom w) =
      ImplicitAtlas.Full.VA.vectorEval R P.lab Finset.univ w ≫ (originPairIso R (obsEq (finU φ))).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact twist_eval (finU φ) R (originPairIso R (obsEq (finU φ))).hom w n
    (fixedVal R P.lab Finset.univ _ (vectorAction R P.lab Finset.univ) n z)

/-- The fundamental class of the obstruction space is preserved. -/
theorem fundamental_natural
    (x : (vectorChains R P.lab Finset.univ).homology (GA.dimE P.lab Finset.univ))
    (hx : ImplicitAtlas.Full.VA.IsVectorFundamental R P.lab Finset.univ x) :
    ImplicitAtlas.Full.VA.IsVectorFundamental R Q.lab Finset.univ
      ((eqToHom (congrArg (fun k => (vectorChains R Q.lab Finset.univ).homology k)
          (dimE_eq (finU φ)))).hom
        ((HomologicalComplex.homologyMap (vectorChainsTransport (finU φ) R)
          (GA.dimE P.lab Finset.univ)).hom x)) := by
  intro v
  obtain ⟨w, rfl⟩ : ∃ w, v = (obsLineIso (finU φ) R).hom w :=
    ⟨(obsLineIso (finU φ) R).inv v, ((obsLineIso (finU φ) R).toLinearEquiv.apply_symm_apply v).symm⟩
  have gen : ∀ (m : ℕ) (hm : GA.dimE P.lab Finset.univ = m),
      (HomologicalComplex.homologyMap
          (ImplicitAtlas.Full.VA.vectorEval R Q.lab Finset.univ ((obsLineIso (finU φ) R).hom w)) m).hom
          ((eqToHom (congrArg (fun k => (vectorChains R Q.lab Finset.univ).homology k) hm)).hom
            ((HomologicalComplex.homologyMap (vectorChainsTransport (finU φ) R)
              (GA.dimE P.lab Finset.univ)).hom x)) =
        (eqToHom (congrArg (fun k => (vectorPair R Q.lab Finset.univ).homology k) hm)).hom
          ((HomologicalComplex.homologyMap (originPairIso R (obsEq (finU φ))).hom
              (GA.dimE P.lab Finset.univ)).hom
            ((HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.vectorEval R P.lab Finset.univ w)
              (GA.dimE P.lab Finset.univ)).hom x)) := by
    intro m hm
    subst hm
    have h := congrArg (fun g : vectorChains R P.lab Finset.univ ⟶
        vectorPair R Q.lab Finset.univ =>
      (HomologicalComplex.homologyMap g (GA.dimE P.lab Finset.univ)).hom x)
      (vectorEval_natural φ R w)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact h
  refine (gen _ (dimE_eq (finU φ))).trans ?_
  rw [hx w]
  unfold obsLineIso
  rfl

theorem obstructionTrace_natural
    (τ : (vectorMinus R Q.lab Finset.univ).homology 0 →ₗ[R] R)
    (hτ : ImplicitAtlas.Full.VA.IsObstructionTrace R Q.lab τ) :
    ImplicitAtlas.Full.VA.IsObstructionTrace R P.lab
      (τ ∘ₗ (HomologicalComplex.homologyMap (vectorTransport (finU φ) R) 0).hom) := by
  intro x hx
  have h := hτ _ (fundamental_natural φ R x hx)
  refine Eq.trans (congrArg τ ?_) h
  exact top_natural R (dimE_eq (finU φ)) (vectorChainsTransport (finU φ) R)
    (ImplicitAtlas.Full.VA.vector_top_index P.lab) (ImplicitAtlas.Full.VA.vector_top_index Q.lab) x _ (heq_eqToHom _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
end
