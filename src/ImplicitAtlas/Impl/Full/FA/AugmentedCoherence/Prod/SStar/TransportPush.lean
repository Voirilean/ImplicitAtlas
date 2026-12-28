import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.Basic

/-!
Compatibility of `VA.virtualPush` (4.2.12) with `virtualTransport`, `extendVirtualRel` (4.2.14)
tensored with a degree-0 cycle, and `faceComponent`, plus congruence of `vectorTransport`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

section Congruence

variable {R : Type} [CommRing R]

theorem finIso_obsEq_eq {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {K : Finset κ} (ψ₁ ψ₂ : FinIso L I M K)
    (hidx : ∀ a : I, ψ₁.idx a = ψ₂.idx a)
    (hobs : ∀ (a : I) (v : L.E a.val), HEq (ψ₁.obs a v) (ψ₂.obs a v)) :
    (obsEq ψ₁ : GA.E L I → GA.E M K) = (obsEq ψ₂ : GA.E L I → GA.E M K) := by
  funext v b
  obtain ⟨a, rfl⟩ := ψ₁.idx.surjective b
  have h1 := obsEq_apply ψ₁ v a
  have h2 := obsEq_apply ψ₂ v a
  have hi : ψ₁.idx a = ψ₂.idx a := hidx a
  have heq_rhs : HEq (obsEq ψ₁ v (ψ₁.idx a)) (obsEq ψ₂ v (ψ₂.idx a)) := by
    rw [h1, h2]
    exact hobs a (v a)
  rw [← hi] at heq_rhs
  exact eq_of_heq heq_rhs

theorem vectorTransport_congr {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {K : Finset κ} (ψ₁ ψ₂ : FinIso L I M K)
    (hidx : ∀ a : I, ψ₁.idx a = ψ₂.idx a)
    (hobs : ∀ (a : I) (v : L.E a.val), HEq (ψ₁.obs a v) (ψ₂.obs a v)) :
    vectorTransport ψ₁ R = vectorTransport ψ₂ R := by
  have heq_fun : (obsEq ψ₁ : GA.E L I → GA.E M K) = (obsEq ψ₂ : GA.E L I → GA.E M K) :=
    finIso_obsEq_eq ψ₁ ψ₂ hidx hobs
  have heq_pair : originPairIso R (obsEq ψ₁) = originPairIso R (obsEq ψ₂) := by
    have hhom : (originPairIso R (obsEq ψ₁)).hom = (originPairIso R (obsEq ψ₂)).hom := by
      dsimp only [originPairIso]
      exact RelativePartial.pairCongr (fun v => congrFun heq_fun v)
    exact Iso.ext hhom
  have hline : obsLineIso ψ₁ R = obsLineIso ψ₂ R := by
    unfold obsLineIso
    rw [heq_pair]
  have hdual : dualObsMap ψ₁ R = dualObsMap ψ₂ R := by
    unfold dualObsMap
    rw [hline]
  have hchains : vectorChainsTransport ψ₁ R = vectorChainsTransport ψ₂ R := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R M K (vectorPair R M K) (vectorAction R M K) n
    change twistMap ψ₁ R _ _ (originPairIso R (obsEq ψ₁)).hom n
        (fixedVal R L I (vectorPair R L I) (vectorAction R L I) n z) =
      twistMap ψ₂ R _ _ (originPairIso R (obsEq ψ₂)).hom n
        (fixedVal R L I (vectorPair R L I) (vectorAction R L I) n z)
    unfold twistMap
    rw [heq_pair, hdual]
  unfold vectorTransport
  rw [hchains]

end Congruence

section TransportPush

variable {R : Type} [CommRing R]

private theorem map_postcomp (d m : ℤ) {C D E : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D)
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

private theorem offset_natural (d : ℤ) {e e' : ℕ} (he : e = e')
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

private theorem castX_castX {C : HA.ComplexOf R} {a b : ℤ} (h : a = b) (h' : b = a) (z : C.X a) :
    HA.castX C h' (HA.castX C h z) = z := by
  subst h
  rfl

private theorem castX_map {C D : HA.ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (z : C.X a) :
    (f.f b).hom (HA.castX C h z) = HA.castX D h ((f.f a).hom z) := by
  subst h
  rfl

private theorem flag_vertex {S : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    (F : HA.Diagram R S) (s : S) (q : ℤ)
    (z : (HA.flagValue F (HA.vertexFlag s)).X (q + ((0 : ℕ) : ℤ))) (h : q + ((0 : ℕ) : ℤ) = q) :
    HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) z) =
      ((HA.vertexIncl F s).f q).hom (HA.castX (F.obj s s le_rfl) h z) := by
  change _ = HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s)
    (HA.castX (HA.flagValue F (HA.vertexFlag s)) h.symm (HA.castX (F.obj s s le_rfl) h z)))
  exact congrArg (fun w => HA.flagSumIn F 0 q
    (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) w)) (castX_castX h h.symm z).symm

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ d} (φ : AtlasMap P Q)

theorem twistedTransport_obstruction (I : Finset ι) :
    twistedTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
        (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R ≫
      twistedObstruction Q R (φ.intervalEmb I) (φ.intervalEmb I) =
    twistedObstruction P R I I ≫ vectorChainsTransport (φ.fin _ _ φ.mem_univ) R := by
  unfold twistedTransport twistedObstruction vectorChainsTransport
  apply fixedTransport_natural
  unfold rawTransport rawObstruction originPairIso
  erw [HA.pairMap_comp, HA.pairMap_comp]
  · exact RelativePartial.pairCongr fun _ => rfl
  · intro v hv h0
    exact hv ((obsEq (φ.fin _ _ φ.mem_univ)).map_eq_zero_iff.mp h0)

theorem partialTransport_push (I : Finset ι) :
    Offset.translateMap d (partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
        (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R) ≫
      VA.partialPush Q R (φ.intervalEmb I) (φ.intervalEmb I) =
    VA.partialPush P R I I ≫ vectorTransport (φ.fin _ _ φ.mem_univ) R :=
  offset_natural d (dimE_eq (φ.fin _ _ φ.mem_univ))
    (twistedTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
      (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R)
    (twistedObstruction P R I I)
    (twistedObstruction Q R (φ.intervalEmb I) (φ.intervalEmb I))
    (vectorChainsTransport (φ.fin _ _ φ.mem_univ) R)
    (twistedTransport_obstruction φ I) φ.total_eq

theorem virtualTransport_flag (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram P R hP (fullSupport X)) σ).X (q + (p : ℤ))) :
    ((virtualTransport φ R hP hQ).f q).hom
        (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
          (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram Q R hQ (fullSupport Y)) p q
        (HA.flagIn (relDiagram Q R hQ (fullSupport Y)) p (q + (p : ℤ))
          (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ)
          (((partialTransport φ (σ 0) (σ (Fin.last p))
            (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last p)))
            (φ.mem_intervalEmb (σ 0)) (φ.mem_intervalEmb (σ (Fin.last p))) R).f
              (q + (p : ℤ))).hom x)) := by
  change reindexSum φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ (fullSupport Y)) q
    (HA.flagSumMap (relDiagramTransport φ R hP hQ) q
      (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
        (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ x))) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rfl

theorem virtualPush_virtualTransport (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    Offset.translateMap d (virtualTransport φ R hP hQ) ≫ VA.virtualPush Q R hQ =
      VA.virtualPush P R hP ≫ vectorTransport (φ.fin _ _ φ.mem_univ) R := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((VA.virtualPush Q R hQ).f q).hom (((virtualTransport φ R hP hQ).f (d + q)).hom x) =
    ((vectorTransport (φ.fin _ _ φ.mem_univ) R).f q).hom (((VA.virtualPush P R hP).f q).hom x)
  refine flagSum_induction (relDiagram P R hP (fullSupport X)) (d + q)
    (P := fun x => ((VA.virtualPush Q R hQ).f q).hom
        (((virtualTransport φ R hP hQ).f (d + q)).hom x) =
      ((vectorTransport (φ.fin _ _ φ.mem_univ) R).f q).hom
        (((VA.virtualPush P R hP).f q).hom x)) ?_ ?_ ?_ x
  · beta_reduce
    simp only [map_zero]
  · intro a b ha hb
    beta_reduce at ha hb ⊢
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  · intro p σ z
    beta_reduce
    rw [virtualTransport_flag]
    match p, σ, z with
    | p + 1, σ, z =>
      erw [VA.virtualPush_positive Q R hQ q p, VA.virtualPush_positive P R hP q p, map_zero]
    | 0, σ, z =>
      obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I :=
        ⟨σ 0, RelEmbedding.ext fun i => by rw [Fin.eq_zero i]; rfl⟩
      have h0 : d + q + ((0 : ℕ) : ℤ) = d + q := by simp
      set w := HA.castX ((relDiagram P R hP (fullSupport X)).obj I I le_rfl) h0 z with hw
      have e1 := flag_vertex (relDiagram P R hP (fullSupport X)) I (d + q) z h0
      have e2 : HA.flagSumIn (relDiagram Q R hQ (fullSupport Y)) 0 (d + q)
            (HA.flagIn (relDiagram Q R hQ (fullSupport Y)) 0 (d + q + ((0 : ℕ) : ℤ))
              (pushFlag φ.intervalEmb φ.intervalEmb.strictMono (HA.vertexFlag I))
              (((partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
                (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R).f (d + q + ((0 : ℕ) : ℤ))).hom z)) =
          ((HA.vertexIncl (relDiagram Q R hQ (fullSupport Y)) (φ.intervalEmb I)).f (d + q)).hom
            (((partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
              (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R).f (d + q)).hom w) := by
        refine (flag_vertex (relDiagram Q R hQ (fullSupport Y)) (φ.intervalEmb I) (d + q)
          (((partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
            (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R).f (d + q + ((0 : ℕ) : ℤ))).hom z)
          h0).trans ?_
        exact congrArg
          (((HA.vertexIncl (relDiagram Q R hQ (fullSupport Y)) (φ.intervalEmb I)).f (d + q)).hom)
          (castX_map (partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
            (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R) h0 z).symm
      have vQ := congrArg (fun f => (f.f q).hom
          (((partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
            (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R).f (d + q)).hom w))
        (VA.virtualPush_vertex Q R hQ (φ.intervalEmb I))
      have vP := congrArg (fun f => (f.f q).hom w) (VA.virtualPush_vertex P R hP I)
      have hwt : transitionWeight Q.lab R hQ (φ.intervalEmb I) ∅ =
          transitionWeight P.lab R hP I ∅ :=
        (transitionWeight_transport φ R hP hQ I ∅ _ ∅ (φ.mem_intervalEmb I)
          (fun a => by simp)).symm
      have pn := congrArg (fun f => (f.f q).hom w) (partialTransport_push φ I)
      refine (congrArg (((VA.virtualPush Q R hQ).f q).hom) e2).trans (vQ.trans ?_)
      refine Eq.trans ?_
        (congrArg (((vectorTransport (φ.fin _ _ φ.mem_univ) R).f q).hom)
          (vP.symm.trans (congrArg (((VA.virtualPush P R hP).f q).hom) e1.symm)))
      change transitionWeight Q.lab R hQ (φ.intervalEmb I) ∅ •
          ((VA.partialPush Q R (φ.intervalEmb I) (φ.intervalEmb I)).f q).hom
            (((partialTransport φ I I (φ.intervalEmb I) (φ.intervalEmb I)
              (φ.mem_intervalEmb I) (φ.mem_intervalEmb I) R).f (d + q)).hom w) =
        ((vectorTransport (φ.fin _ _ φ.mem_univ) R).f q).hom
          (transitionWeight P.lab R hP I ∅ • ((VA.partialPush P R I I).f q).hom w)
      rw [hwt]
      erw [map_smul]
      exact congrArg (fun m => transitionWeight P.lab R hP I ∅ • m) pn

end TransportPush

section FacePush

variable {R : Type} [CommRing R]
  {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}

theorem virtualPush_extend_cycle (Q : GA.Atlas Y κ d) (hQ : GA.UnitsAt Q.lab R)
    (S : Set κ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      z = 0) :
    Offset.translateMap d (tensorCycle _ _ z hz ≫ extendVirtualRel Q R hQ S hS hQS (fullSupport Y)) ≫
        VA.virtualPush Q R hQ =
      VA.virtualPush (Q.restrict S hS) R hQS ≫ tensorCycle _ _ z hz ≫ vectorProduct R Q.lab S := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hsq := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.square
    Q R S hS hQ hQS q q 0 (add_zero q) x z
  have hs0 : HA.shiftSign R (d * 0) = 1 := by
    rw [mul_zero]
    unfold HA.shiftSign
    simp [HA.parityOf]
  rw [hs0, one_smul] at hsq
  exact hsq

theorem virtualPush_faceComponent (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ d)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (S : Set κ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      z = 0) :
    Offset.translateMap d (faceComponent P Q hP hQ S hS hQS φ z hz) ≫ VA.virtualPush Q R hQ =
      VA.virtualPush P R hP ≫ vectorTransport (φ.fin _ _ φ.mem_univ) R ≫
        tensorCycle _ _ z hz ≫ vectorProduct R Q.lab S := by
  unfold faceComponent
  have hcomp : ∀ {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (g : L ⟶ M),
      Offset.translateMap d (f ≫ g) = Offset.translateMap d f ≫ Offset.translateMap d g :=
    fun _ _ => rfl
  rw [hcomp, Category.assoc, virtualPush_extend_cycle Q hQ S hS hQS z hz,
    ← Category.assoc, virtualPush_virtualTransport φ hP hQS, Category.assoc]

end FacePush

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
