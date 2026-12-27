import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Common.Ext
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces

/-!
Functoriality (`id`, `comp`) and naturality (with `extendVirtualRel` / `faceComponent` and with
`pushOp`) of `AugmentedFlow.virtualTransport` for `AtlasMap`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActRel

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.ExtendPush

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### `LabelIso`, `FinIso`, and `AtlasMap` constructions -/

section AtlasMapOps

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq μ] [Fintype μ] {d e f : ℤ}

/-- Identity `AtlasMap`. -/
def atlasMapId (P : GA.Atlas X ι d) : AtlasMap P P where
  idx := Equiv.refl ι
  gam _ := MulEquiv.refl _
  obs _ := ContinuousLinearEquiv.refl ℝ _
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart I K hK :=
    have hIK : I = K := Finset.ext hK
    hIK ▸ ContinuousMap.id _
  chart_act I K hK g x := by
    have hIK : I = K := Finset.ext hK
    subst hIK
    congr 1
  chart_coord I K hK a x := by
    have hIK : I = K := Finset.ext hK
    subst hIK
    rfl
  chart_reg I K hK x hx := by
    have hIK : I = K := Finset.ext hK
    subst hIK
    exact hx
  chart_foot I K hK J L hL y x hf := by
    have hIK : I = K := Finset.ext hK
    have hJL : J = L := Finset.ext hL
    subst hIK hJL
    exact hf

/-- Composition of `AtlasMap`s. -/
def atlasMapComp {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas Z μ f}
    (φ : AtlasMap P Q) (ψ : AtlasMap Q T) : AtlasMap P T where
  idx := φ.idx.trans ψ.idx
  gam a := (φ.gam a).trans (ψ.gam (φ.idx a))
  obs a := (φ.obs a).trans (ψ.obs (φ.idx a))
  obs_act a g v := by
    change T.lab.ρ (ψ.idx (φ.idx a)) (ψ.gam (φ.idx a) (φ.gam a g)) (ψ.obs (φ.idx a) (φ.obs a v)) =
      ψ.obs (φ.idx a) (φ.obs a (P.lab.ρ a g v))
    rw [ψ.obs_act, φ.obs_act]
  dim_eq := φ.dim_eq.trans ψ.dim_eq
  chart I L hL :=
    (ψ.chart (I.map φ.idx.toEmbedding) L (fun b => by
      obtain ⟨a, rfl⟩ := φ.idx.surjective b
      rw [← φ.mem_image I a]
      exact hL a)).comp (φ.chart I (I.map φ.idx.toEmbedding) (φ.mem_image I))
  chart_act I L hL g x := by
    have hM : ∀ b, b ∈ I.map φ.idx.toEmbedding ↔ ψ.idx b ∈ L := fun b => by
      obtain ⟨a, rfl⟩ := φ.idx.surjective b
      rw [← φ.mem_image I a]
      exact hL a
    change ψ.chart _ L hM (φ.chart I _ (φ.mem_image I) (P.charts.act I g x)) = _
    rw [φ.chart_act, ψ.chart_act]
    congr 1
    funext c
    obtain ⟨a, rfl⟩ := (memEquiv (φ.idx.trans ψ.idx) I L hL).surjective c
    erw [gamEq_apply]
    have h1 := gamEq_apply (ψ.fin (I.map φ.idx.toEmbedding) L hM)
      (gamEq (φ.fin I (I.map φ.idx.toEmbedding) (φ.mem_image I)) g)
      ⟨φ.idx a.1, (φ.mem_image I a.1).1 a.2⟩
    have h2 := gamEq_apply (φ.fin I (I.map φ.idx.toEmbedding) (φ.mem_image I)) g a
    exact h1.trans (congrArg (ψ.gam (φ.idx a.1)) h2)
  chart_coord I L hL a x := by
    have hM : ∀ b, b ∈ I.map φ.idx.toEmbedding ↔ ψ.idx b ∈ L := fun b => by
      obtain ⟨a, rfl⟩ := φ.idx.surjective b
      rw [← φ.mem_image I a]
      exact hL a
    change T.charts.coord L (memEquiv ψ.idx _ L hM (memEquiv φ.idx I _ (φ.mem_image I) a))
        (ψ.chart _ L hM (φ.chart I _ (φ.mem_image I) x)) = _
    rw [ψ.chart_coord, φ.chart_coord]
    rfl
  chart_reg I L hL x hx :=
    ψ.chart_reg _ L _ _ (φ.chart_reg I _ (φ.mem_image I) x hx)
  chart_foot I L hL J N hN y x hf :=
    ψ.chart_foot _ L _ _ N _ _ _ (φ.chart_foot I _ (φ.mem_image I) J _ (φ.mem_image J) y x hf)

/-- Extensionality for `AtlasMap`. -/
theorem atlasMap_ext {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {φ ψ : AtlasMap P Q}
    (hidx : ∀ a, φ.idx a = ψ.idx a)
    (hgam : ∀ a x, HEq (φ.gam a x) (ψ.gam a x))
    (hobs : ∀ a v, HEq (φ.obs a v) (ψ.obs a v))
    (hchart : ∀ I K hK hK' y, φ.chart I K hK y = ψ.chart I K hK' y) : φ = ψ := by
  obtain ⟨⟨i1, g1, o1, oa1⟩, d1, c1, ca1, cc1, cr1, cf1⟩ := φ
  obtain ⟨⟨i2, g2, o2, oa2⟩, d2, c2, ca2, cc2, cr2, cf2⟩ := ψ
  have ei : i1 = i2 := Equiv.ext hidx
  subst ei
  have eg : g1 = g2 := funext fun a => MulEquiv.ext fun x => eq_of_heq (hgam a x)
  subst eg
  have eo : o1 = o2 := funext fun a => ContinuousLinearEquiv.ext <| funext fun v =>
    eq_of_heq (hobs a v)
  subst eo
  have ec : c1 = c2 := by
    funext I K hK
    exact ContinuousMap.ext fun y => hchart I K hK hK y
  subst ec
  rfl

/-- Restricting an `AtlasMap` to subsets `S ⊆ ι`, `S' ⊆ κ` that correspond under `φ.idx`. -/
def atlasMapRestrict {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
    (S : Set ι) [Fintype ↥S] (S' : Set κ) [Fintype ↥S']
    (hS : GA.RestrictionValid P S) (hS' : GA.RestrictionValid Q S')
    (hSS' : ∀ a, a ∈ S ↔ φ.idx a ∈ S') :
    AtlasMap (P.restrict S hS) (Q.restrict S' hS') where
  idx := Equiv.subtypeEquiv φ.idx hSS'
  gam a := φ.gam a.val
  obs a := φ.obs a.val
  obs_act a := φ.obs_act a.val
  dim_eq := φ.dim_eq
  chart I K hK :=
    φ.chart (GA.upSet S I) (GA.upSet S' K) (fun a => by
      simp only [GA.mem_upSet]
      constructor
      · rintro ⟨ha, hI⟩
        exact ⟨(hSS' a).1 ha, (hK ⟨a, ha⟩).1 hI⟩
      · rintro ⟨ha', hK'⟩
        have ha : a ∈ S := (hSS' a).2 ha'
        exact ⟨ha, (hK ⟨a, ha⟩).2 hK'⟩)
  chart_act I K hK g x := by
    have hU : ∀ a, a ∈ GA.upSet S I ↔ φ.idx a ∈ GA.upSet S' K := fun a => by
      simp only [GA.mem_upSet]
      constructor
      · rintro ⟨ha, hI⟩
        exact ⟨(hSS' a).1 ha, (hK ⟨a, ha⟩).1 hI⟩
      · rintro ⟨ha', hK'⟩
        have ha : a ∈ S := (hSS' a).2 ha'
        exact ⟨ha, (hK ⟨a, ha⟩).2 hK'⟩
    change φ.chart (GA.upSet S I) (GA.upSet S' K) hU
        (P.charts.act (GA.upSet S I) (GA.gammaUp g) x) =
      Q.charts.act (GA.upSet S' K) (GA.gammaUp _) _
    rw [φ.chart_act]
    congr 1
    funext b
    obtain ⟨c, hc⟩ := (memEquiv φ.idx (GA.upSet S I) (GA.upSet S' K) hU).surjective b
    rw [← hc]
    erw [gamEq_apply]
    have hcS : c.val ∈ S := (GA.mem_upSet.mp c.2).1
    have hcI : (⟨c.val, hcS⟩ : ↥S) ∈ I := (GA.mem_upSet.mp c.2).2
    symm
    exact gamEq_apply _ g ⟨⟨c.val, hcS⟩, hcI⟩
  chart_coord I K hK a x := by
    exact φ.chart_coord (GA.upSet S I) (GA.upSet S' K) _
      ⟨a.1.1, by simp only [GA.mem_upSet]; exact ⟨a.1.2, a.2⟩⟩ x
  chart_reg I K hK x hx :=
    φ.chart_reg (GA.upSet S I) (GA.upSet S' K) _ x hx
  chart_foot I K hK J L hL y x hf := by
    exact foot_restrict _ Q.transitions S' _ _
      (φ.chart_foot (GA.upSet S I) (GA.upSet S' K) _ (GA.upSet S J) (GA.upSet S' L) _ y x
        ((Adjoin.foot_iff S P hS I J y x).1 hf))

/-- The induced `FinIso` on the newly added obstruction indices `univ \ upSet S univ`. -/
def atlasMapComplFinIso {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
    (S : Set ι) [Fintype ↥S] (S' : Set κ) [Fintype ↥S']
    (hSS' : ∀ a, a ∈ S ↔ φ.idx a ∈ S') :
    FinIso P.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      Q.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ) :=
  φ.toLabelIso.fin _ _ fun a => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, GA.mem_upSet, not_exists, hSS' a]

end AtlasMapOps

/-! ### Functoriality of `FinIso` transports -/

section FinIsoFunc

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {L : GA.Labels.{0, 0} ι} {I : Finset ι} {M : GA.Labels.{0, 0} κ} {K : Finset κ}
  {N : GA.Labels.{0, 0} μ} {J : Finset μ}

theorem obsEq_refl (ψ : FinIso L I L I) (hidx : ∀ a, ψ.idx a = a)
    (hobs : ∀ a v, HEq (ψ.obs a v) v) (v : GA.E L I) : obsEq ψ v = v := by
  funext a
  exact eq_of_heq ((CycleProduct.heq_apply (obsEq ψ v) (hidx a).symm).trans
    ((heq_of_eq (obsEq_apply ψ v a)).trans (hobs a (v a))))

theorem dualObsMap_refl (ψ : FinIso L I L I) (hidx : ∀ a, ψ.idx a = a)
    (hobs : ∀ a v, HEq (ψ.obs a v) v) : dualObsMap ψ R = LinearMap.id := by
  have heq : ∀ v, obsEq ψ v = v := obsEq_refl ψ hidx hobs
  have hsymm : ∀ v, (obsEq ψ).symm v = v := fun v => by
    apply (obsEq ψ).injective
    rw [(obsEq ψ).apply_symm_apply, heq]
  have hiso : (obsLineIso ψ R).inv = 𝟙 _ := by
    unfold obsLineIso originPairIso
    simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, eqToHom_refl, Category.id_comp]
    have hpm : HA.pairMap R ({0}ᶜ : Set (GA.E L I)) ({0}ᶜ : Set (GA.E L I))
        ⟨(obsEq ψ).symm, (obsEq ψ).symm.continuous⟩
        (fun w hw h0 => hw ((obsEq ψ).symm.map_eq_zero_iff.mp h0)) = 𝟙 _ := by
      refine (RelativePartial.pairCongr (g := ContinuousMap.id _) (hg := fun _ h => h) hsymm).trans ?_
      exact HA.pairMap_id R ({0}ᶜ : Set (GA.E L I)) (fun _ h => h)
    rw [hpm, CategoryTheory.Functor.map_id]
    rfl
  refine LinearMap.ext fun u => LinearMap.ext fun x => ?_
  unfold dualObsMap
  rw [hiso]
  rfl

theorem obsEq_comp (ψ : FinIso L I M K) (χ : FinIso M K N J) (ψχ : FinIso L I N J)
    (hidx : ∀ a, ψχ.idx a = χ.idx (ψ.idx a))
    (hobs : ∀ a v, HEq (ψχ.obs a v) (χ.obs (ψ.idx a) (ψ.obs a v))) (v : GA.E L I) :
    obsEq ψχ v = obsEq χ (obsEq ψ v) := by
  funext c
  obtain ⟨a, rfl⟩ := ψχ.idx.surjective c
  have h1 : HEq (obsEq ψχ v (ψχ.idx a)) (ψχ.obs a (v a)) := heq_of_eq (obsEq_apply ψχ v a)
  have h2 : HEq (obsEq χ (obsEq ψ v) (ψχ.idx a)) (obsEq χ (obsEq ψ v) (χ.idx (ψ.idx a))) :=
    CycleProduct.heq_apply (obsEq χ (obsEq ψ v)) (hidx a)
  have h3 : obsEq χ (obsEq ψ v) (χ.idx (ψ.idx a)) = χ.obs (ψ.idx a) (ψ.obs a (v a)) := by
    rw [obsEq_apply, obsEq_apply]
  exact eq_of_heq (h1.trans ((hobs a (v a)).trans ((heq_of_eq h3).symm.trans h2.symm)))

private theorem homologyMap_eqToHom_comp {C D E : ChainComplex (ModuleCat.{0} R) ℕ}
    (g : C ⟶ D) (f : D ⟶ E) {d1 d2 d3 : ℕ} (h12 : d1 = d2) (h23 : d2 = d3) :
    eqToHom (congrArg (fun k => (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) k).obj C) (h12.trans h23).symm) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) d1).map (g ≫ f) =
      eqToHom (congrArg (fun k => (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) k).obj C) h23.symm) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) d2).map g ≫
        eqToHom (congrArg (fun k => (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) k).obj D) h12.symm) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) d1).map f := by
  subst h12 h23
  simp only [eqToHom_refl, Category.id_comp, Functor.map_comp]

theorem dualObsMap_comp (ψ : FinIso L I M K) (χ : FinIso M K N J) (ψχ : FinIso L I N J)
    (hidx : ∀ a, ψχ.idx a = χ.idx (ψ.idx a))
    (hobs : ∀ a v, HEq (ψχ.obs a v) (χ.obs (ψ.idx a) (ψ.obs a v))) :
    dualObsMap ψχ R = (dualObsMap χ R).comp (dualObsMap ψ R) := by
  have heq : ∀ v, obsEq ψχ v = obsEq χ (obsEq ψ v) := obsEq_comp ψ χ ψχ hidx hobs
  have hsymm : ∀ w, (obsEq ψχ).symm w = (obsEq ψ).symm ((obsEq χ).symm w) := fun w => by
    apply (obsEq ψχ).injective
    rw [(obsEq ψχ).apply_symm_apply, heq, (obsEq ψ).apply_symm_apply, (obsEq χ).apply_symm_apply]
  have hiso : (obsLineIso ψχ R).inv = (obsLineIso χ R).inv ≫ (obsLineIso ψ R).inv := by
    unfold obsLineIso originPairIso
    simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    have hpm : HA.pairMap R ({0}ᶜ : Set (GA.E N J)) ({0}ᶜ : Set (GA.E L I))
        ⟨(obsEq ψχ).symm, (obsEq ψχ).symm.continuous⟩
        (fun w hw h0 => hw ((obsEq ψχ).symm.map_eq_zero_iff.mp h0)) =
      HA.pairMap R ({0}ᶜ : Set (GA.E N J)) ({0}ᶜ : Set (GA.E M K))
        ⟨(obsEq χ).symm, (obsEq χ).symm.continuous⟩
        (fun w hw h0 => hw ((obsEq χ).symm.map_eq_zero_iff.mp h0)) ≫
      HA.pairMap R ({0}ᶜ : Set (GA.E M K)) ({0}ᶜ : Set (GA.E L I))
        ⟨(obsEq ψ).symm, (obsEq ψ).symm.continuous⟩
        (fun w hw h0 => hw ((obsEq ψ).symm.map_eq_zero_iff.mp h0)) := by
      rw [HA.pairMap_comp]
      exact RelativePartial.pairCongr hsymm
    rw [hpm]
    exact homologyMap_eqToHom_comp (R := R) _ _ (dimE_eq ψ) (dimE_eq χ)
  refine LinearMap.ext fun u => LinearMap.ext fun x => ?_
  unfold dualObsMap
  rw [hiso]
  rfl

end FinIsoFunc

/-! ### `virtualTransport_id` and `virtualTransport_comp` -/

section VirtualFunc

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq μ] [Fintype μ] {d e f : ℤ}

private theorem twistedTransport_val {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
    (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) (n : ℕ)
    (z : (twistedChains P R I J (fullSupport X)).X n) :
    fixedVal R Q.lab Finset.univ _ _ n (((twistedTransport φ I J K L hI hJ R).f n).hom z) =
      twistMap (φ.fin _ _ φ.mem_univ) R _ _ (rawTransport φ I J K L hI hJ R) n
        (fixedVal R P.lab Finset.univ _ _ n z) :=
  fixedTransport_val (φ.fin _ _ φ.mem_univ) R _ _ _ _ _ _ n z

private theorem partialTransport_id_heq (P : GA.Atlas X ι d) (I J K L : Finset ι)
    (hIK : K = I) (hJL : L = J)
    (hI : ∀ a, a ∈ I ↔ (atlasMapId P).idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ (atlasMapId P).idx a ∈ L)
    (n : ℤ) (x : ((partialRel P R I J).obj (fullSupport X)).X n) :
    HEq (((partialTransport (atlasMapId P) I J K L hI hJ R).f n).hom x) x := by
  cases hIK
  cases hJL
  have htw : twistedTransport (atlasMapId P) I J I J hI hJ R = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R P.lab Finset.univ _ _ m
    rw [twistedTransport_val]
    unfold twistMap
    have hraw : rawTransport (atlasMapId P) I J I J hI hJ R = 𝟙 _ := by
      unfold rawTransport
      refine (RelativePartial.pairCongr (g := ContinuousMap.id _) (hg := fun _ h => h) (fun p => ?_)).trans
        (HA.pairMap_id R _ (fun _ h => h))
      refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
      exact obsEq_refl _ (fun _ => rfl) (fun _ _ => HEq.rfl) p.val.1
    have hdual : dualObsMap ((atlasMapId P).fin Finset.univ Finset.univ (atlasMapId P).mem_univ) R =
        LinearMap.id := dualObsMap_refl (R := R) _ (fun _ => rfl) (fun _ _ => HEq.rfl)
    rw [hraw, hdual]
    simp [HomologicalComplex.id_f, ModuleCat.hom_id, TensorProduct.map_id]
  have hp : partialTransport (atlasMapId P) I J I J hI hJ R = 𝟙 _ := by
    unfold partialTransport
    rw [htw, CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id]
    rfl
  rw [hp]
  rfl

theorem virtualTransport_id (P : GA.Atlas X ι d) (hP : GA.UnitsAt P.lab R) :
    virtualTransport (atlasMapId P) R hP hP = 𝟙 _ := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  change reindexSum (atlasMapId P).intervalEmb (atlasMapId P).intervalEmb.strictMono _ q
      (HA.flagSumMap (relDiagramTransport (atlasMapId P) R hP hP) q
        (HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x))) =
    HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x)
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  have hflag : pushFlag (atlasMapId P).intervalEmb (atlasMapId P).intervalEmb.strictMono σ = σ := by
    ext i a
    simp [pushFlag, AtlasMap.intervalEmb, atlasMapId]
    rfl
  have key : ∀ (τ : HA.BarFlag (Finset ι) π) (hτ : τ = σ)
      (w : (HA.flagValue (relDiagram P R hP (fullSupport X)) τ).X (q + (π : ℤ))),
      HEq w x →
      HA.flagSumIn (relDiagram P R hP (fullSupport X)) π q
        (HA.flagIn (relDiagram P R hP (fullSupport X)) π (q + (π : ℤ)) τ w) =
      HA.flagSumIn (relDiagram P R hP (fullSupport X)) π q
        (HA.flagIn (relDiagram P R hP (fullSupport X)) π (q + (π : ℤ)) σ x) := by
    intro τ hτ w hw
    subst hτ
    cases eq_of_heq hw
    rfl
  refine key _ hflag _ ?_
  exact partialTransport_id_heq (R := R) P (σ 0) (σ (Fin.last π))
    ((atlasMapId P).intervalEmb (σ 0)) ((atlasMapId P).intervalEmb (σ (Fin.last π)))
    (by ext a; simp [AtlasMap.intervalEmb, atlasMapId])
    (by ext a; simp [AtlasMap.intervalEmb, atlasMapId])
    ((atlasMapId P).mem_intervalEmb _) ((atlasMapId P).mem_intervalEmb _) (q + (π : ℤ)) x

theorem partialTransport_comp {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas Z μ f}
    (φ : AtlasMap P Q) (ψ : AtlasMap Q T) (I J : Finset ι) (K L : Finset κ) (M N : Finset μ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (hK : ∀ b, b ∈ K ↔ ψ.idx b ∈ M) (hL : ∀ b, b ∈ L ↔ ψ.idx b ∈ N)
    (hIM : ∀ a, a ∈ I ↔ (atlasMapComp φ ψ).idx a ∈ M)
    (hJN : ∀ a, a ∈ J ↔ (atlasMapComp φ ψ).idx a ∈ N) :
    partialTransport φ I J K L hI hJ R ≫ partialTransport ψ K L M N hK hL R =
      partialTransport (atlasMapComp φ ψ) I J M N hIM hJN R := by
  unfold partialTransport
  rw [Category.assoc, ← Category.assoc (eqToHom _),
    ← regradeMap_eqToHom R (twistedTransport ψ K L M N hK hL R) φ.total_eq]
  rw [← Category.assoc ((HA.regradeFunctor R _).map _), ← Category.assoc ((HA.regradeFunctor R _).map _),
    ← Functor.map_comp, Category.assoc, eqToHom_trans]
  congr 1
  congr 1
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply fixedVal_injective R T.lab Finset.univ _ _ n
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedTransport_val, twistedTransport_val, twistedTransport_val]
  unfold twistMap
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have hraw : rawTransport φ I J K L hI hJ R ≫ rawTransport ψ K L M N hK hL R =
      rawTransport (atlasMapComp φ ψ) I J M N hIM hJN R := by
    unfold rawTransport
    rw [HA.pairMap_comp]
    apply RelativePartial.pairCongr
    intro p
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (obsEq_comp (φ.fin _ _ φ.mem_univ) (ψ.fin _ _ ψ.mem_univ)
        ((atlasMapComp φ ψ).fin _ _ (atlasMapComp φ ψ).mem_univ)
        (fun _ => rfl) (fun _ _ => HEq.rfl) p.val.1).symm
    · rfl
    · change ψ.chart L N hL (φ.chart J L hJ p.val.2.2) =
        ψ.chart (J.map φ.idx.toEmbedding) N _ (φ.chart J (J.map φ.idx.toEmbedding) (φ.mem_image J) p.val.2.2)
      have hJL : L = J.map φ.idx.toEmbedding := by
        ext b
        obtain ⟨a, rfl⟩ := φ.idx.surjective b
        rw [← hJ a, ← φ.mem_image J a]
      subst hJL
      rfl
  have hdual := dualObsMap_comp (R := R) (φ.fin _ _ φ.mem_univ) (ψ.fin _ _ ψ.mem_univ)
    ((atlasMapComp φ ψ).fin _ _ (atlasMapComp φ ψ).mem_univ)
    (fun _ => rfl) (fun _ _ => HEq.rfl)
  rw [← hdual]
  have hraw_f : ((rawTransport ψ K L M N hK hL R).f n).hom ∘ₗ
      ((rawTransport φ I J K L hI hJ R).f n).hom =
      ((rawTransport (atlasMapComp φ ψ) I J M N hIM hJN R).f n).hom :=
    congrArg (fun k => (k.f n).hom) hraw
  rw [hraw_f]

private theorem partialTransport_comp_heq {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas Z μ f}
    (φ : AtlasMap P Q) (ψ : AtlasMap Q T)
    (I J : Finset ι) (K L : Finset κ) (M₁ N₁ M₂ N₂ : Finset μ)
    (hM : M₁ = M₂) (hN : N₁ = N₂)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (hK : ∀ b, b ∈ K ↔ ψ.idx b ∈ M₁) (hL : ∀ b, b ∈ L ↔ ψ.idx b ∈ N₁)
    (hIM : ∀ a, a ∈ I ↔ (atlasMapComp φ ψ).idx a ∈ M₂)
    (hJN : ∀ a, a ∈ J ↔ (atlasMapComp φ ψ).idx a ∈ N₂)
    (n : ℤ) (x : ((partialRel P R I J).obj (fullSupport X)).X n) :
    HEq (((partialTransport ψ K L M₁ N₁ hK hL R).f n).hom
          (((partialTransport φ I J K L hI hJ R).f n).hom x))
      (((partialTransport (atlasMapComp φ ψ) I J M₂ N₂ hIM hJN R).f n).hom x) := by
  subst hM hN
  exact heq_of_eq (ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (partialTransport_comp (R := R) φ ψ I J K L M₁ N₁ hI hJ hK hL hIM hJN)) x)

theorem virtualTransport_comp {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas Z μ f}
    (φ : AtlasMap P Q) (ψ : AtlasMap Q T)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) (hT : GA.UnitsAt T.lab R) :
    virtualTransport φ R hP hQ ≫ virtualTransport ψ R hQ hT =
      virtualTransport (atlasMapComp φ ψ) R hP hT := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  change reindexSum ψ.intervalEmb ψ.intervalEmb.strictMono _ q
      (HA.flagSumMap (relDiagramTransport ψ R hQ hT) q
        (reindexSum φ.intervalEmb φ.intervalEmb.strictMono _ q
          (HA.flagSumMap (relDiagramTransport φ R hP hQ) q
            (HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x))))) =
    reindexSum (atlasMapComp φ ψ).intervalEmb (atlasMapComp φ ψ).intervalEmb.strictMono _ q
      (HA.flagSumMap (relDiagramTransport (atlasMapComp φ ψ) R hP hT) q
        (HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x)))
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in,
    HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in,
    HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  have hflag : pushFlag ψ.intervalEmb ψ.intervalEmb.strictMono
        (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ) =
      pushFlag (atlasMapComp φ ψ).intervalEmb (atlasMapComp φ ψ).intervalEmb.strictMono σ := by
    ext i
    simp [pushFlag, AtlasMap.intervalEmb, atlasMapComp, Finset.map_map]
  have key : ∀ (τ₁ τ₂ : HA.BarFlag (Finset μ) π) (hτ : τ₁ = τ₂)
      (w₁ : (HA.flagValue (relDiagram T R hT (fullSupport Z)) τ₁).X (q + (π : ℤ)))
      (w₂ : (HA.flagValue (relDiagram T R hT (fullSupport Z)) τ₂).X (q + (π : ℤ))),
      HEq w₁ w₂ →
      HA.flagSumIn (relDiagram T R hT (fullSupport Z)) π q
        (HA.flagIn (relDiagram T R hT (fullSupport Z)) π (q + (π : ℤ)) τ₁ w₁) =
      HA.flagSumIn (relDiagram T R hT (fullSupport Z)) π q
        (HA.flagIn (relDiagram T R hT (fullSupport Z)) π (q + (π : ℤ)) τ₂ w₂) := by
    intro τ₁ τ₂ hτ w₁ w₂ hw
    subst hτ
    cases eq_of_heq hw
    rfl
  refine key _ _ hflag _ _ ?_
  exact partialTransport_comp_heq (R := R) φ ψ (σ 0) (σ (Fin.last π))
    (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last π)))
    (ψ.intervalEmb (φ.intervalEmb (σ 0))) (ψ.intervalEmb (φ.intervalEmb (σ (Fin.last π))))
    ((atlasMapComp φ ψ).intervalEmb (σ 0)) ((atlasMapComp φ ψ).intervalEmb (σ (Fin.last π)))
    (by simp [AtlasMap.intervalEmb, atlasMapComp, Finset.map_map])
    (by simp [AtlasMap.intervalEmb, atlasMapComp, Finset.map_map])
    (φ.mem_intervalEmb _) (φ.mem_intervalEmb _)
    (ψ.mem_intervalEmb _) (ψ.mem_intervalEmb _)
    ((atlasMapComp φ ψ).mem_intervalEmb _) ((atlasMapComp φ ψ).mem_intervalEmb _)
    (q + (π : ℤ)) x

end VirtualFunc

/-! ### Commutation with `extendVirtualRel` and `faceComponent` -/

section ExtendComm

variable {X Y X' Y' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y']
  {ι κ ι' κ' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq ι'] [Fintype ι'] [DecidableEq κ'] [Fintype κ'] {d e d' e' : ℤ}

theorem obsEq_adjoinEquiv {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (v₁ : GA.E (Q.restrict S hS).lab Finset.univ)
    (v₂ : GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) :
    obsEq (φQ.fin _ _ φQ.mem_univ) (adjoinEquiv Q.lab S (v₁, v₂)) =
      adjoinEquiv Q'.lab S'
        (obsEq ((atlasMapRestrict φQ S S' hS hS' hSS').fin _ _ (atlasMapRestrict φQ S S' hS hS' hSS').mem_univ) v₁,
          obsEq (atlasMapComplFinIso φQ S S' hSS') v₂) := by
  funext c
  obtain ⟨b, rfl⟩ := (φQ.fin _ _ φQ.mem_univ).idx.surjective c
  rw [obsEq_apply]
  by_cases hb : b.val ∈ S
  · have hb' : φQ.idx b.val ∈ S' := (hSS' b.val).1 hb
    change φQ.obs b.val (Adjoin.vec S Q.lab v₁ v₂ b) =
      Adjoin.vec S' Q'.lab _ _ ⟨φQ.idx b.val, Finset.mem_univ _⟩
    rw [Adjoin.vec_in S Q.lab v₁ v₂ b hb, Adjoin.vec_in S' Q'.lab _ _ ⟨φQ.idx b.val, Finset.mem_univ _⟩ hb']
    exact (obsEq_apply ((atlasMapRestrict φQ S S' hS hS' hSS').fin _ _
      (atlasMapRestrict φQ S S' hS hS' hSS').mem_univ) v₁ ⟨⟨b.val, hb⟩, Finset.mem_univ _⟩).symm
  · have hb' : φQ.idx b.val ∉ S' := fun h => hb ((hSS' b.val).2 h)
    change φQ.obs b.val (Adjoin.vec S Q.lab v₁ v₂ b) =
      Adjoin.vec S' Q'.lab _ _ ⟨φQ.idx b.val, Finset.mem_univ _⟩
    rw [Adjoin.vec_out S Q.lab v₁ v₂ b hb, Adjoin.vec_out S' Q'.lab _ _ ⟨φQ.idx b.val, Finset.mem_univ _⟩ hb']
    have hmem : b.val ∈ (Finset.univ \ GA.upSet S Finset.univ : Finset κ) := by
      simp [GA.mem_upSet, hb]
    exact (obsEq_apply (atlasMapComplFinIso φQ S S' hSS') v₂ ⟨b.val, hmem⟩).symm

theorem deformTo_extendDeformation {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (I J : Finset ↥S) (hIJ : I ⊆ J) (I' J' : Finset ↥S') (hI'J' : I' ⊆ J')
    (hI : ∀ a, a ∈ I ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ I')
    (hJ : ∀ a, a ∈ J ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ J')
    (hUI : ∀ b, b ∈ GA.upSet S I ↔ φQ.idx b ∈ GA.upSet S' I')
    (hUJ : ∀ b, b ∈ GA.upSet S J ↔ φQ.idx b ∈ GA.upSet S' J')
    (p : ↥(deform (Q.restrict S hS) I J))
    (v : GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) :
    deformTo φQ (GA.upSet S I) (GA.upSet S J) (GA.upSet S' I') (GA.upSet S' J') hUI hUJ
        (extendDeformation Q S hS I J hIJ (p, v)) =
      extendDeformation Q' S' hS' I' J' hI'J'
        (deformTo (atlasMapRestrict φQ S S' hS hS' hSS') I J I' J' hI hJ p,
          obsEq (atlasMapComplFinIso φQ S S' hSS') v) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact obsEq_adjoinEquiv φQ S S' hS hS' hSS' p.val.1 v
  · funext c
    obtain ⟨b, rfl⟩ := φQ.idx.surjective c
    change Adjoin.times S p.val.2.1 (φQ.idx.symm (φQ.idx b)) = Adjoin.times S' _ (φQ.idx b)
    rw [Equiv.symm_apply_apply]
    by_cases hb : b ∈ S
    · have hb' : φQ.idx b ∈ S' := (hSS' b).1 hb
      rw [Adjoin.times_in S _ hb, Adjoin.times_in S' _ hb']
      exact congrArg p.val.2.1 (Subtype.ext (Equiv.symm_apply_apply φQ.idx b).symm)
    · have hb' : φQ.idx b ∉ S' := fun h => hb ((hSS' b).2 h)
      rw [Adjoin.times_out S _ hb, Adjoin.times_out S' _ hb']

private theorem dualCast_prodDual {E F G E' F' G' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
    (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G')
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F') (γ : G ≃L[ℝ] G')
    (hγ : ∀ e f, γ (Φ (e, f)) = Φ' (α e, β f))
    {e1 f1 g1 e2 f2 g2 : ℕ} (he : e1 = e2) (hf : f1 = f2) (hg : g1 = g2)
    (hadd1 : e1 + f1 = g1) (hadd2 : e2 + f2 = g2)
    (hE : Module.finrank ℝ E = e1) (hF : Module.finrank ℝ F = f1)
    (hE' : Module.finrank ℝ E' = e2) (hF' : Module.finrank ℝ F' = f2)
    (u : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set E)).homology e1))
    (v : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set F)).homology f1)) :
    dualCast R γ hg (ExteriorDual.prodDual R Φ e1 f1 g1 hadd1 hE hF u v) =
      ExteriorDual.prodDual R Φ' e2 f2 g2 hadd2 hE' hF'
        (dualCast R α he u) (dualCast R β hf v) := by
  subst he hf hg
  have hdc : ∀ {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (δ : U ≃L[ℝ] V) (n : ℕ),
      dualCast R δ (rfl : n = n) = CycleProduct.dualTr R δ n := by
    intro U V _ _ _ _ _ _ δ n
    refine LinearMap.ext fun a => LinearMap.ext fun t => ?_
    unfold dualCast CycleProduct.dualTr
    simp
  rw [hdc, hdc, hdc]
  exact (CycleProduct.prodDual_tr R Φ Φ' α β γ hγ e1 f1 g1 hadd1 hE hF hE' hF' u v).symm

theorem dualObsMap_adjoinDual {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (u : Module.Dual R (GA.ObsLine (Q.restrict S hS).lab Finset.univ R))
    (v : Module.Dual R (GA.ObsLine Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) R)) :
    dualObsMap (φQ.fin _ _ φQ.mem_univ) R (adjoinDual Q.lab R S u v) =
      adjoinDual Q'.lab R S'
        (dualObsMap ((atlasMapRestrict φQ S S' hS hS' hSS').fin _ _
          (atlasMapRestrict φQ S S' hS hS' hSS').mem_univ) R u)
        (dualObsMap (atlasMapComplFinIso φQ S S' hSS') R v) := by
  let ψ1 := (atlasMapRestrict φQ S S' hS hS' hSS').fin _ _
    (atlasMapRestrict φQ S S' hS hS' hSS').mem_univ
  let ψ2 := atlasMapComplFinIso φQ S S' hSS'
  let ψ := φQ.fin _ _ φQ.mem_univ
  have h1 : dualObsMap ψ1 R = dualCast R (obsEq ψ1) (dimE_eq ψ1) := by
    refine LinearMap.ext fun a => LinearMap.ext fun t => ?_
    unfold dualObsMap dualCast obsLineIso originPairIso
    simp; rfl
  have h2 : dualObsMap ψ2 R = dualCast R (obsEq ψ2) (dimE_eq ψ2) := by
    refine LinearMap.ext fun a => LinearMap.ext fun t => ?_
    unfold dualObsMap dualCast obsLineIso originPairIso
    simp; rfl
  have h3 : dualObsMap ψ R = dualCast R (obsEq ψ) (dimE_eq ψ) := by
    refine LinearMap.ext fun a => LinearMap.ext fun t => ?_
    unfold dualObsMap dualCast obsLineIso originPairIso
    simp; rfl
  rw [h1, h2, h3]
  unfold adjoinDual
  exact dualCast_prodDual (R := R) (adjoinEquiv Q.lab S) (adjoinEquiv Q'.lab S')
    (obsEq ψ1) (obsEq ψ2) (obsEq ψ) (obsEq_adjoinEquiv φQ S S' hS hS' hSS')
    (dimE_eq ψ1) (dimE_eq ψ2) (dimE_eq ψ) (adjoin_dimE Q.lab S) (adjoin_dimE Q'.lab S')
    (finrank_obstruction _ _) (finrank_obstruction _ _)
    (finrank_obstruction _ _) (finrank_obstruction _ _) u v

theorem adjoinRel_transport {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (I J : Finset ↥S) (hIJ : I ⊆ J) (I' J' : Finset ↥S') (hI'J' : I' ⊆ J')
    (hI : ∀ a, a ∈ I ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ I')
    (hJ : ∀ a, a ∈ J ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ J')
    (hUI : ∀ b, b ∈ GA.upSet S I ↔ φQ.idx b ∈ GA.upSet S' I')
    (hUJ : ∀ b, b ∈ GA.upSet S J ↔ φQ.idx b ∈ GA.upSet S' J')
    (r : ℤ)
    (x : ((partialRel (Q.restrict S hS) R I J).obj (fullSupport Y)).X r)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0) :
    ((partialTransport φQ (GA.upSet S I) (GA.upSet S J) (GA.upSet S' I') (GA.upSet S' J')
        hUI hUJ R).f r).hom
      (((adjoinRel Q R S hS I J hIJ (fullSupport Y)).f r).hom
        (HA.tensorIn ((partialRel (Q.restrict S hS) R I J).obj (fullSupport Y))
          (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r r 0 (add_zero r)
          (x ⊗ₜ[R] z))) =
    ((adjoinRel Q' R S' hS' I' J' hI'J' (fullSupport Y')).f r).hom
      (HA.tensorIn ((partialRel (Q'.restrict S' hS') R I' J').obj (fullSupport Y'))
        (vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')) r r 0 (add_zero r)
        (((partialTransport (atlasMapRestrict φQ S S' hS hS' hSS') I J I' J' hI hJ R).f r).hom x ⊗ₜ[R]
          ((vectorTransport (atlasMapComplFinIso φQ S S' hSS') R).f 0).hom z)) := by
  let φS := atlasMapRestrict φQ S S' hS hS' hSS'
  let ψc := atlasMapComplFinIso φQ S S' hSS'
  by_cases hr : r ≤ e + (GA.dimE (Q.restrict S hS).lab Finset.univ : ℤ)
  swap
  · have hx : x = 0 := RegradedPairing.high (twistedChains (Q.restrict S hS) R I J (fullSupport Y))
      (lt_of_not_le hr) x
    subst hx
    simp only [map_zero, TensorProduct.zero_tmul]
  set p : ℕ := (e + (GA.dimE (Q.restrict S hS).lab Finset.univ : ℤ) - r).toNat
  have hp : (e + (GA.dimE (Q.restrict S hS).lab Finset.univ : ℤ)) - (p : ℤ) = r := by omega
  set q : ℕ := GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
  have hq : (GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) : ℤ) - (q : ℤ) = 0 := by
    omega
  have hp' : (e' + (GA.dimE (Q'.restrict S' hS').lab Finset.univ : ℤ)) - (p : ℤ) = r := by
    have := φS.total_eq; omega
  have hq' : (GA.dimE Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ') : ℤ) - (q : ℤ) = 0 := by
    have := dimE_eq ψc; omega
  have hpq : (e + (GA.dimE Q.lab Finset.univ : ℤ)) - ((p + q : ℕ) : ℤ) = r := by
    have := adjoin_degree Q S hS; push_cast; omega
  have hpq' : (e' + (GA.dimE Q'.lab Finset.univ : ℤ)) - ((p + q : ℕ) : ℤ) = r := by
    have := φQ.total_eq; omega
  obtain ⟨xp, rfl⟩ : ∃ xp, (RegradedPairing.atDegree (twistedChains (Q.restrict S hS) R I J (fullSupport Y)) p hp).inv xp = x :=
    ⟨(RegradedPairing.atDegree _ p hp).hom x, RegradedPairing.repack _ p hp x⟩
  obtain ⟨zq, rfl⟩ : ∃ zq, (RegradedPairing.atDegree (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) q hq).inv zq = z :=
    ⟨(RegradedPairing.atDegree _ q hq).hom z, RegradedPairing.repack _ q hq z⟩
  rw [adjoinRel_rg Q S hS I J hIJ (fullSupport Y) r p q hp hq hpq xp zq]
  rw [show ((partialTransport φQ (GA.upSet S I) (GA.upSet S J) (GA.upSet S' I') (GA.upSet S' J')
      hUI hUJ R).f r).hom _ =
    (RegradedPairing.atDegree (twistedChains Q' R (GA.upSet S' I') (GA.upSet S' J') (fullSupport Y'))
      (p + q) hpq').inv
      (((twistedTransport φQ (GA.upSet S I) (GA.upSet S J) (GA.upSet S' I') (GA.upSet S' J')
        hUI hUJ R).f (p + q)).hom (adjPairing (R := R) Q S hS I J hIJ (fullSupport Y) p q xp zq)) from
    regradeMap_eqToHom_rg _ φQ.total_eq (p + q) hpq hpq' _]
  rw [show ((partialTransport φS I J I' J' hI hJ R).f r).hom _ =
    (RegradedPairing.atDegree (twistedChains (Q'.restrict S' hS') R I' J' (fullSupport Y')) p hp').inv
      (((twistedTransport φS I J I' J' hI hJ R).f p).hom xp) from
    regradeMap_eqToHom_rg _ φS.total_eq p hp hp' _]
  have hvt : ((vectorTransport ψc R).f 0).hom
      ((RegradedPairing.atDegree (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) q hq).inv zq) =
    (RegradedPairing.atDegree (vectorChains R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')) q hq').inv
      (((vectorChainsTransport ψc R).f q).hom zq) := by
    have hde : (GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) : ℤ) =
        (GA.dimE Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ') : ℤ) :=
      congrArg (fun k : ℕ => (k : ℤ)) (dimE_eq ψc)
    exact regradeMap_eqToHom_rg (vectorChainsTransport ψc R) hde q hq hq' zq
  rw [hvt, adjoinRel_rg Q' S' hS' I' J' hI'J' (fullSupport Y') r p q hp' hq' hpq']
  congr 1
  apply fixedVal_injective R Q'.lab Finset.univ _ _ (p + q)
  change twistMap (φQ.fin _ _ φQ.mem_univ) R _ _ (rawTransport φQ _ _ _ _ hUI hUJ R) (p + q)
      (TensorProduct.map ((HA.pairMap R _ _ (extendDeformation Q S hS I J hIJ)
          (extendDeformation_mapsTo Q S hS I J hIJ (fullSupport Y))).f (p + q)).hom' LinearMap.id
        (adjoinRaw Q.lab R S _ p q
          (fixedVal R (Q.restrict S hS).lab Finset.univ _ _ p xp)
          (fixedVal R Q.lab _ _ _ q zq))) =
    TensorProduct.map ((HA.pairMap R _ _ (extendDeformation Q' S' hS' I' J' hI'J')
        (extendDeformation_mapsTo Q' S' hS' I' J' hI'J' (fullSupport Y'))).f (p + q)).hom' LinearMap.id
      (adjoinRaw Q'.lab R S' _ p q
        (twistMap (φS.fin _ _ φS.mem_univ) R _ _ (rawTransport φS I J I' J' hI hJ R) p
          (fixedVal R (Q.restrict S hS).lab Finset.univ _ _ p xp))
        (twistMap ψc R _ _ (originPairIso R (obsEq ψc)).hom q
          (fixedVal R Q.lab _ _ _ q zq)))
  generalize fixedVal R (Q.restrict S hS).lab Finset.univ _ _ p xp = A
  generalize fixedVal R Q.lab _ _ _ q zq = B
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
  | tmul a u =>
    induction B using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    | tmul b v =>
      rw [adjoinRaw_tmul]
      dsimp only [twistMap]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, adjoinRaw_tmul]
      congr 1
      · have hmf : Set.MapsTo (deformTo φS I J I' J' hI hJ)
            (supp (Q.restrict S hS) I J (fullSupport Y))ᶜ
            (supp (Q'.restrict S' hS') I' J' (fullSupport Y'))ᶜ :=
          fun y' hy' hq' => hy' ((deformTo_mem_supp_iff φS I J I' J' hI hJ y').1 hq')
        have hmg : Set.MapsTo (⟨obsEq ψc, (obsEq ψc).continuous⟩ :
            C(GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ),
              GA.E Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')))
            ({0}ᶜ) ({0}ᶜ) :=
          fun v' hv' h0' => hv' ((obsEq ψc).map_eq_zero_iff.mp h0')
        have hsq : HA.pairMap R _ _ (extendDeformation Q S hS I J hIJ)
            (extendDeformation_mapsTo Q S hS I J hIJ (fullSupport Y)) ≫
            rawTransport φQ (GA.upSet S I) (GA.upSet S J) (GA.upSet S' I') (GA.upSet S' J') hUI hUJ R =
          HA.pairMap R _ _
            ((deformTo φS I J I' J' hI hJ).prodMap ⟨obsEq ψc, (obsEq ψc).continuous⟩)
            (HA.relativeShuffleSet_mapsTo
              (deformTo φS I J I' J' hI hJ) ⟨obsEq ψc, (obsEq ψc).continuous⟩ hmf hmg) ≫
            HA.pairMap R _ _ (extendDeformation Q' S' hS' I' J' hI'J')
              (extendDeformation_mapsTo Q' S' hS' I' J' hI'J' (fullSupport Y')) := by
          unfold rawTransport
          rw [HA.pairMap_comp, HA.pairMap_comp]
          apply RelativePartial.pairCongr
          rintro ⟨y, w⟩
          exact deformTo_extendDeformation φQ S S' hS hS' hSS' I J hIJ I' J' hI'J' hI hJ hUI hUJ y w
        have hsq' := ConcreteCategory.congr_hom (congrArg (fun k => k.f (p + q)) hsq)
          (HA.relativeShuffle R _ _ p q a b)
        refine hsq'.trans ?_
        exact congrArg (((HA.pairMap R _ _ (extendDeformation Q' S' hS' I' J' hI'J')
          (extendDeformation_mapsTo Q' S' hS' I' J' hI'J' (fullSupport Y'))).f (p + q)).hom)
          (adjoin_pairMap_shuffle (R := R) _ _ _ _
            (deformTo φS I J I' J' hI hJ) ⟨obsEq ψc, (obsEq ψc).continuous⟩ hmf hmg p q a b)
      · exact dualObsMap_adjoinDual (R := R) φQ S S' hS hS' hSS' u v

private theorem adjoinRel_transport_heq {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (I J : Finset ↥S) (hIJ : I ⊆ J) (I' J' : Finset ↥S') (hI'J' : I' ⊆ J')
    (U₁ V₁ : Finset κ') (hU₁ : U₁ = GA.upSet S' I') (hV₁ : V₁ = GA.upSet S' J')
    (hI : ∀ a, a ∈ I ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ I')
    (hJ : ∀ a, a ∈ J ↔ (atlasMapRestrict φQ S S' hS hS' hSS').idx a ∈ J')
    (hUI : ∀ b, b ∈ GA.upSet S I ↔ φQ.idx b ∈ U₁)
    (hUJ : ∀ b, b ∈ GA.upSet S J ↔ φQ.idx b ∈ V₁)
    (r : ℤ)
    (x : ((partialRel (Q.restrict S hS) R I J).obj (fullSupport Y)).X r)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (z' : (vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')).X 0)
    (hz_eq : ((vectorTransport (atlasMapComplFinIso φQ S S' hSS') R).f 0).hom z = z') :
    HEq (((partialTransport φQ (GA.upSet S I) (GA.upSet S J) U₁ V₁ hUI hUJ R).f r).hom
          (((adjoinRel Q R S hS I J hIJ (fullSupport Y)).f r).hom
            (HA.tensorIn ((partialRel (Q.restrict S hS) R I J).obj (fullSupport Y))
              (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r r 0 (add_zero r)
              (x ⊗ₜ[R] z))))
      (((adjoinRel Q' R S' hS' I' J' hI'J' (fullSupport Y')).f r).hom
        (HA.tensorIn ((partialRel (Q'.restrict S' hS') R I' J').obj (fullSupport Y'))
          (vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')) r r 0 (add_zero r)
          (((partialTransport (atlasMapRestrict φQ S S' hS hS' hSS') I J I' J' hI hJ R).f r).hom x ⊗ₜ[R] z'))) := by
  subst hU₁ hV₁ hz_eq
  exact heq_of_eq (adjoinRel_transport (R := R) φQ S S' hS hS' hSS' I J hIJ I' J' hI'J' hI hJ hUI hUJ r x z)

theorem virtualTransport_extend {Q : GA.Atlas Y κ e} {Q' : GA.Atlas Y' κ' e'} (φQ : AtlasMap Q Q')
    (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (hQ'S' : GA.UnitsAt (Q'.restrict S' hS').lab R)
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom z = 0)
    (z' : (vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')).X 0)
    (hz' : ((vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')).d 0 1).hom z' = 0)
    (hz_eq : ((vectorTransport (atlasMapComplFinIso φQ S S' hSS') R).f 0).hom z = z') :
    (tensorCycle _ _ z hz ≫ extendVirtualRel Q R hQ S hS hQS (fullSupport Y)) ≫
        virtualTransport φQ R hQ hQ' =
      virtualTransport (atlasMapRestrict φQ S S' hS hS' hSS') R hQS hQ'S' ≫
        (tensorCycle _ _ z' hz' ≫ extendVirtualRel Q' R hQ' S' hS' hQ'S' (fullSupport Y')) := by
  let φS := atlasMapRestrict φQ S S' hS hS' hSS'
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  change reindexSum φQ.intervalEmb φQ.intervalEmb.strictMono _ q
      (HA.flagSumMap (relDiagramTransport φQ R hQ hQ') q
        ((extendVirtualRel Q R hQ S hS hQS (fullSupport Y)).f q
          (HA.tensorIn _ _ q q 0 (add_zero q)
            (HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x) ⊗ₜ[R] z)))) =
    (extendVirtualRel Q' R hQ' S' hS' hQ'S' (fullSupport Y')).f q
      (HA.tensorIn _ _ q q 0 (add_zero q)
        (reindexSum φS.intervalEmb φS.intervalEmb.strictMono _ q
          (HA.flagSumMap (relDiagramTransport φS R hQS hQ'S') q
            (HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ x))) ⊗ₜ[R] z'))
  rw [extendVirtualRel_flag Q R hQ S hS hQS (fullSupport Y) q q 0 (add_zero q) π σ x z]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rw [extendVirtualRel_flag Q' R hQ' S' hS' hQ'S' (fullSupport Y') q q 0 (add_zero q) π
    (pushFlag φS.intervalEmb φS.intervalEmb.strictMono σ) _ z']
  have hup : ∀ (I : Finset ↥S), φQ.intervalEmb (GA.upSet S I) = GA.upSet S' (φS.intervalEmb I) := by
    intro I
    ext c
    obtain ⟨b, rfl⟩ := φQ.idx.surjective c
    rw [← φQ.mem_intervalEmb, GA.mem_upSet, GA.mem_upSet]
    constructor
    · rintro ⟨hb, hI⟩
      exact ⟨(hSS' b).1 hb, (φS.mem_intervalEmb I ⟨b, hb⟩).1 hI⟩
    · rintro ⟨hb', hI'⟩
      have hb : b ∈ S := (hSS' b).2 hb'
      exact ⟨hb, (φS.mem_intervalEmb I ⟨b, hb⟩).2 hI'⟩
  have hflag : pushFlag φQ.intervalEmb φQ.intervalEmb.strictMono (extendFlag S σ) =
      extendFlag S' (pushFlag φS.intervalEmb φS.intervalEmb.strictMono σ) := by
    ext i a
    exact Finset.ext_iff.mp (hup (σ i)) a
  have key : ∀ (τ₁ τ₂ : HA.BarFlag (Finset κ') π) (hτ : τ₁ = τ₂)
      (w₁ : (HA.flagValue (relDiagram Q' R hQ' (fullSupport Y')) τ₁).X (q + (π : ℤ)))
      (w₂ : (HA.flagValue (relDiagram Q' R hQ' (fullSupport Y')) τ₂).X (q + (π : ℤ))),
      HEq w₁ w₂ →
      HA.flagSumIn (relDiagram Q' R hQ' (fullSupport Y')) π q
        (HA.flagIn (relDiagram Q' R hQ' (fullSupport Y')) π (q + (π : ℤ)) τ₁ w₁) =
      HA.flagSumIn (relDiagram Q' R hQ' (fullSupport Y')) π q
        (HA.flagIn (relDiagram Q' R hQ' (fullSupport Y')) π (q + (π : ℤ)) τ₂ w₂) := by
    intro τ₁ τ₂ hτ w₁ w₂ hw
    subst hτ
    cases eq_of_heq hw
    rfl
  refine key _ _ hflag _ _ ?_
  exact adjoinRel_transport_heq (R := R) φQ S S' hS hS' hSS'
    (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
    (φS.intervalEmb (σ 0)) (φS.intervalEmb (σ (Fin.last π)))
    (φS.intervalEmb.monotone (σ.monotone (Fin.zero_le _)))
    (φQ.intervalEmb (GA.upSet S (σ 0))) (φQ.intervalEmb (GA.upSet S (σ (Fin.last π))))
    (hup (σ 0)) (hup (σ (Fin.last π)))
    (φS.mem_intervalEmb _) (φS.mem_intervalEmb _)
    (φQ.mem_intervalEmb _) (φQ.mem_intervalEmb _)
    (q + (π : ℤ)) x z z' hz_eq

theorem virtualTransport_faceComponent {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
    {P' : GA.Atlas X' ι' d'} {Q' : GA.Atlas Y' κ' e'}
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (hP' : GA.UnitsAt P'.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (S : Set κ) [Fintype ↥S] (S' : Set κ') [Fintype ↥S']
    (hS : GA.RestrictionValid Q S) (hS' : GA.RestrictionValid Q' S')
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (hQ'S' : GA.UnitsAt (Q'.restrict S' hS').lab R)
    (r : AtlasMap P (Q.restrict S hS)) (r' : AtlasMap P' (Q'.restrict S' hS'))
    (φP : AtlasMap P P') (φQ : AtlasMap Q Q')
    (hSS' : ∀ b, b ∈ S ↔ φQ.idx b ∈ S')
    (hcomm : atlasMapComp r (atlasMapRestrict φQ S S' hS hS' hSS') = atlasMapComp φP r')
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom z = 0)
    (z' : (vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')).X 0)
    (hz' : ((vectorMinus R Q'.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset κ')).d 0 1).hom z' = 0)
    (hz_eq : ((vectorTransport (atlasMapComplFinIso φQ S S' hSS') R).f 0).hom z = z') :
    faceComponent P Q hP hQ S hS hQS r z hz ≫ virtualTransport φQ R hQ hQ' =
      virtualTransport φP R hP hP' ≫ faceComponent P' Q' hP' hQ' S' hS' hQ'S' r' z' hz' := by
  unfold faceComponent
  rw [Category.assoc, virtualTransport_extend φQ hQ hQ' S S' hS hS' hQS hQ'S' hSS' z hz z' hz' hz_eq,
    ← Category.assoc, virtualTransport_comp r (atlasMapRestrict φQ S S' hS hS' hSS') hP hQS hQ'S',
    hcomm, ← virtualTransport_comp φP r' hP hP' hQ'S', Category.assoc]

end ExtendComm

/-! ### Commutation with `pushOp` -/

section PushComm

variable {X Y S₁ S₂ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}

private theorem atDegree_hom_heq {C₁ C₂ : RegradedPairing.Chain R} (hC : C₁ = C₂)
    {d : ℤ} {p : ℕ} {n : ℤ} (hp : d - (p : ℤ) = n)
    {y₁ : (RegradedPairing.rg d C₁).X n} {y₂ : (RegradedPairing.rg d C₂).X n}
    (hy : HEq y₁ y₂) :
    HEq ((RegradedPairing.atDegree C₁ p hp).hom y₁)
      ((RegradedPairing.atDegree C₂ p hp).hom y₂) := by
  subst hC
  cases eq_of_heq hy
  rfl

private theorem atDegree_inv_heq {C₁ C₂ : RegradedPairing.Chain R} (hC : C₁ = C₂)
    {d : ℤ} {p : ℕ} {n : ℤ} (hp : d - (p : ℤ) = n)
    {x₁ : C₁.X p} {x₂ : C₂.X p} (hx : HEq x₁ x₂) :
    HEq ((RegradedPairing.atDegree C₁ p hp).inv x₁)
      ((RegradedPairing.atDegree C₂ p hp).inv x₂) := by
  subst hC
  cases eq_of_heq hx
  rfl

private theorem pushComp_transport_heq
    (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e)
    (hvA : ClosedStratumValid SA) (hvB : ClosedStratumValid SB)
    {s t : S₁} (hst : s ≤ t) {s' t' : S₂} (hst' : s' ≤ t')
    (k : ℤ) (hdimA : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (hdimB : SB.baseStrata.dim t' = SB.baseStrata.dim s' + k)
    (φs : AtlasMap (closedAtlas SA hvA s) (closedAtlas SB hvB s'))
    (φt : AtlasMap (closedAtlas SA hvA t) (closedAtlas SB hvB t'))
    (hlab : φt.toLabelIso = φs.toLabelIso)
    (hchart : ∀ I K hK hK' (y : (closedAtlas SA hvA s).charts.space I),
      (φt.chart I K hK' ⟨y.val, le_trans y.property hst⟩).val = (φs.chart I K hK y).val)
    (I J : Finset ι) (K L K₂ L₂ : Finset κ) (hK₂ : K₂ = K) (hL₂ : L₂ = L)
    (hI : ∀ a, a ∈ I ↔ φs.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φs.idx a ∈ L)
    (hI' : ∀ a, a ∈ I ↔ φt.idx a ∈ K₂) (hJ' : ∀ a, a ∈ J ↔ φt.idx a ∈ L₂)
    (n n' : ℤ) (en : n' = n + k)
    (y : ((partialRel (closedAtlas SA hvA s) R I J).obj (closedK SA (fullSupport X) s)).X n)
    (y₁ : ((partialRel (closedAtlas SA hvA s) R I J).obj (fullSupport _)).X n)
    (hy₁ : HEq y y₁)
    (z₁ : ((partialRel (closedAtlas SB hvB s') R K L).obj (closedK SB (fullSupport Y) s')).X n)
    (hz₁ : HEq z₁ (((partialTransport φs I J K L hI hJ R).f n).hom y₁))
    (y₂ : ((partialRel (closedAtlas SA hvA t) R I J).obj (fullSupport _)).X n')
    (hy₂ : HEq y₂ (pushComp SA hvA R (fullSupport X) hst k hdimA I J n n' en y)) :
    HEq (pushComp SB hvB R (fullSupport Y) hst' k hdimB K L n n' en z₁)
      (((partialTransport φt I J K₂ L₂ hI' hJ' R).f n').hom y₂) := by
  cases hK₂
  cases hL₂
  have htot_s : SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) =
      SB.baseStrata.dim s' + (GA.dimE SB.atlas.lab Finset.univ : ℤ) := φs.total_eq
  have hKs : closedK SA (fullSupport X) s = fullSupport _ := Subtype.ext Set.preimage_univ
  have hKt : closedK SA (fullSupport X) t = fullSupport _ := Subtype.ext Set.preimage_univ
  have hKs' : closedK SB (fullSupport Y) s' = fullSupport _ := Subtype.ext Set.preimage_univ
  have hKt' : closedK SB (fullSupport Y) t' = fullSupport _ := Subtype.ext Set.preimage_univ
  by_cases hn : n ≤ SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  swap
  · have hz10 : z₁ = 0 := RegradedPairing.high
      (twistedChains (closedAtlas SB hvB s') R K L (closedK SB (fullSupport Y) s'))
      (by change SB.baseStrata.dim s' + (GA.dimE SB.atlas.lab Finset.univ : ℤ) < n; omega) z₁
    have hy20 : y₂ = 0 := RegradedPairing.high
      (twistedChains (closedAtlas SA hvA t) R I J (fullSupport _))
      (by change SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) < n'; rw [hdimA]; omega) y₂
    subst hz10
    subst hy20
    simp only [map_zero]
    have hzero : ∀ {K₁ K₂ : KSet (closedStratum SB.baseStrata t')} (hK : K₁ = K₂),
        HEq (0 : ((partialRel (closedAtlas SB hvB t') R K L).obj K₁).X n')
          (0 : ((partialRel (closedAtlas SB hvB t') R K L).obj K₂).X n') := by
      intro K₁ K₂ hK
      subst hK
      rfl
    exact hzero hKt'
  set p : ℕ := (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - n).toNat
  have hpA : SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (p : ℤ) = n := by omega
  have hpA' : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (p : ℤ) = n' := by
    rw [hdimA]; omega
  have hpB : SB.baseStrata.dim s' + (GA.dimE SB.atlas.lab Finset.univ : ℤ) - (p : ℤ) = n := by
    omega
  have hpB' : SB.baseStrata.dim t' + (GA.dimE SB.atlas.lab Finset.univ : ℤ) - (p : ℤ) = n' := by
    rw [hdimB]; omega
  obtain ⟨yp, rfl⟩ : ∃ yp, (RegradedPairing.atDegree
      (twistedChains (closedAtlas SA hvA s) R I J (closedK SA (fullSupport X) s)) p hpA).inv yp = y :=
    ⟨(RegradedPairing.atDegree _ p hpA).hom y, RegradedPairing.repack _ p hpA y⟩
  obtain ⟨yp₁, rfl⟩ : ∃ yp₁, (RegradedPairing.atDegree
      (twistedChains (closedAtlas SA hvA s) R I J (fullSupport _)) p hpA).inv yp₁ = y₁ :=
    ⟨(RegradedPairing.atDegree _ p hpA).hom y₁, RegradedPairing.repack _ p hpA y₁⟩
  obtain ⟨zp₁, rfl⟩ : ∃ zp₁, (RegradedPairing.atDegree
      (twistedChains (closedAtlas SB hvB s') R K L (closedK SB (fullSupport Y) s')) p hpB).inv zp₁ = z₁ :=
    ⟨(RegradedPairing.atDegree _ p hpB).hom z₁, RegradedPairing.repack _ p hpB z₁⟩
  obtain ⟨yp₂, rfl⟩ : ∃ yp₂, (RegradedPairing.atDegree
      (twistedChains (closedAtlas SA hvA t) R I J (fullSupport _)) p hpA').inv yp₂ = y₂ :=
    ⟨(RegradedPairing.atDegree _ p hpA').hom y₂, RegradedPairing.repack _ p hpA' y₂⟩
  have hC_sA : twistedChains (closedAtlas SA hvA s) R I J (closedK SA (fullSupport X) s) =
      twistedChains (closedAtlas SA hvA s) R I J (fullSupport _) :=
    congrArg (twistedChains (closedAtlas SA hvA s) R I J) hKs
  have hC_tA : twistedChains (closedAtlas SA hvA t) R I J (fullSupport _) =
      twistedChains (closedAtlas SA hvA t) R I J (closedK SA (fullSupport X) t) :=
    congrArg (twistedChains (closedAtlas SA hvA t) R I J) hKt.symm
  have hC_sB : twistedChains (closedAtlas SB hvB s') R K L (closedK SB (fullSupport Y) s') =
      twistedChains (closedAtlas SB hvB s') R K L (fullSupport _) :=
    congrArg (twistedChains (closedAtlas SB hvB s') R K L) hKs'
  have hC_tB : twistedChains (closedAtlas SB hvB t') R K L (closedK SB (fullSupport Y) t') =
      twistedChains (closedAtlas SB hvB t') R K L (fullSupport _) :=
    congrArg (twistedChains (closedAtlas SB hvB t') R K L) hKt'
  have hyp : HEq yp yp₁ := by
    have := atDegree_hom_heq (R := R) hC_sA hpA hy₁
    rw [RegradedPairing.unpack, RegradedPairing.unpack] at this
    exact this
  have h1 := regradeMap_eqToHom_rg (twistedTransport φs I J K L hI hJ R) φs.total_eq p hpA hpB yp₁
  have hzp : HEq zp₁ (((twistedTransport φs I J K L hI hJ R).f p).hom yp₁) := by
    have htmp := atDegree_hom_heq (R := R) hC_sB hpB (hz₁.trans (heq_of_eq h1))
    rw [RegradedPairing.unpack] at htmp
    exact htmp.trans (heq_of_eq (RegradedPairing.unpack _ p hpB _))
  have h3 := regradeShift_rg
    (fun i => ((fixStratum SA hvA I J R (fullSupport X) hst).f i).hom) _ _ _ _
    (by rw [hdimA]; omega) p hpA hpA' yp
  have hyp₂ : HEq yp₂ (((fixStratum SA hvA I J R (fullSupport X) hst).f p).hom yp) := by
    have htmp := atDegree_hom_heq (R := R) hC_tA hpA' (hy₂.trans (heq_of_eq h3))
    rw [RegradedPairing.unpack] at htmp
    exact htmp.trans (heq_of_eq (RegradedPairing.unpack _ p hpA' _))
  have h2 := regradeShift_rg
    (fun i => ((fixStratum SB hvB K L R (fullSupport Y) hst').f i).hom) _ _ _ _
    (by rw [hdimB]; omega) p hpB hpB' zp₁
  have h4 := regradeMap_eqToHom_rg (twistedTransport φt I J K L hI' hJ' R) φt.total_eq p hpA' hpB' yp₂
  refine (heq_of_eq h2).trans ((atDegree_inv_heq (R := R) hC_tB hpB' ?_).trans (heq_of_eq h4).symm)
  have hfix_heq : ∀ {K₁ K₂ : KSet (closedStratum SB.baseStrata t')} (hK : K₁ = K₂)
      (x₁ : (twistedChains (closedAtlas SB hvB t') R K L K₁).X p)
      (x₂ : (twistedChains (closedAtlas SB hvB t') R K L K₂).X p),
      HEq (fixedVal R SB.atlas.lab Finset.univ _ _ p x₁)
        (fixedVal R SB.atlas.lab Finset.univ _ _ p x₂) →
      HEq x₁ x₂ := by
    intro K₁ K₂ hK x₁ x₂ h
    subst hK
    exact heq_of_eq (fixedVal_injective R SB.atlas.lab Finset.univ _ _ p (eq_of_heq h))
  refine hfix_heq hKt' _ _ ?_
  have hval_heq : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {μ : Type} [DecidableEq μ] [Fintype μ] {m : ℤ}
      (A : GA.Atlas Z μ m) (P Q : Finset μ)
      {K₁ K₂ : KSet Z} (hK : K₁ = K₂)
      (x₁ : (twistedChains A R P Q K₁).X p)
      (x₂ : (twistedChains A R P Q K₂).X p),
      HEq x₁ x₂ →
      HEq (fixedVal R A.lab Finset.univ _ _ p x₁) (fixedVal R A.lab Finset.univ _ _ p x₂) := by
    intro Z _ _ _ μ _ _ m A P Q K₁ K₂ hK x₁ x₂ hx
    subst hK
    cases eq_of_heq hx
    rfl
  have hzp_val : HEq (fixedVal R SB.atlas.lab Finset.univ _ _ p zp₁)
      (fixedVal R SB.atlas.lab Finset.univ _ _ p (((twistedTransport φs I J K L hI hJ R).f p).hom yp₁)) :=
    hval_heq (closedAtlas SB hvB s') K L hKs' zp₁ _ hzp
  have hyp₂_val : HEq (fixedVal R SA.atlas.lab Finset.univ _ _ p yp₂)
      (fixedVal R SA.atlas.lab Finset.univ _ _ p (((fixStratum SA hvA I J R (fullSupport X) hst).f p).hom yp)) :=
    hval_heq (closedAtlas SA hvA t) I J hKt.symm yp₂ _ hyp₂
  have hyp_val : HEq (fixedVal R SA.atlas.lab Finset.univ _ _ p yp)
      (fixedVal R SA.atlas.lab Finset.univ _ _ p yp₁) :=
    hval_heq (closedAtlas SA hvA s) I J hKs yp yp₁ hyp
  have hidx : φt.idx = φs.idx := congrArg LabelIso.idx hlab
  have hdual : dualObsMap (φs.fin _ _ φs.mem_univ) R = dualObsMap (φt.fin _ _ φt.mem_univ) R := by
    change dualObsMap (φs.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R =
      dualObsMap (φt.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R
    rw [hlab]
  have hmem_fullA : ∀ q, q ∈ (supp (closedAtlas SA hvA s) I J (fullSupport _))ᶜ →
      inclStratum SA hvA I J hst q ∈ (supp (closedAtlas SA hvA t) I J (fullSupport _))ᶜ := by
    intro q hq hq'
    rw [← hKs] at hq
    rw [← hKt] at hq'
    exact hq ((mem_supp_inclStratum SA hvA I J hst (fullSupport X) q).1 hq')
  have hmem_fullB : ∀ q, q ∈ (supp (closedAtlas SB hvB s') K L (fullSupport _))ᶜ →
      inclStratum SB hvB K L hst' q ∈ (supp (closedAtlas SB hvB t') K L (fullSupport _))ᶜ := by
    intro q hq hq'
    rw [← hKs'] at hq
    rw [← hKt'] at hq'
    exact hq ((mem_supp_inclStratum SB hvB K L hst' (fullSupport Y) q).1 hq')
  have hraw : rawTransport φs I J K L hI hJ R ≫
        HA.pairMap R (supp (closedAtlas SB hvB s') K L (fullSupport _))ᶜ
          (supp (closedAtlas SB hvB t') K L (fullSupport _))ᶜ
          (inclStratum SB hvB K L hst') hmem_fullB =
      HA.pairMap R (supp (closedAtlas SA hvA s) I J (fullSupport _))ᶜ
        (supp (closedAtlas SA hvA t) I J (fullSupport _))ᶜ
        (inclStratum SA hvA I J hst) hmem_fullA ≫
        rawTransport φt I J K L hI' hJ' R := by
    unfold rawTransport
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    intro q
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_)))
    · change obsEq (φs.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) q.val.1 =
        obsEq (φt.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) q.val.1
      rw [hlab]
      rfl
    · funext b
      change q.val.2.1 (φs.idx.symm b) = q.val.2.1 (φt.idx.symm b)
      rw [hidx]
    · exact (hchart J L hJ hJ' q.val.2.2).symm
  have hraw_f : ((HA.pairMap R (supp (closedAtlas SB hvB s') K L (fullSupport _))ᶜ
        (supp (closedAtlas SB hvB t') K L (fullSupport _))ᶜ
        (inclStratum SB hvB K L hst') hmem_fullB).f p).hom ∘ₗ
      ((rawTransport φs I J K L hI hJ R).f p).hom =
    ((rawTransport φt I J K L hI' hJ' R).f p).hom ∘ₗ
      ((HA.pairMap R (supp (closedAtlas SA hvA s) I J (fullSupport _))ᶜ
        (supp (closedAtlas SA hvA t) I J (fullSupport _))ᶜ
        (inclStratum SA hvA I J hst) hmem_fullA).f p).hom :=
    congrArg (fun u => (u.f p).hom) hraw
  have hpair_heq : ∀ {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
      {U₁ U₂ : Set Z₁} {V₁ V₂ : Set Z₂} (hU : U₁ = U₂) (hV : V₁ = V₂)
      (f : C(Z₁, Z₂)) (hf₁ : ∀ z, z ∈ U₁ → f z ∈ V₁) (hf₂ : ∀ z, z ∈ U₂ → f z ∈ V₂),
      HEq (HA.pairMap R U₁ V₁ f hf₁) (HA.pairMap R U₂ V₂ f hf₂) := by
    intro Z₁ Z₂ _ _ U₁ U₂ V₁ V₂ hU hV f hf₁ hf₂
    subst hU hV
    rfl
  -- Generalize the 4 supports to unify `closedK` with `fullSupport` without unfolding `partialRel`
  have hstep : ∀ {KsA : KSet (closedStratum SA.baseStrata s)}
      {KtA : KSet (closedStratum SA.baseStrata t)}
      {KsB : KSet (closedStratum SB.baseStrata s')}
      {KtB : KSet (closedStratum SB.baseStrata t')}
      (eKsA : KsA = fullSupport _) (eKtA : KtA = fullSupport _)
      (eKsB : KsB = fullSupport _) (eKtB : KtB = fullSupport _)
      (fA : HA.singularPair R (supp (closedAtlas SA hvA s) I J KsA)ᶜ ⟶
        HA.singularPair R (supp (closedAtlas SA hvA t) I J KtA)ᶜ)
      (fB : HA.singularPair R (supp (closedAtlas SB hvB s') K L KsB)ᶜ ⟶
        HA.singularPair R (supp (closedAtlas SB hvB t') K L KtB)ᶜ)
      (hfA : HEq fA (HA.pairMap R (supp (closedAtlas SA hvA s) I J (fullSupport _))ᶜ
        (supp (closedAtlas SA hvA t) I J (fullSupport _))ᶜ
        (inclStratum SA hvA I J hst) hmem_fullA))
      (hfB : HEq fB (HA.pairMap R (supp (closedAtlas SB hvB s') K L (fullSupport _))ᶜ
        (supp (closedAtlas SB hvB t') K L (fullSupport _))ᶜ
        (inclStratum SB hvB K L hst') hmem_fullB))
      (vA : (HA.singularPair R (supp (closedAtlas SA hvA s) I J KsA)ᶜ).X p ⊗[R]
        Module.Dual R (GA.ObsLine SA.atlas.lab Finset.univ R))
      (vA₁ : (HA.singularPair R (supp (closedAtlas SA hvA s) I J (fullSupport _))ᶜ).X p ⊗[R]
        Module.Dual R (GA.ObsLine SA.atlas.lab Finset.univ R))
      (eqvA : HEq vA vA₁)
      (vB : (HA.singularPair R (supp (closedAtlas SB hvB s') K L KsB)ᶜ).X p ⊗[R]
        Module.Dual R (GA.ObsLine SB.atlas.lab Finset.univ R))
      (eqvB : HEq vB (TensorProduct.map ((rawTransport φs I J K L hI hJ R).f p).hom
        (dualObsMap (φs.fin _ _ φs.mem_univ) R) vA₁))
      (vA₂ : (HA.singularPair R (supp (closedAtlas SA hvA t) I J (fullSupport _))ᶜ).X p ⊗[R]
        Module.Dual R (GA.ObsLine SA.atlas.lab Finset.univ R))
      (eqvA₂ : HEq vA₂ (TensorProduct.map ((fA.f p).hom)
        (LinearMap.id (M := Module.Dual R (GA.ObsLine SA.atlas.lab Finset.univ R))) vA)),
      HEq (TensorProduct.map ((fB.f p).hom)
          (LinearMap.id (M := Module.Dual R (GA.ObsLine SB.atlas.lab Finset.univ R))) vB)
        (TensorProduct.map ((rawTransport φt I J K L hI' hJ' R).f p).hom
          (dualObsMap (φt.fin _ _ φt.mem_univ) R) vA₂) := by
    intro KsA KtA KsB KtB eKsA eKtA eKsB eKtB fA fB hfA hfB vA vA₁ eqvA vB eqvB vA₂ eqvA₂
    subst eKsA eKtA eKsB eKtB
    cases eq_of_heq hfA
    cases eq_of_heq hfB
    cases eq_of_heq eqvA
    cases eq_of_heq eqvB
    cases eq_of_heq eqvA₂
    refine heq_of_eq ?_
    change ((TensorProduct.map _ _).comp (TensorProduct.map _ _)) vA₁ =
      ((TensorProduct.map _ _).comp (TensorProduct.map _ _)) vA₁
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      hdual, hraw_f]
  have hLHS : fixedVal R SB.atlas.lab Finset.univ _ _ p
        (((fixStratum SB hvB K L R (fullSupport Y) hst').f p).hom zp₁) =
      TensorProduct.map
        (((HA.pairMap R (supp (closedAtlas SB hvB s') K L (closedK SB (fullSupport Y) s'))ᶜ
          (supp (closedAtlas SB hvB t') K L (closedK SB (fullSupport Y) t'))ᶜ
          (inclStratum SB hvB K L hst')
          (fun q hq hq' => hq ((mem_supp_inclStratum SB hvB K L hst' (fullSupport Y) q).1 hq'))).f p).hom)
        (LinearMap.id (M := Module.Dual R (GA.ObsLine SB.atlas.lab Finset.univ R)))
        (fixedVal R SB.atlas.lab Finset.univ _ _ p zp₁) := rfl
  have hRHS : fixedVal R SB.atlas.lab Finset.univ _ _ p
        (((twistedTransport φt I J K L hI' hJ' R).f p).hom yp₂) =
      TensorProduct.map
        (((rawTransport φt I J K L hI' hJ' R).f p).hom)
        (dualObsMap (φt.fin _ _ φt.mem_univ) R)
        (fixedVal R SA.atlas.lab Finset.univ _ _ p yp₂) := rfl
  have hzp_val' : HEq (fixedVal R SB.atlas.lab Finset.univ _ _ p zp₁)
      (TensorProduct.map
        (((rawTransport φs I J K L hI hJ R).f p).hom)
        (dualObsMap (φs.fin _ _ φs.mem_univ) R)
        (fixedVal R SA.atlas.lab Finset.univ _ _ p yp₁)) := hzp_val
  have hyp₂_val' : HEq (fixedVal R SA.atlas.lab Finset.univ _ _ p yp₂)
      (TensorProduct.map
        (((HA.pairMap R (supp (closedAtlas SA hvA s) I J (closedK SA (fullSupport X) s))ᶜ
          (supp (closedAtlas SA hvA t) I J (closedK SA (fullSupport X) t))ᶜ
          (inclStratum SA hvA I J hst)
          (fun q hq hq' => hq ((mem_supp_inclStratum SA hvA I J hst (fullSupport X) q).1 hq'))).f p).hom)
        (LinearMap.id (M := Module.Dual R (GA.ObsLine SA.atlas.lab Finset.univ R)))
        (fixedVal R SA.atlas.lab Finset.univ _ _ p yp)) := hyp₂_val
  rw [hLHS, hRHS]
  exact hstep hKs hKt hKs' hKt' _ _
    (hpair_heq (congrArg (fun K => (supp (closedAtlas SA hvA s) I J K)ᶜ) hKs)
      (congrArg (fun K => (supp (closedAtlas SA hvA t) I J K)ᶜ) hKt)
      (inclStratum SA hvA I J hst) _ hmem_fullA)
    (hpair_heq (congrArg (fun M => (supp (closedAtlas SB hvB s') K L M)ᶜ) hKs')
      (congrArg (fun M => (supp (closedAtlas SB hvB t') K L M)ᶜ) hKt')
      (inclStratum SB hvB K L hst') _ hmem_fullB)
    _ _ hyp_val _ hzp_val' _ hyp₂_val'

theorem virtualTransport_pushOp
    (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e)
    (hvA : ClosedStratumValid SA) (hvB : ClosedStratumValid SB)
    (hA : GA.UnitsAt SA.atlas.lab R) (hB : GA.UnitsAt SB.atlas.lab R)
    {s t : S₁} (hst : s ≤ t) {s' t' : S₂} (hst' : s' ≤ t')
    (k : ℤ) (hdimA : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (hdimB : SB.baseStrata.dim t' = SB.baseStrata.dim s' + k)
    (φs : AtlasMap (closedAtlas SA hvA s) (closedAtlas SB hvB s'))
    (φt : AtlasMap (closedAtlas SA hvA t) (closedAtlas SB hvB t'))
    (hlab : φt.toLabelIso = φs.toLabelIso)
    (hchart : ∀ I K hK hK' (y : (closedAtlas SA hvA s).charts.space I),
      (φt.chart I K hK' ⟨y.val, le_trans y.property hst⟩).val = (φs.chart I K hK y).val)
    (m m' : ℤ) (em : m' = m + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hvA s) R hA (fullSupport _)) m) :
    pushOp SB hvB R hB (fullSupport _) hst' k hdimB m m' em
        (((virtualTransport φs R hA hB).f m).hom x) =
      ((virtualTransport φt R hA hB).f m').hom
        (pushOp SA hvA R hA (fullSupport _) hst k hdimA m m' em x) := by
  have key : (pushOp SB hvB R hB (fullSupport _) hst' k hdimB m m' em).comp
        ((virtualTransport φs R hA hB).f m).hom =
      ((virtualTransport φt R hA hB).f m').hom.comp
        (pushOp SA hvA R hA (fullSupport _) hst k hdimA m m' em) := by
    refine flagSum_linearMap_ext fun π σ y => ?_
    change pushOp SB hvB R hB (fullSupport _) hst' k hdimB m m' em
        (reindexSum φs.intervalEmb φs.intervalEmb.strictMono _ m
          (HA.flagSumMap (relDiagramTransport φs R hA hB) m
            (HA.flagSumIn _ π m (HA.flagIn _ π (m + (π : ℤ)) σ y)))) =
      reindexSum φt.intervalEmb φt.intervalEmb.strictMono _ m'
        (HA.flagSumMap (relDiagramTransport φt R hA hB) m'
          (pushOp SA hvA R hA (fullSupport _) hst k hdimA m m' em
            (HA.flagSumIn _ π m (HA.flagIn _ π (m + (π : ℤ)) σ y))))
    dsimp only [pushOp, stratumDiagram, closedK, fullSupport]
    simp only [Set.preimage_univ]
    rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in,
      flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in,
      reindexSum_in, reindexColumn_in]
    have hidx : φt.idx = φs.idx := congrArg LabelIso.idx hlab
    have hemb : φt.intervalEmb = φs.intervalEmb := by
      ext I b; simp [AtlasMap.intervalEmb, hidx]
    have hflag : pushFlag φs.intervalEmb φs.intervalEmb.strictMono σ =
        pushFlag φt.intervalEmb φt.intervalEmb.strictMono σ := by
      ext i a; exact Finset.ext_iff.mp (congrFun (congrArg DFunLike.coe hemb.symm) (σ i)) a
    have htrans : ∀ (τ₁ τ₂ : HA.BarFlag (Finset κ) π) (hτ : τ₁ = τ₂)
        (w₁ : (HA.flagValue (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) τ₁).X (m' + (π : ℤ)))
        (w₂ : (HA.flagValue (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) τ₂).X (m' + (π : ℤ))),
        HEq w₁ w₂ →
        HA.flagSumIn (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) π m'
          (HA.flagIn (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) π (m' + (π : ℤ)) τ₁ w₁) =
        HA.flagSumIn (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) π m'
          (HA.flagIn (relDiagram (closedAtlas SB hvB t') R hB (fullSupport _)) π (m' + (π : ℤ)) τ₂ w₂) := by
      intro τ₁ τ₂ hτ w₁ w₂ hw
      subst hτ
      cases eq_of_heq hw
      rfl
    have hK0 : φt.intervalEmb (σ 0) = φs.intervalEmb (σ 0) := by rw [hemb]
    have hKL : φt.intervalEmb (σ (Fin.last π)) = φs.intervalEmb (σ (Fin.last π)) := by rw [hemb]
    exact htrans _ _ hflag _ _
      (pushComp_transport_heq (R := R) SA SB hvA hvB hst hst' k hdimA hdimB φs φt hlab hchart
        (σ 0) (σ (Fin.last π))
        (φs.intervalEmb (σ 0)) (φs.intervalEmb (σ (Fin.last π)))
        (φt.intervalEmb (σ 0)) (φt.intervalEmb (σ (Fin.last π)))
        hK0 hKL
        (φs.mem_intervalEmb (σ 0)) (φs.mem_intervalEmb (σ (Fin.last π)))
        (φt.mem_intervalEmb (σ 0)) (φt.mem_intervalEmb (σ (Fin.last π)))
        (m + (π : ℤ)) (m' + (π : ℤ)) (by omega)
        _ y HEq.rfl _ HEq.rfl _ HEq.rfl)
  exact LinearMap.congr_fun key x

end PushComm

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActRel

end
