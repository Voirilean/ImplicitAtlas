import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.TransportPush
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.Basic

/-!
Helper lemmas for compatibility of `VA.virtualPush` (4.2.12) with the relative exterior product
`ext.rel` (6.3.1).
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary
  (shuffle_factor)

set_option maxHeartbeats 400000

section Helpers

variable {R : Type} [CommRing R]

theorem shiftSign_add (a b : ℤ) :
    HA.shiftSign R (a + b) = HA.shiftSign R a * HA.shiftSign R b := by
  have par : ∀ z : ℤ, HA.parityOf z = (z : ZMod 2) := fun _ => rfl
  unfold HA.shiftSign
  simp only [par, Int.cast_add]
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  rcases two (a : ZMod 2) with ha | ha <;> rcases two (b : ZMod 2) with hb | hb <;>
    simp [ha, hb, h11, h10]

theorem shiftSign_two_mul (a : ℤ) : HA.shiftSign R (2 * a) = 1 := by
  have par : HA.parityOf (2 * a) = 0 := by
    change ((2 * a : ℤ) : ZMod 2) = 0
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  unfold HA.shiftSign
  rw [par]
  simp

theorem castX_castX' {C : HA.ComplexOf R} {a b : ℤ} (h : a = b) (h' : b = a) (z : C.X a) :
    HA.castX C h' (HA.castX C h z) = z := by
  subst h
  rfl

theorem flag_vertex' {S : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    (F : HA.Diagram R S) (s : S) (q : ℤ)
    (z : (HA.flagValue F (HA.vertexFlag s)).X (q + ((0 : ℕ) : ℤ))) (h : q + ((0 : ℕ) : ℤ) = q) :
    HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) z) =
      ((HA.vertexIncl F s).f q).hom (HA.castX (F.obj s s le_rfl) h z) := by
  change _ = HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s)
    (HA.castX (HA.flagValue F (HA.vertexFlag s)) h.symm (HA.castX (F.obj s s le_rfl) h z)))
  exact congrArg (fun w => HA.flagSumIn F 0 q
    (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) w)) (castX_castX' h h.symm z).symm

theorem eq_zero_of_isZero {M : ModuleCat.{0} R} (h : Limits.IsZero M) (v : M) : v = 0 :=
  congrArg (fun f : M ⟶ M => f.hom v) (h.eq_of_src (𝟙 M) 0)

private theorem latticePath_zero_unique (π : HA.LatticePath 0 0) :
    π.pos = fun _ => (0, 0) := by
  funext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  exact π.start

theorem latticePath_zero_subsingleton : Subsingleton (HA.LatticePath 0 0) where
  allEq a b := by
    have h : a.pos = b.pos := (latticePath_zero_unique a).trans (latticePath_zero_unique b).symm
    cases a; cases b
    simp only at h
    subst h
    rfl

def latticePathZero : HA.LatticePath 0 0 where
  pos _ := (0, 0)
  start := rfl
  stop := rfl
  step k := Fin.elim0 k

theorem latticePathZero_invCount : latticePathZero.invCount = 0 := by
  unfold HA.LatticePath.invCount
  exact Finset.sum_empty

private theorem prodChain_comp_equiv {E F E' F' G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G)
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F')
    (hΦ : ∀ z : E × F, Φ z = Φ' (α z.1, β z.2))
    (p q n : ℕ) (h : p + q = n)
    (a : (HA.singularPair R ({0}ᶜ : Set E)).X p)
    (b : (HA.singularPair R ({0}ᶜ : Set F)).X q) :
    ExteriorDual.prodChain R Φ p q n h a b =
      ExteriorDual.prodChain R Φ' p q n h
        (((originPairIso R α).hom.f p).hom' a) (((originPairIso R β).hom.f q).hom' b) := by
  subst h
  have hα : Set.MapsTo (⟨α, α.continuous⟩ : C(E, E')) ({0}ᶜ : Set E) ({0}ᶜ : Set E') :=
    fun v hv h0 => hv (α.map_eq_zero_iff.mp h0)
  have hβ : Set.MapsTo (⟨β, β.continuous⟩ : C(F, F')) ({0}ᶜ : Set F) ({0}ᶜ : Set F') :=
    fun w hw h0 => hw (β.map_eq_zero_iff.mp h0)
  have hsh : ((HA.pairMap R _ _ ((⟨α, α.continuous⟩ : C(E, E')).prodMap ⟨β, β.continuous⟩)
        (HA.relativeShuffleSet_mapsTo ⟨α, α.continuous⟩ ⟨β, β.continuous⟩ hα hβ)).f (p + q)).hom'
      (HA.relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b) =
    HA.relativeShuffle R ({0}ᶜ : Set E') ({0}ᶜ : Set F') p q
      (((originPairIso R α).hom.f p).hom' a) (((originPairIso R β).hom.f q).hom' b) :=
    adjoin_pairMap_shuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) ({0}ᶜ : Set E') ({0}ᶜ : Set F')
      ⟨α, α.continuous⟩ ⟨β, β.continuous⟩ hα hβ p q a b
  have hcomp : HA.pairMap R _ _ ((⟨α, α.continuous⟩ : C(E, E')).prodMap ⟨β, β.continuous⟩)
        (HA.relativeShuffleSet_mapsTo ⟨α, α.continuous⟩ ⟨β, β.continuous⟩ hα hβ) ≫
      HA.pairMap R _ _ (ExteriorDual.prodMapC Φ') (ExteriorDual.prod_mapsTo Φ') =
    HA.pairMap R _ _ (ExteriorDual.prodMapC Φ) (ExteriorDual.prod_mapsTo Φ) := by
    rw [HA.pairMap_comp]
    exact RelativePartial.pairCongr fun z => (hΦ z).symm
  change ((HA.pairMap R _ _ (ExteriorDual.prodMapC Φ) (ExteriorDual.prod_mapsTo Φ)).f (p + q)).hom'
      (HA.relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b) =
    ((HA.pairMap R _ _ (ExteriorDual.prodMapC Φ') (ExteriorDual.prod_mapsTo Φ')).f (p + q)).hom'
      (HA.relativeShuffle R ({0}ᶜ : Set E') ({0}ᶜ : Set F') p q
        (((originPairIso R α).hom.f p).hom' a) (((originPairIso R β).hom.f q).hom' b))
  rw [← hsh, ← hcomp]
  rfl

private theorem prodClass_comp_equiv {E F E' F' G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G)
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F')
    (hΦ : ∀ z : E × F, Φ z = Φ' (α z.1, β z.2))
    (p q n : ℕ) (h : p + q = n)
    (x : (HA.singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (HA.singularPair R ({0}ᶜ : Set F)).cycles q) :
    ExteriorDual.prodClass R Φ p q n h x y =
      ExteriorDual.prodClass R Φ' p q n h
        ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x)
        ((HomologicalComplex.cyclesMap (originPairIso R β).hom q).hom y) := by
  have hc : ExteriorDual.prodCycle R Φ p q n h x y =
      ExteriorDual.prodCycle R Φ' p q n h
        ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x)
        ((HomologicalComplex.cyclesMap (originPairIso R β).hom q).hom y) := by
    apply (show Function.Injective ((HA.singularPair R ({0}ᶜ : Set G)).iCycles n).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    have m₂ := CategoryTheory.congr_fun
      (HomologicalComplex.cyclesMap_i (originPairIso R α).hom p) x
    have m₃ := CategoryTheory.congr_fun
      (HomologicalComplex.cyclesMap_i (originPairIso R β).hom q) y
    rw [ExteriorDual.prodCycle_rep, ExteriorDual.prodCycle_rep,
      prodChain_comp_equiv Φ Φ' α β hΦ p q n h]
    exact congr (congrArg (fun a => ⇑(ExteriorDual.prodChain R Φ' p q n h a)) m₂.symm) m₃.symm
  rw [ExteriorDual.prodClass_apply, ExteriorDual.prodClass_apply, hc]

private theorem dual_mapIso_cancel {E E' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (α : E ≃L[ℝ] E') (p : ℕ)
    (u : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set E)).homology p))
    (x : (HA.singularPair R ({0}ᶜ : Set E)).cycles p) :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
          (originPairIso R α)).inv.hom.dualMap u)
        (((HA.singularPair R ({0}ᶜ : Set E')).homologyπ p).hom
          ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x)) =
      u (((HA.singularPair R ({0}ᶜ : Set E)).homologyπ p).hom x) := by
  change u ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
      (originPairIso R α)).inv.hom)
    (((HA.singularPair R ({0}ᶜ : Set E')).homologyπ p).hom
      ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x))) = _
  have hπ : ((HA.singularPair R ({0}ᶜ : Set E')).homologyπ p).hom
        ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
        (originPairIso R α)).hom.hom)
        (((HA.singularPair R ({0}ᶜ : Set E)).homologyπ p).hom x) :=
    (congrArg (fun f => f.hom x)
      (HomologicalComplex.homologyπ_naturality (originPairIso R α).hom p)).symm
  rw [hπ]
  have hinv := congrArg (fun f => f.hom (((HA.singularPair R ({0}ᶜ : Set E)).homologyπ p).hom x))
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
      (originPairIso R α)).hom_inv_id
  exact congrArg u hinv

private theorem prodDual_comp_equiv {E F E' F' G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G)
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F')
    (hΦ : ∀ z : E × F, Φ z = Φ' (α z.1, β z.2))
    {p q p' q' n : ℕ} (ep : p = p') (eq : q = q')
    (h : p + q = n) (h' : p' + q' = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (hp' : Module.finrank ℝ E' = p') (hq' : Module.finrank ℝ F' = q')
    (u : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set F)).homology q)) :
    ExteriorDual.prodDual R Φ p q n h hp hq u v =
      ExteriorDual.prodDual R Φ' p' q' n h' hp' hq'
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
              (originPairIso R α) ≪≫
            eqToIso (congrArg (fun k => (HA.singularPair R ({0}ᶜ : Set E')).homology k)
              ep)).inv.hom.dualMap u)
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q).mapIso
              (originPairIso R β) ≪≫
            eqToIso (congrArg (fun k => (HA.singularPair R ({0}ᶜ : Set F')).homology k)
              eq)).inv.hom.dualMap v) := by
  subst ep; subst eq
  simp only [eqToIso_refl, Iso.trans_refl]
  symm
  apply ExteriorDual.prodDual_unique
  intro x y
  rw [prodClass_comp_equiv Φ Φ' α β hΦ p q n h x y, ExteriorDual.prodDual_apply]
  exact congrArg₂ (· * ·) (dual_mapIso_cancel α p u x) (dual_mapIso_cancel β q v y)

private theorem finIsoOfLabels_obs_heq {ν μ : Type}
    {L : GA.Labels.{0, 0} ν} {M : GA.Labels.{0, 0} μ} {I : Finset ν} {K : Finset μ}
    (e : ↥I ≃ ↥K) (h : ∀ a : ↥I, labelAt L a.1 = labelAt M (e a).1)
    (a : ↥I) (v : L.E a.1) :
    HEq ((finIsoOfLabels e h).obs a v) v :=
  (Classical.choose_spec (Classical.choose_spec (indexLabel_iso (h a)))).2.1 v

private theorem offset_component_regrade (d m : ℤ)
    {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (k : ℕ) (x : C.X k) :
    (Offset.component d m f (m - (k : ℤ))).hom
        (HA.castX ((HA.regradeFunctor R (d + m)).obj C) (add_sub_assoc d m (k : ℤ))
          ((HA.regradeIso R (d + m) C k).inv x)) =
      (HA.regradeIso R m D k).inv ((f.f k).hom x) := by
  have hle : m - (k : ℤ) ≤ m := by omega
  unfold Offset.component
  rw [dif_pos hle]
  have hk : (m - (m - (k : ℤ))).toNat = k := by omega
  have hcast : ∀ (n : ℕ) (hn : n = k) (h1 : (chainIndex (d + m)).f n = d + (m - (k : ℤ)))
      (h2 : (chainIndex m).f n = m - (k : ℤ)),
      ((D.extendXIso (chainIndex m) h2).inv.hom)
        ((f.f n).hom
          ((C.extendXIso (chainIndex (d + m)) h1).hom.hom
            (HA.castX ((HA.regradeFunctor R (d + m)).obj C) (add_sub_assoc d m (k : ℤ))
              ((HA.regradeIso R (d + m) C k).inv x)))) =
      (HA.regradeIso R m D k).inv ((f.f k).hom x) := by
    rintro n hn h1 h2
    subst hn
    have h1' : ∀ (q : ℤ) (hq : d + m - (n : ℤ) = q),
        (C.extendXIso (chainIndex (d + m)) hq).hom.hom
          (HA.castX ((HA.regradeFunctor R (d + m)).obj C) hq
            ((HA.regradeIso R (d + m) C n).inv x)) = x := by
      rintro q rfl
      exact CategoryTheory.congr_fun (HA.regradeIso R (d + m) C n).inv_hom_id x
    rw [h1' (d + (m - (n : ℤ))) (add_sub_assoc d m (n : ℤ))]
    rfl
  exact hcast (m - (m - (k : ℤ))).toNat hk _ _

private theorem regrade_map_inv_eq {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D)
    {m m' : ℕ} (hm : m = m') (k : ℕ) (x : C.X k) :
    (((HA.regradeFunctor R (m : ℤ)).map f ≫
          eqToHom (congrArg (fun r : ℕ => (HA.regradeFunctor R (r : ℤ)).obj D) hm)).f
        ((m : ℤ) - (k : ℤ))).hom
        ((HA.regradeIso R (m : ℤ) C k).inv x) =
      (((HA.regradeFunctor R (m' : ℤ)).obj D).XIsoOfEq
          (show (m' : ℤ) - (k : ℤ) = (m : ℤ) - (k : ℤ) by rw [hm])).hom.hom
        ((HA.regradeIso R (m' : ℤ) D k).inv ((f.f k).hom x)) := by
  subst hm
  rw [eqToHom_refl, Category.comp_id]
  exact ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.regrade_map_inv
    (m : ℤ) f k x

end Helpers

section ExteriorPushBase

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {R : Type} [CommRing R]

def inlFinIso (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hlab : P.lab = productLabels A.lab B.lab) :
    FinIso A.lab Finset.univ (P.lab.restrict (Set.range Sum.inl)) Finset.univ :=
  finIsoOfLabels (M := P.lab.restrict (Set.range Sum.inl)) (univInlEquiv ι κ) (fun _ => by
    rw [hlab]; rfl)

def inrFinIso (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hlab : P.lab = productLabels A.lab B.lab) :
    FinIso B.lab Finset.univ P.lab
      (Finset.univ \ GA.upSet (Set.range (Sum.inl : ι → ι ⊕ κ)) Finset.univ) :=
  finIsoOfLabels (M := P.lab) (univInrEquiv ι κ) (fun _ => by
    rw [hlab]; rfl)

private theorem isProductObsEquiv_eq_adjoinEquiv (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hlab : P.lab = productLabels A.lab B.lab)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ) (z : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) :
    Φ z = adjoinEquiv P.lab (Set.range Sum.inl)
      (obsEq (inlFinIso A B P hlab) z.1, obsEq (inrFinIso A B P hlab) z.2) := by
  funext ⟨c, hc⟩
  cases c with
  | inl a =>
    have hvec := Adjoin.vec_in (Set.range (Sum.inl : ι → ι ⊕ κ)) P.lab
      (obsEq (inlFinIso A B P hlab) z.1) (obsEq (inrFinIso A B P hlab) z.2)
      ⟨Sum.inl a, hc⟩ ⟨a, rfl⟩
    change Φ z ⟨Sum.inl a, hc⟩ = Adjoin.vec (Set.range Sum.inl) P.lab _ _ ⟨Sum.inl a, hc⟩
    rw [hvec]
    have hobs_ap : obsEq (inlFinIso A B P hlab) z.1
        ⟨⟨Sum.inl a, ⟨a, rfl⟩⟩, Finset.mem_univ _⟩ =
        (inlFinIso A B P hlab).obs ⟨a, Finset.mem_univ a⟩ (z.1 ⟨a, Finset.mem_univ a⟩) :=
      obsEq_apply (inlFinIso A B P hlab) z.1 ⟨a, Finset.mem_univ a⟩
    rw [hobs_ap]
    exact eq_of_heq ((hΦ.1 z a).trans (finIsoOfLabels_obs_heq _ _ ⟨a, Finset.mem_univ a⟩ _).symm)
  | inr b =>
    have hnot : (Sum.inr b : ι ⊕ κ) ∉ Set.range (Sum.inl : ι → ι ⊕ κ) := by
      rintro ⟨a, ha⟩
      exact Sum.inl_ne_inr ha
    have hvec := Adjoin.vec_out (Set.range (Sum.inl : ι → ι ⊕ κ)) P.lab
      (obsEq (inlFinIso A B P hlab) z.1) (obsEq (inrFinIso A B P hlab) z.2)
      ⟨Sum.inr b, hc⟩ hnot
    change Φ z ⟨Sum.inr b, hc⟩ = Adjoin.vec (Set.range Sum.inl) P.lab _ _ ⟨Sum.inr b, hc⟩
    rw [hvec]
    have hobs_ap : obsEq (inrFinIso A B P hlab) z.2
        ⟨Sum.inr b, by
          rw [Finset.mem_sdiff, GA.mem_upSet]
          refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨⟨a, ha⟩, _⟩
          exact Sum.inl_ne_inr ha⟩ =
        (inrFinIso A B P hlab).obs ⟨b, Finset.mem_univ b⟩ (z.2 ⟨b, Finset.mem_univ b⟩) :=
      obsEq_apply (inrFinIso A B P hlab) z.2 ⟨b, Finset.mem_univ b⟩
    rw [hobs_ap]
    exact eq_of_heq ((hΦ.2 z b).trans (finIsoOfLabels_obs_heq _ _ ⟨b, Finset.mem_univ b⟩ _).symm)

theorem partialPush_component (A : GA.Atlas X₁ ι d) (I : Finset ι)
    (k : ℕ) (x : (twistedChains A R I I (fullSupport X₁)).X k) :
    ((VA.partialPush A R I I).f ((GA.dimE A.lab Finset.univ : ℤ) - (k : ℤ))).hom
        (HA.castX ((partialRel A R I I).obj (fullSupport X₁)) (add_sub_assoc d _ _)
          ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
            (twistedChains A R I I (fullSupport X₁)) k).inv x)) =
      (HA.regradeIso R (GA.dimE A.lab Finset.univ : ℤ)
        (vectorChains R A.lab Finset.univ) k).inv
        (((twistedObstruction A R I I).f k).hom x) :=
  offset_component_regrade d (GA.dimE A.lab Finset.univ : ℤ) (twistedObstruction A R I I) k x

theorem vectorTransport_component {ν μ : Type} [DecidableEq ν] [DecidableEq μ]
    {L : GA.Labels.{0, 0} ν} {M : GA.Labels.{0, 0} μ} {I : Finset ν} {K : Finset μ}
    (ψ : FinIso L I M K) (k : ℕ) (x : (vectorChains R L I).X k) :
    ((vectorTransport ψ R).f ((GA.dimE L I : ℤ) - (k : ℤ))).hom
        ((HA.regradeIso R (GA.dimE L I : ℤ) (vectorChains R L I) k).inv x) =
      ((vectorMinus R M K).XIsoOfEq
          (show (GA.dimE M K : ℤ) - (k : ℤ) = (GA.dimE L I : ℤ) - (k : ℤ) by
            rw [dimE_eq ψ])).hom.hom
        ((HA.regradeIso R (GA.dimE M K : ℤ) (vectorChains R M K) k).inv
          (((vectorChainsTransport ψ R).f k).hom x)) :=
  regrade_map_inv_eq (vectorChainsTransport ψ R) (dimE_eq ψ) k x

theorem partialPush_sign_eq
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hlab : P.lab = productLabels A.lab B.lab) (k₂ : ℕ) :
    HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e) =
      HA.shiftSign R (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))) *
        HA.shiftSign R ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) *
          ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
            (k₂ : ℤ))) := by
  have hd1 : (GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) =
      (GA.dimE A.lab Finset.univ : ℤ) := by
    exact_mod_cast (dimE_eq (inlFinIso A B P hlab)).symm
  have hd2 : (GA.dimE P.lab
        (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) =
      (GA.dimE B.lab Finset.univ : ℤ) := by
    exact_mod_cast (dimE_eq (inrFinIso A B P hlab)).symm
  rw [hd1, hd2, ← shiftSign_add]
  have hexp : (d + (GA.dimE A.lab Finset.univ : ℤ)) *
        (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e =
      (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))) +
        (GA.dimE A.lab Finset.univ : ℤ) * ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))) +
        2 * ((GA.dimE A.lab Finset.univ : ℤ) * e) := by ring
  rw [hexp, shiftSign_add, shiftSign_two_mul, mul_one]

private theorem rawObstruction_originPair_comp
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ν : Type} [DecidableEq ν] [Fintype ν] {m : ℤ} {R : Type} [CommRing R]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (A : GA.Atlas X ν m) (I : Finset ν) (α : GA.E A.lab Finset.univ ≃L[ℝ] E')
    (g : M₁ →ₗ[R] M₂) (k : ℕ)
    (v : ((HA.singularPair R (supp A I I (fullSupport X))ᶜ).X k) ⊗[R] M₁) :
    TensorProduct.map ((originPairIso R α).hom.f k).hom' g
        (TensorProduct.map ((rawObstruction A R I I).f k).hom' LinearMap.id v) =
      TensorProduct.map
        ((HA.pairMap R (supp A I I (fullSupport X))ᶜ ({0}ᶜ : Set E')
          ((ContinuousMap.mk α α.continuous).comp (obstructionProj A I I))
          (fun _ hz h0 => obstructionProj_mapsTo A I I hz (α.map_eq_zero_iff.mp h0))).f k).hom'
        g v := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  have hp : rawObstruction A R I I ≫ (originPairIso R α).hom =
      HA.pairMap R (supp A I I (fullSupport X))ᶜ ({0}ᶜ : Set E')
        ((ContinuousMap.mk α α.continuous).comp (obstructionProj A I I))
        (fun _ hz h0 => obstructionProj_mapsTo A I I hz (α.map_eq_zero_iff.mp h0)) := by
    unfold rawObstruction originPairIso
    rw [HA.pairMap_comp]
  have hp' : ((originPairIso R α).hom.f k).hom' ∘ₗ ((rawObstruction A R I I).f k).hom' = _ :=
    congrArg (fun m => (m.f k).hom') hp
  rw [hp']

private theorem tensorPair_dual_pull
    {R : Type} [CommRing R]
    {C₁ C₂ C₃ C₁' C₂' M₁ M₂ M₁' M₂' M₃ : Type}
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
    [AddCommGroup C₁'] [Module R C₁'] [AddCommGroup C₂'] [Module R C₂']
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    [AddCommGroup M₃] [Module R M₃]
    (sh : C₁' →ₗ[R] C₂' →ₗ[R] C₃)
    (μ₁ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (μ₂ : M₁' →ₗ[R] M₂' →ₗ[R] M₃)
    (f₁ : C₁ →ₗ[R] C₁') (f₂ : C₂ →ₗ[R] C₂')
    (g₁ : M₁ →ₗ[R] M₁') (g₂ : M₂ →ₗ[R] M₂')
    (hμ : ∀ u v, μ₁ u v = μ₂ (g₁ u) (g₂ v))
    (a : C₁ ⊗[R] M₁) (b : C₂ ⊗[R] M₂) :
    TwistedShuffle.tensorPair sh μ₂ (TensorProduct.map f₁ g₁ a) (TensorProduct.map f₂ g₂ b) =
      TwistedShuffle.tensorPair sh μ₁
        (TensorProduct.map f₁ LinearMap.id a) (TensorProduct.map f₂ LinearMap.id b) := by
  have h1 : TensorProduct.map f₁ g₁ a =
      TensorProduct.map LinearMap.id g₁ (TensorProduct.map f₁ LinearMap.id a) :=
    LinearMap.congr_fun
      (show TensorProduct.map f₁ g₁ =
          TensorProduct.map LinearMap.id g₁ ∘ₗ TensorProduct.map f₁ LinearMap.id by
        rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]) a
  have h2 : TensorProduct.map f₂ g₂ b =
      TensorProduct.map LinearMap.id g₂ (TensorProduct.map f₂ LinearMap.id b) :=
    LinearMap.congr_fun
      (show TensorProduct.map f₂ g₂ =
          TensorProduct.map LinearMap.id g₂ ∘ₗ TensorProduct.map f₂ LinearMap.id by
        rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]) b
  rw [h1, h2]
  exact (TwistedShuffle.tensorPair_map sh μ₁ sh μ₂ LinearMap.id g₁ LinearMap.id g₂
    LinearMap.id LinearMap.id (fun _ _ => rfl) hμ _ _).symm.trans (by
      rw [TensorProduct.map_id]; rfl)

theorem partialPush_tensor_match
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hlab : P.lab = productLabels A.lab B.lab) (I₁ : Finset ι) (I₂ : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (ψ : C(↥(deform A I₁ I₁) × ↥(deform B I₂ I₂),
      ↥(deform P (productIndex I₁ I₂) (productIndex I₁ I₂))))
    (hψ : Set.MapsTo ψ
      (HA.relativeShuffleSet (supp A I₁ I₁ (fullSupport X₁))ᶜ (supp B I₂ I₂ (fullSupport X₂))ᶜ)
      (supp P (productIndex I₁ I₂) (productIndex I₁ I₂) (fullSupport (X₁ × X₂)))ᶜ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (hψ_obs : ∀ z, (ψ z).val.1 = Φ (z.1.val.1, z.2.val.1))
    (k₁ k₂ : ℕ)
    (x' : (twistedChains A R I₁ I₁ (fullSupport X₁)).X k₁)
    (y' : (twistedChains B R I₂ I₂ (fullSupport X₂)).X k₂) :
    TensorProduct.map
        ((rawObstruction P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f (k₁ + k₂)).hom'
        LinearMap.id
        (TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (k₁ + k₂)).hom' LinearMap.id
          (TwistedShuffle.tensorPair
            (HA.relativeShuffle R (supp A I₁ I₁ (fullSupport X₁))ᶜ
              (supp B I₂ I₂ (fullSupport X₂))ᶜ k₁ k₂)
            (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
              (GA.dimE P.lab Finset.univ) hdim
              (finrank_obstruction _ _) (finrank_obstruction _ _))
            (fixedVal R A.lab Finset.univ _ _ k₁ x')
            (fixedVal R B.lab Finset.univ _ _ k₂ y'))) =
      TensorProduct.map ((HA.pairMap R _ _
          ⟨adjoinEquiv P.lab (Set.range Sum.inl),
            (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
          (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))).f (k₁ + k₂)).hom'
        LinearMap.id
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R
            ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
            ({0}ᶜ : Set (GA.E P.lab
              (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))) k₁ k₂)
          (adjoinDual P.lab R (Set.range Sum.inl))
          (TensorProduct.map ((originPairIso R (obsEq (inlFinIso A B P hlab))).hom.f k₁).hom'
            (dualObsMap (inlFinIso A B P hlab) R)
            (TensorProduct.map ((rawObstruction A R I₁ I₁).f k₁).hom' LinearMap.id
              (fixedVal R A.lab Finset.univ _ _ k₁ x')))
          (TensorProduct.map ((originPairIso R (obsEq (inrFinIso A B P hlab))).hom.f k₂).hom'
            (dualObsMap (inrFinIso A B P hlab) R)
            (TensorProduct.map ((rawObstruction B R I₂ I₂).f k₂).hom' LinearMap.id
              (fixedVal R B.lab Finset.univ _ _ k₂ y')))) := by
  have hdual_eq : ∀ (u : Module.Dual R (GA.ObsLine A.lab Finset.univ R))
      (v : Module.Dual R (GA.ObsLine B.lab Finset.univ R)),
      ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
        (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _)
        u v =
      adjoinDual P.lab R (Set.range Sum.inl)
        (dualObsMap (inlFinIso A B P hlab) R u) (dualObsMap (inrFinIso A B P hlab) R v) :=
    fun u v => prodDual_comp_equiv Φ (adjoinEquiv P.lab (Set.range Sum.inl))
      (obsEq (inlFinIso A B P hlab)) (obsEq (inrFinIso A B P hlab))
      (isProductObsEquiv_eq_adjoinEquiv A B P hlab Φ hΦ)
      (dimE_eq (inlFinIso A B P hlab)) (dimE_eq (inrFinIso A B P hlab))
      hdim (adjoin_dimE P.lab (Set.range Sum.inl))
      (finrank_obstruction _ _) (finrank_obstruction _ _)
      (finrank_obstruction _ _) (finrank_obstruction _ _) u v
  rw [rawObstruction_originPair_comp A I₁ (obsEq (inlFinIso A B P hlab))
      (dualObsMap (inlFinIso A B P hlab) R) k₁ _,
    rawObstruction_originPair_comp B I₂ (obsEq (inrFinIso A B P hlab))
      (dualObsMap (inrFinIso A B P hlab) R) k₂ _]
  have hpull := tensorPair_dual_pull
    (HA.relativeShuffle R
      ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
      ({0}ᶜ : Set (GA.E P.lab
        (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))) k₁ k₂)
    (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
      (GA.dimE P.lab Finset.univ) hdim
      (finrank_obstruction _ _) (finrank_obstruction _ _))
    (adjoinDual P.lab R (Set.range Sum.inl))
    ((HA.pairMap R (supp A I₁ I₁ (fullSupport X₁))ᶜ
      ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
      ((ContinuousMap.mk (obsEq (inlFinIso A B P hlab))
        (obsEq (inlFinIso A B P hlab)).continuous).comp (obstructionProj A I₁ I₁))
      (fun _ hz h0 => obstructionProj_mapsTo A I₁ I₁ hz
        ((obsEq (inlFinIso A B P hlab)).map_eq_zero_iff.mp h0))).f k₁).hom'
    ((HA.pairMap R (supp B I₂ I₂ (fullSupport X₂))ᶜ
      ({0}ᶜ : Set (GA.E P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ)))
      ((ContinuousMap.mk (obsEq (inrFinIso A B P hlab))
        (obsEq (inrFinIso A B P hlab)).continuous).comp (obstructionProj B I₂ I₂))
      (fun _ hz h0 => obstructionProj_mapsTo B I₂ I₂ hz
        ((obsEq (inrFinIso A B P hlab)).map_eq_zero_iff.mp h0))).f k₂).hom'
    (dualObsMap (inlFinIso A B P hlab) R)
    (dualObsMap (inrFinIso A B P hlab) R)
    hdual_eq
    (fixedVal R A.lab Finset.univ _ _ k₁ x')
    (fixedVal R B.lab Finset.univ _ _ k₂ y')
  refine Eq.trans ?_ (congrArg
    (TensorProduct.map
      ((HA.pairMap R (HA.relativeShuffleSet
          ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
          ({0}ᶜ : Set (GA.E P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))))
        ({0}ᶜ : Set (GA.E P.lab Finset.univ))
        ⟨adjoinEquiv P.lab (Set.range Sum.inl),
          (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
        (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))).f (k₁ + k₂)).hom'
      LinearMap.id) hpull.symm)
  symm
  exact shuffle_factor
    ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
    ({0}ᶜ : Set (GA.E P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ)))
    ({0}ᶜ : Set (GA.E P.lab Finset.univ))
    (supp A I₁ I₁ (fullSupport X₁))ᶜ
    (supp B I₂ I₂ (fullSupport X₂))ᶜ
    (supp P (productIndex I₁ I₂) (productIndex I₁ I₂) (fullSupport (X₁ × X₂)))ᶜ
    ((ContinuousMap.mk (obsEq (inlFinIso A B P hlab))
      (obsEq (inlFinIso A B P hlab)).continuous).comp (obstructionProj A I₁ I₁))
    (fun z hz h0 => obstructionProj_mapsTo A I₁ I₁ hz
      ((obsEq (inlFinIso A B P hlab)).map_eq_zero_iff.mp h0))
    ((ContinuousMap.mk (obsEq (inrFinIso A B P hlab))
      (obsEq (inrFinIso A B P hlab)).continuous).comp (obstructionProj B I₂ I₂))
    (fun z hz h0 => obstructionProj_mapsTo B I₂ I₂ hz
      ((obsEq (inrFinIso A B P hlab)).map_eq_zero_iff.mp h0))
    (obstructionProj P (productIndex I₁ I₂) (productIndex I₁ I₂))
    (obstructionProj_mapsTo P (productIndex I₁ I₂) (productIndex I₁ I₂))
    ⟨adjoinEquiv P.lab (Set.range Sum.inl),
      (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))
    ψ hψ
    (fun z => by
      change (ψ z).val.1 = adjoinEquiv P.lab (Set.range Sum.inl)
        (obsEq (inlFinIso A B P hlab) z.1.val.1, obsEq (inrFinIso A B P hlab) z.2.val.1)
      rw [hψ_obs z]
      exact isProductObsEquiv_eq_adjoinEquiv A B P hlab Φ hΦ (z.1.val.1, z.2.val.1))
    (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
      (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
    k₁ k₂ (fixedVal R A.lab Finset.univ _ _ k₁ x') (fixedVal R B.lab Finset.univ _ _ k₂ y')

end ExteriorPushBase

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
