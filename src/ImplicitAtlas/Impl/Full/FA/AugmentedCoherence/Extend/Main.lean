import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Compose

/-!
XT3_FLOER_AUG_TERMS_EXT: the maps decreasing `u` of (7.3.3) satisfy the unit and composition
laws.  On a strict flag such a map is the exterior product of the chains of the deformation space
with the fixed fundamental cycle of the added obstruction spaces, pushed along the maps of
deformation spaces (Pardon (4.2.1), (4.2.13), Definition 7.2.4).
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### The augmented data -/

section Flow

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) (t : FlowTriple P)

theorem enlI_restr {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u)
    (I : Finset (cornerIndex D A.index t u)) :
    enlI (restrMap data t hs h) I = I.image (restrIdx A.index h) := by
  ext b
  rw [GA.mem_upSet, Finset.mem_image]
  constructor
  · rintro ⟨hb, hm⟩
    obtain ⟨a, ha, e⟩ := Finset.mem_map.1 hm
    exact ⟨a, ha, congrArg Subtype.val e⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, Finset.mem_map.2 ⟨a, ha, rfl⟩⟩

theorem image_restr_self (u : D.X.Strata t) (I : Finset (cornerIndex D A.index t u)) :
    I.image (restrIdx A.index (le_refl u)) = I := by
  have e : (restrIdx A.index (le_refl u) :
      cornerIndex D A.index t u → cornerIndex D A.index t u) = id := funext fun _ => rfl
  rw [e, Finset.image_id]

/-- The product of the fixed cycles of two steps is the fixed cycle of the composite step. -/
theorem top_comp {u'' u' u : D.X.Strata t} (h' : u'' ≤ u') (h : u' ≤ u)
    (ed : GA.dimE (A.atlas t u').atlas.lab
          (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ) +
        GA.dimE (A.atlas t u'').atlas.lab
          (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ) =
        GA.dimE (A.atlas t u'').atlas.lab
          (Finset.univ \ GA.upSet (Set.range (restrIdx A.index (h'.trans h))) Finset.univ)) :
    tprod R (addedCoords data t h' h) ed ed (finrank_obstruction _ _) (finrank_obstruction _ _)
        (topVal R _ _ (data.restrCycle t u' u h).val)
        (topVal R _ _ (data.restrCycle t u'' u' h').val) =
      topVal R _ _ (data.restrCycle t u'' u (h'.trans h)).val := by
  set L₁ := (A.atlas t u').atlas.lab
  set L₂ := (A.atlas t u'').atlas.lab
  set J₁ : Finset (cornerIndex D A.index t u') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ with hJ₁
  set J₂ : Finset (cornerIndex D A.index t u'') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ with hJ₂
  set J₃ : Finset (cornerIndex D A.index t u'') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index (h'.trans h))) Finset.univ with hJ₃
  have hw : castTop R ed (tr R (addedCoords data t h' h) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂)
      (mul R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂)) (GA.dimE L₁ J₁)
        (GA.dimE L₂ J₂) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂) rfl (finrank_obstruction _ _)
        (finrank_obstruction _ _) (topVal R L₁ J₁ (data.restrCycle t u' u h).val)
        (topVal R L₂ J₂ (data.restrCycle t u'' u' h').val))) =
      topVal R L₂ J₃ (data.restrCycle t u'' u (h'.trans h)).val := by
    have hU : J₃ = firstAdded t h' h ∪ J₂ := firstAdded_union t h' h
    have hd : Disjoint (firstAdded t h' h) J₂ := firstAdded_disjoint t h' h
    have e3 : (data.restrCycle t u'' u (h'.trans h)).val =
        mulV R L₂ (firstAdded t h' h) J₂ J₃ hU hd
          (vt R (firstIso data t h' h) (data.restrCycle t u' u h).val)
          (data.restrCycle t u'' u' h').val := by
      rw [cycle_first data t h' h]
      exact cycleProd_union R L₂ (data.seedAt t u'') (firstAdded t h' h) J₂ J₃ hU hd
    have e1 : GA.dimE L₁ J₁ = GA.dimE L₂ (firstAdded t h' h) := dimE_eq (firstIso data t h' h)
    have hf : Module.finrank ℝ (GA.E L₂ (firstAdded t h' h)) = GA.dimE L₁ J₁ := by
      rw [finrank_obstruction]
      exact e1.symm
    have key := mul_tr R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂))
      (joinEq L₂ (firstAdded t h' h) J₂ J₃ hU hd) (obsEq (firstIso data t h' h))
      (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (addedCoords data t h' h) (fun _ _ => rfl)
      (GA.dimE L₁ J₁) (GA.dimE L₂ J₂) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂) rfl
      (finrank_obstruction _ _) (finrank_obstruction _ _) hf (finrank_obstruction _ _)
      (topVal R L₁ J₁ (data.restrCycle t u' u h).val)
      (topVal R L₂ J₂ (data.restrCycle t u'' u' h').val)
    rw [tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (fun _ => rfl)] at key
    rw [← key, e3, topVal_mulV, topVal_vt]
    unfold mulTop
    exact (mul_castTop R (joinEq L₂ (firstAdded t h' h) J₂ J₃ hU hd) e1 rfl ed rfl
      (dim_join L₂ hU hd) hf (finrank_obstruction _ _) (finrank_obstruction _ _)
      (finrank_obstruction _ _) _ _).symm
  rw [← hw]
  have gen : ∀ (n : ℕ) (hn : GA.dimE L₁ J₁ + GA.dimE L₂ J₂ = n)
      (h1 : Module.finrank ℝ (GA.E L₁ J₁) = GA.dimE L₁ J₁)
      (h2 : Module.finrank ℝ (GA.E L₂ J₂) = GA.dimE L₂ J₂)
      (x : Top R (GA.E L₁ J₁) (GA.dimE L₁ J₁)) (y : Top R (GA.E L₂ J₂) (GA.dimE L₂ J₂)),
      tprod R (addedCoords data t h' h) hn hn h1 h2 x y =
        castTop R hn (tr R (addedCoords data t h' h) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂)
          (mul R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂)) (GA.dimE L₁ J₁)
            (GA.dimE L₂ J₂) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂) rfl h1 h2 x y)) := by
    intro n hn h1 h2 x y
    subst hn
    have k := tprod_trw R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂))
      (addedCoords data t h' h) (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁))
      (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (addedCoords data t h' h) (fun _ _ => rfl)
      rfl rfl h1 h2 h1 h2 x y
    rw [trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁)) (fun _ => rfl),
      trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (fun _ => rfl)] at k
    exact k
  exact gen _ ed _ _ _ _

/-- The identification of a stratum with itself does not move the chart points. -/
theorem restr_self (u : D.X.Strata t) (I : Finset (cornerIndex D A.index t u))
    (y : (A.atlas t u).atlas.charts.space I)
    (hy : (A.atlas t u).chartLevel I y ≤ ⟨u, le_refl u⟩) :
    HEq (data.ident.restr t u u (le_refl u) I ⟨y, hy⟩) y := by
  have inj : ∀ (K : Finset (cornerIndex D A.index t u)) (_ : K = I)
      (z : (A.atlas t u).atlas.charts.space K)
      (hz : (A.atlas t u).chartLevel K z ≤ ⟨u, le_refl u⟩),
      HEq (data.ident.restr t u u (le_refl u) I ⟨y, hy⟩)
        (data.ident.restr t u u (le_refl u) K ⟨z, hz⟩) → HEq y z := by
    intro K hK z hz hh
    subst hK
    have := (data.ident.restr t u u (le_refl u) K).injective (eq_of_heq hh)
    exact heq_of_eq (congrArg Subtype.val this)
  have hz : (A.atlas t u).chartLevel _ (data.ident.restr t u u (le_refl u) I ⟨y, hy⟩) ≤
      ⟨u, le_refl u⟩ := Subtype.coe_le_coe.1 (((A.atlas t u).chartLevel _ _).2)
  exact (inj _ (image_restr_self t u I) _ hz
    (data.ident.restr_trans t u u u (le_refl u) (le_refl u) I y hy hy hz)).symm

theorem restr_congr {u' u : D.X.Strata t} (h : u' ≤ u)
    {K K' : Finset (cornerIndex D A.index t u)} (hK : K = K')
    (a : (A.atlas t u).atlas.charts.space K) (b : (A.atlas t u).atlas.charts.space K')
    (hab : HEq a b) (ha : (A.atlas t u).chartLevel K a ≤ ⟨u', h⟩)
    (hb : (A.atlas t u).chartLevel K' b ≤ ⟨u', h⟩) :
    HEq (data.ident.restr t u' u h K ⟨a, ha⟩) (data.ident.restr t u' u h K' ⟨b, hb⟩) := by
  subst hK
  obtain rfl := eq_of_heq hab
  rfl

theorem spaceCast_heq' {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d) {I J : Finset ι} (e : I = J)
    (x : B.charts.space I) : HEq (spaceCast B.charts e x) x := by
  subst e
  rfl

theorem closed_heq {s u : D.X.Strata t} (h : s ≤ u)
    {K K' : Finset (cornerIndex D A.index t u)} (hK : K = K')
    (a : (closedA data t h).charts.space K) (b : (closedA data t h).charts.space K')
    (hab : HEq a.val b.val) : HEq a b := by
  subst hK
  exact heq_of_eq (Subtype.ext (eq_of_heq hab))

theorem triple_heq {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d) {K K' : Finset ι} (hK : K = K')
    {V W : Type} {a a' : V} {b b' : W} {c : B.charts.space K} {c' : B.charts.space K'}
    (ha : a = a')
    (hb : b = b') (hc : HEq c c') : HEq (a, b, c) (a', b', c') := by
  subst hK ha hb
  obtain rfl := eq_of_heq hc
  rfl

theorem extend_self {s u : D.X.Strata t} (hs : s ≤ u) :
    extendMap data t hs (le_refl u) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext (relDiagram (closedA data t hs) R (data.units t u) (fullSupport _)) q _ _
    fun p σ y => ?_
  let φ := restrMap data t hs (le_refl u)
  refine (enl_flag R φ (data.restrCycle t u u (le_refl u)).val (data.units t u)
    (data.units t u) (data.restrCycle t u u (le_refl u)).closed p q σ y).trans ?_
  have hI : ∀ I : Finset (cornerIndex D A.index t u), enlI φ I = I := fun I =>
    (enlI_restr R data t hs (le_refl u) I).trans (image_restr_self t u I)
  refine flag_congr R (relDiagram (closedA data t hs) R (data.units t u) (fullSupport _)) p q
    (DFunLike.ext _ _ fun k => hI (σ k)) _ _ ?_
  have hJ : (Finset.univ \ GA.upSet (Set.range (restrIdx A.index (le_refl u))) Finset.univ :
      Finset (cornerIndex D A.index t u)) = ∅ :=
    Finset.eq_empty_of_forall_not_mem fun a ha =>
      (mem_added t (le_refl u) a).1 ha ⟨a, rfl⟩
  have hw : topVal R (A.atlas t u).atlas.lab _ (data.restrCycle t u u (le_refl u)).val =
      castTop R (dim_empty (A.atlas t u).atlas.lab _ hJ)
        (unitTop R (finrank_empty (A.atlas t u).atlas.lab _ hJ)) := by
    have e : (data.restrCycle t u u (le_refl u)).val =
        unitV R (A.atlas t u).atlas.lab _ hJ :=
      CycleProduct.cycleProd_empty R (A.atlas t u).atlas.lab (data.seedAt t u) _ hJ
    rw [e, topVal_unitV]
  have hΦ : ∀ e : GA.E (A.atlas t u).atlas.lab Finset.univ, enlΦ φ (e, 0) = e := by
    intro e
    funext a
    obtain ⟨a, ha⟩ := a
    exact eq_of_heq (obsCoords_old data t (le_refl u) e 0 a)
  refine enlMap_self R (closedA data t hs) φ hJ (data.restrCycle t u u (le_refl u)).val hw hI hΦ
    (fun I J ee y => ?_) _ _ _ _ _
  refine triple_heq (closedA data t hs) (hI J) (hΦ y.val.1) ?_ ?_
  · funext a
    have ha : a ∈ Set.range (restrIdx A.index (le_refl u)) := ⟨a, rfl⟩
    refine (Adjoin.times_in _ _ ha).trans ?_
    exact congrArg y.val.2.1 ((Equiv.symm_apply_eq φ.idx).2 rfl)
  · refine closed_heq R data t hs (hI J) _ _ ?_
    refine (spaceCast_heq' _ _ _).trans ?_
    exact restr_self R data t u J y.val.2.2.val _

theorem extend_trans {s u'' u' u : D.X.Strata t} (hs : s ≤ u'') (h' : u'' ≤ u') (h : u' ≤ u) :
    extendMap data t (hs.trans h') h ≫ extendMap data t hs h' =
      extendMap data t hs (h'.trans h) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext (relDiagram (closedA data t (hs.trans (h'.trans h))) R (data.units t u)
    (fullSupport _)) q _ _ fun p σ y => ?_
  let φ₁ := restrMap data t (hs.trans h') h
  let φ₂ := restrMap data t hs h'
  let φ₃ := restrMap data t hs (h'.trans h)
  let z₁ := data.restrCycle t u' u h
  let z₂ := data.restrCycle t u'' u' h'
  let z₃ := data.restrCycle t u'' u (h'.trans h)
  change ((extendMap data t hs h').f q).hom (((extendMap data t (hs.trans h') h).f q).hom _) =
    ((extendMap data t hs (h'.trans h)).f q).hom _
  have f₁ := enl_flag R φ₁ z₁.val (data.units t u) (data.units t u') z₁.closed p q σ y
  have f₂ := enl_flag R φ₂ z₂.val (data.units t u') (data.units t u'') z₂.closed p q
    (enlFlag φ₁ σ) (enlMap R φ₁ z₁.val (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))
      (q + (p : ℤ)) y)
  have f₃ := enl_flag R φ₃ z₃.val (data.units t u) (data.units t u'') z₃.closed p q σ y
  refine (congrArg ((extendMap data t hs h').f q).hom f₁).trans (f₂.trans (Eq.trans ?_ f₃.symm))
  have hI : ∀ I : Finset (cornerIndex D A.index t u), enlI φ₂ (enlI φ₁ I) = enlI φ₃ I := by
    intro I
    show enlI (restrMap data t hs h') (enlI (restrMap data t (hs.trans h') h) I) =
      enlI (restrMap data t hs (h'.trans h)) I
    rw [enlI_restr R data t, enlI_restr R data t, enlI_restr R data t, Finset.image_image]
    rfl
  refine flag_congr R (relDiagram (closedA data t hs) R (data.units t u'') (fullSupport _)) p q
    (DFunLike.ext _ _ fun k => hI (σ k)) _ _ ?_
  refine enlMap_comp R φ₁ φ₂ φ₃ z₁.val z₂.val z₃.val hI (addedCoords data t h' h)
    (fun ed => top_comp R data t h' h ed) (fun v a b => (coords_comp data t h' h v a b).symm)
    (fun I J ee ee' v a b => ?_) _ _ _ _ _ _
  have hΦ : enlΦ φ₂ (enlΦ φ₁ (v.val.1, a), b) =
      enlΦ φ₃ (v.val.1, addedCoords data t h' h (a, b)) :=
    (coords_comp data t h' h v.val.1 a b).symm
  refine triple_heq (closedA data t hs) (hI J) hΦ ?_ ?_
  · funext c
    have i₁ : ∀ c : cornerIndex D A.index t u,
        φ₁.idx.symm ⟨restrIdx A.index h c, ⟨c, rfl⟩⟩ = c := fun c =>
      (Equiv.symm_apply_eq φ₁.idx).2 rfl
    have i₂ : ∀ b : cornerIndex D A.index t u',
        φ₂.idx.symm ⟨restrIdx A.index h' b, ⟨b, rfl⟩⟩ = b := fun b =>
      (Equiv.symm_apply_eq φ₂.idx).2 rfl
    have i₃ : ∀ c : cornerIndex D A.index t u,
        φ₃.idx.symm ⟨restrIdx A.index (h'.trans h) c, ⟨c, rfl⟩⟩ = c := fun c =>
      (Equiv.symm_apply_eq φ₃.idx).2 rfl
    by_cases ha : c ∈ Set.range (restrIdx A.index (h'.trans h))
    · obtain ⟨c, rfl⟩ := ha
      have m₂ : restrIdx A.index (h'.trans h) c ∈ Set.range (restrIdx A.index h') :=
        ⟨restrIdx A.index h c, rfl⟩
      have m₃ : restrIdx A.index (h'.trans h) c ∈ Set.range (restrIdx A.index (h'.trans h)) :=
        ⟨c, rfl⟩
      refine (Adjoin.times_in _ _ m₂).trans (Eq.trans ?_ (Adjoin.times_in _ _ m₃).symm)
      change (enlG φ₁ I J ee (v, a)).val.2.1 (φ₂.idx.symm ⟨_, m₂⟩) =
        v.val.2.1 (φ₃.idx.symm ⟨_, m₃⟩)
      rw [i₃ c, show φ₂.idx.symm ⟨_, m₂⟩ = restrIdx A.index h c from i₂ (restrIdx A.index h c)]
      have m₁ : restrIdx A.index h c ∈ Set.range (restrIdx A.index h) := ⟨c, rfl⟩
      refine (Adjoin.times_in _ _ m₁).trans ?_
      exact congrArg v.val.2.1 (i₁ c)
    · refine Eq.trans ?_ (Adjoin.times_out _ _ ha).symm
      by_cases ha₂ : c ∈ Set.range (restrIdx A.index h')
      · obtain ⟨b', rfl⟩ := ha₂
        have m₂ : restrIdx A.index h' b' ∈ Set.range (restrIdx A.index h') := ⟨b', rfl⟩
        refine (Adjoin.times_in _ _ m₂).trans ?_
        change (enlG φ₁ I J ee (v, a)).val.2.1 (φ₂.idx.symm ⟨_, m₂⟩) = 0
        rw [show φ₂.idx.symm ⟨_, m₂⟩ = b' from i₂ b']
        refine Adjoin.times_out _ _ fun ⟨c, hc⟩ => ha ⟨c, ?_⟩
        rw [← hc]
        rfl
      · exact Adjoin.times_out _ _ ha₂
  · refine closed_heq R data t hs (hI J) _ _ ?_
    refine (spaceCast_heq' _ _ _).trans (HEq.trans ?_ (spaceCast_heq' _ _ _).symm)
    have hy : (A.atlas t u).chartLevel J v.val.2.2.val ≤ ⟨u'', h'.trans h⟩ :=
      le_trans v.val.2.2.property hs
    have hy' : (A.atlas t u).chartLevel J v.val.2.2.val ≤ ⟨u', h⟩ :=
      le_trans v.val.2.2.property (hs.trans h')
    have hz : (A.atlas t u').chartLevel _ (data.ident.restr t u' u h J ⟨v.val.2.2.val, hy'⟩) ≤
        ⟨u'', h'⟩ :=
      (data.ident.restr_level t u' u h J _).trans_le v.val.2.2.property |>.trans hs
    refine HEq.trans (restr_congr R data t h' (enlI_restr R data t (hs.trans h') h J) _ _
      (spaceCast_heq' _ _ _) _ hz) ?_
    exact (data.ident.restr_trans t u'' u' u h' h J v.val.2.2.val hy hy' hz).symm

end Flow

end ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.FA.AugmentedFlow

/-- The maps decreasing `u` satisfy the unit and composition laws. -/
theorem extendSelfTrans :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentationData A R) (t : FlowTriple P),
      (∀ {s u : D.X.Strata t} (h : s ≤ u), extendMap data t h le_rfl = 𝟙 _) ∧
      (∀ {s u'' u' u : D.X.Strata t} (hs : s ≤ u'') (h' : u'' ≤ u') (h : u' ≤ u),
        extendMap data t (hs.trans h') h ≫ extendMap data t hs h' =
          extendMap data t hs (h'.trans h)) := by
  intro Z P D A _ R _ data t
  exact ⟨fun h => Enlarge.extend_self R data t h,
    fun hs h' h => Enlarge.extend_trans R data t hs h' h⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence
