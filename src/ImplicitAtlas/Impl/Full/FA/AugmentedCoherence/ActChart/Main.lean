import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.FA.FlowCategory.Basic

/-! The action of `H` on the closed stratum atlases of an `H`-invariant subatlas
(Pardon, §7.3, Remark 7.5.4). -/

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace ImplicitAtlas.Full.FA.IndexLabel.finiteDimensional

namespace ImplicitAtlas.Full.FA.AugmentedCoherence
namespace ActChart

/-! ### Transport of labels -/

def gamIso {l l' : IndexLabel} (h : l = l') : l.Γ ≃* l'.Γ := by
  subst h; exact MulEquiv.refl _

def obsIso {l l' : IndexLabel} (h : l = l') : l.E ≃L[ℝ] l'.E := by
  subst h; exact ContinuousLinearEquiv.refl ℝ _

theorem gamIso_symm_heq {l l' : IndexLabel} (h : l = l') (x : l'.Γ) :
    HEq ((gamIso h).symm x) x := by
  subst h; rfl

theorem obsIso_symm_heq {l l' : IndexLabel} (h : l = l') (x : l'.E) :
    HEq ((obsIso h).symm x) x := by
  subst h; rfl

theorem obsIso_symm_act {l l' : IndexLabel} (h : l = l') (x : l'.Γ) (v : l'.E) :
    l.ρ ((gamIso h).symm x) ((obsIso h).symm v) = (obsIso h).symm (l'.ρ x v) := by
  subst h; rfl

section Of

variable {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} {a : ι} {b : κ}

def gamOf (h : labelAt M b = labelAt L a) : L.Γ a ≃* M.Γ b := by
  exact (gamIso h).symm

def obsOf (h : labelAt M b = labelAt L a) : L.E a ≃L[ℝ] M.E b := by
  exact (obsIso h).symm

theorem gamOf_heq (h : labelAt M b = labelAt L a) (x : L.Γ a) : HEq (gamOf h x) x :=
  gamIso_symm_heq h x

theorem obsOf_heq (h : labelAt M b = labelAt L a) (x : L.E a) : HEq (obsOf h x) x :=
  obsIso_symm_heq h x

theorem obsOf_act (h : labelAt M b = labelAt L a) (x : L.Γ a) (v : L.E a) :
    M.ρ b (gamOf h x) (obsOf h v) = obsOf h (L.ρ a x v) :=
  obsIso_symm_act h x v

end Of

section Push

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  (L : GA.Labels.{0, 0} ι) (M : GA.Labels.{0, 0} κ) (f : ι → κ)
  (hl : ∀ a, labelAt M (f a) = labelAt L a)

/-- Push a product group element along an inclusion of index sets. -/
def pushGam (I : Finset ι) (g : GA.Gamma L I) : GA.Gamma M (I.image f) := fun c =>
  cast (congrArg M.Γ (Finset.mem_image.mp c.2).choose_spec.2)
    (gamOf (hl (Finset.mem_image.mp c.2).choose)
      (g ⟨(Finset.mem_image.mp c.2).choose, (Finset.mem_image.mp c.2).choose_spec.1⟩))

theorem pushGam_spec (hf : Function.Injective f) (I : Finset ι) (g : GA.Gamma L I) (a : I)
    (h : f a.1 ∈ I.image f) : HEq (pushGam L M f hl I g ⟨f a.1, h⟩) (g a) := by
  have key : ∀ (a' : ι) (ha' : a' ∈ I) (e : f a' = f a.1),
      HEq (cast (congrArg M.Γ e) (gamOf (hl a') (g ⟨a', ha'⟩))) (g a) := by
    intro a' ha' e
    obtain rfl := hf e
    exact (cast_heq _ _).trans (gamOf_heq _ _)
  unfold pushGam
  exact key _ (Finset.mem_image.mp h).choose_spec.1 (Finset.mem_image.mp h).choose_spec.2

theorem gam_congr (J : Finset κ) (g : GA.Gamma M J) {c c' : κ} (e : c = c') (h : c ∈ J)
    (h' : c' ∈ J) : HEq (g ⟨c, h⟩) (g ⟨c', h'⟩) := by
  subst e; rfl

end Push

/-! ### Transport of thickenings along equalities of index sets -/

section Cast

variable {κ : Type} [DecidableEq κ] {lab : GA.Labels.{0, 0} κ} (C : GA.Charts.{0, 0, 0} lab)
  {J J' : Finset κ}

def castSpace (h : J = J') : C.space J ≃ₜ C.space J' := by
  subst h; exact Homeomorph.refl _

theorem castSpace_heq (h : J = J') (w : C.space J) : HEq (castSpace C h w) w := by
  subst h; rfl

theorem castSpace_act (h : J = J') (g₁ : GA.Gamma lab J) (g₂ : GA.Gamma lab J')
    (hg : ∀ c (h₁ : c ∈ J) (h₂ : c ∈ J'), HEq (g₂ ⟨c, h₂⟩) (g₁ ⟨c, h₁⟩)) (w : C.space J) :
    castSpace C h (C.act J g₁ w) = C.act J' g₂ (castSpace C h w) := by
  subst h
  have : g₂ = g₁ := funext fun ⟨c, hc⟩ => eq_of_heq (hg c hc hc)
  subst this
  rfl

theorem castSpace_coord (h : J = J') (c : κ) (h₁ : c ∈ J) (h₂ : c ∈ J') (w : C.space J) :
    HEq (C.coord J' ⟨c, h₂⟩ (castSpace C h w)) (C.coord J ⟨c, h₁⟩ w) := by
  subst h; rfl

theorem coord_congr (J : Finset κ) {c c' : κ} (e : c = c') (h : c ∈ J) (h' : c' ∈ J)
    (w : C.space J) : HEq (C.coord J ⟨c, h⟩ w) (C.coord J ⟨c', h'⟩ w) := by
  subst e; rfl

theorem castSpace_reg (h : J = J') (w : C.space J) : castSpace C h w ∈ C.reg J' ↔ w ∈ C.reg J := by
  subst h; rfl

theorem castSpace_foot (T : GA.Footprints C) {I I' J J' : Finset κ} (h₁ : I = I') (h₂ : J = J')
    (y : C.space J) (x : C.space I) :
    GA.Foot T I' J' (castSpace C h₂ y) (castSpace C h₁ x) ↔ GA.Foot T I J y x := by
  subst h₁ h₂; rfl

end Cast

theorem castSpace_level {X S κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq κ] {d : ℤ}
    (SA : VA.StratifiedAtlas X S κ d) {J J' : Finset κ} (h : J = J') (w : SA.atlas.charts.space J) :
    SA.chartLevel J' (castSpace SA.atlas.charts h w) = SA.chartLevel J w := by
  subst h; rfl

/-! ### The index sets -/

section Main

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  (B : ∀ t : FlowTriple P, Set (Atl.index t))
  (hB : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
  (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
  (e : ∀ t, subB.index t ≃ ↥(B t))

theorem triple_translate (g : H) {t : FlowTriple P} (x : CornerSlot t)
    (y : CornerSlot (F.gen.triple g t)) (h : IsTranslateSlot F.gen g x y) :
    y.triple = F.gen.triple g x.triple := by
  obtain ⟨hm, hemb, hp, hq⟩ := h
  have hpos : y.pos = x.pos := factorPos_ext hm fun k l hkl => Fin.ext (hemb k l hkl)
  obtain ⟨pos, ⟨v, p⟩, ⟨w, q⟩, hxp, hxq, hxa⟩ := x
  obtain ⟨pos', p', q', hyp, hyq, hya⟩ := y
  change pos' = pos at hpos
  change p' = _ at hp
  change q' = _ at hq
  subst hpos hp hq
  change v = _ at hxp
  change w = _ at hxq
  subst hxp hxq
  rfl

include hB in
theorem lift_mem (g : H) (t : FlowTriple P) (u : F.X.Strata t)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    (Atl.lift g t u (Resolution.incIdx e t u a)).2 ∈
      B (Atl.lift g t u (Resolution.incIdx e t u a)).1.1.triple := by
  obtain ⟨hslot, hheq⟩ := Atl.lift_spec g t u (Resolution.incIdx e t u a)
  have htr := triple_translate g _ _ hslot
  have hmem : Atl.barAct g _ (Resolution.incIdx e t u a).2 ∈
      B (F.gen.triple g (Resolution.incIdx e t u a).1.1.triple) := by
    rw [← hB]
    exact Set.mem_image_of_mem _ (e _ a.2).2
  have key : ∀ (T T' : FlowTriple P) (_ : T = T') (x : Atl.index T) (x' : Atl.index T'),
      HEq x x' → x' ∈ B T' → x ∈ B T := by
    intro T T' h x x' hx hm
    subst h
    cases hx
    exact hm
  exact key _ _ htr _ _ hheq hmem

def idxFun (g : H) (t : FlowTriple P) (u : F.X.Strata t)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t) (F.strataAct g u) :=
  ⟨(Atl.lift g t u (Resolution.incIdx e t u a)).1,
    (e _).symm ⟨_, lift_mem Atl B hB subB e g t u a⟩⟩

theorem inc_idxFun (g : H) (t : FlowTriple P) (u : F.X.Strata t)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) (idxFun Atl B hB subB e g t u a) =
      Atl.lift g t u (Resolution.incIdx e t u a) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  show ((e _) ((e _).symm ⟨_, _⟩)).val = _
  rw [Equiv.apply_symm_apply]

theorem incIdx_injective (t : FlowTriple P) (u : F.X.Strata t) :
    Function.Injective (Resolution.incIdx (D := F.toFlowCategoryDiagram) (full := Atl.toCornerAtlas)
      e t u) := by
  intro a b h
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  unfold Resolution.incIdx at h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  change x = y at h1
  subst h1
  have h3 : (e _ a).val = (e _ b).val := eq_of_heq h2
  obtain rfl := (e _).injective (Subtype.ext h3)
  rfl

theorem idxFun_injective (g : H) (t : FlowTriple P) (u : F.X.Strata t) :
    Function.Injective (idxFun Atl B hB subB e g t u) := by
  intro a b h
  apply incIdx_injective Atl B subB e t u
  apply (Atl.chartAct_isRestriction g t u).1
  rw [← inc_idxFun Atl B hB subB e g t u a, ← inc_idxFun Atl B hB subB e g t u b, h]

theorem strataAct_inv_heq (g : H) {t : FlowTriple P} (u : F.X.Strata t) :
    HEq (F.strataAct g⁻¹ (F.strataAct g u)) u := by
  have h1 : HEq (F.strataAct (g⁻¹ * g) u) (F.strataAct g⁻¹ (F.strataAct g u)) := by
    rw [F.strataAct_mul]; exact cast_heq _ _
  have h2 : ∀ k : H, k = 1 → HEq (F.strataAct k u) u := by
    intro k hk
    subst hk
    rw [F.strataAct_one]; exact cast_heq _ _
  exact h1.symm.trans (h2 _ (inv_mul_cancel g))

theorem card_congr (t t' : FlowTriple P) (h : t = t') (u : F.X.Strata t) (u' : F.X.Strata t')
    (hu : HEq u u') :
    Nat.card (cornerIndex F.toFlowCategoryDiagram subB.index t u) =
      Nat.card (cornerIndex F.toFlowCategoryDiagram subB.index t' u') := by
  subst h; cases hu; rfl

theorem idxFun_bijective (g : H) (t : FlowTriple P) (u : F.X.Strata t)
    [Finite (cornerIndex F.toFlowCategoryDiagram subB.index t u)]
    [Finite (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t) (F.strataAct g u))]
    [Finite (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g⁻¹ (F.gen.triple g t))
      (F.strataAct g⁻¹ (F.strataAct g u)))] :
    Function.Bijective (idxFun Atl B hB subB e g t u) := by
  refine (Nat.bijective_iff_injective_and_card _).2
    ⟨idxFun_injective Atl B hB subB e g t u, le_antisymm
      (Nat.card_le_card_of_injective _ (idxFun_injective Atl B hB subB e g t u)) ?_⟩
  refine (Nat.card_le_card_of_injective _ (idxFun_injective Atl B hB subB e g⁻¹
    (F.gen.triple g t) (F.strataAct g u))).trans (le_of_eq ?_)
  exact card_congr subB _ _ (F.gen.triple_inv g t) _ _ (strataAct_inv_heq g u)

end Main

end ActChart

open ActChart

theorem actChart :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R) (g : H) (t : FlowTriple P),
    ∃ φ : ResolutionPinning.ChartActFamily data g t,
      ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ := by
  intro Z P H _ F Atl B hB subB _ e hc restr hlev R _ data g t
  -- the bijection of the index sets
  let ie : ∀ u : F.X.Strata t, cornerIndex F.toFlowCategoryDiagram subB.index t u ≃
      cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t) (F.strataAct g u) :=
    fun u => Equiv.ofBijective _ (idxFun_bijective Atl B hB subB e g t u)
  have hinc : ∀ u a, Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) (ie u a) =
      Atl.lift g t u (Resolution.incIdx e t u a) := fun u a => inc_idxFun Atl B hB subB e g t u a
  have hlab : ∀ u a, labelAt (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab (ie u a) =
      labelAt (subB.atlas t u).atlas.lab a := by
    intro u a
    have h1 := (restr (F.gen.triple g t) (F.strataAct g u)).2.1 (ie u a)
    have h2 := (Atl.chartAct_isRestriction g t u).2.1 (Resolution.incIdx e t u a)
    have h3 := (restr t u).2.1 a
    rw [hinc u a] at h1
    exact h1.symm.trans (h2.trans h3)
  have himg : ∀ (u : F.X.Strata t) (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
      (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
        (F.strataAct g u))) (_ : ∀ a, a ∈ I ↔ ie u a ∈ K),
      (I.image (Resolution.incIdx e t u)).image (Atl.lift g t u) =
        K.image (Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u)) := by
    intro u I K hK
    have hK' : K = I.image (ie u) := by
      ext b
      obtain ⟨a, rfl⟩ := (ie u).surjective b
      rw [(ie u).injective.mem_finset_image, hK a]
    rw [hK', Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => (hinc u a).symm
  -- the chart maps
  let zz : ∀ (u : F.X.Strata t) (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
      (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
        (F.strataAct g u))) (_ : ∀ a, a ∈ I ↔ ie u a ∈ K),
      (subB.atlas t u).atlas.charts.space I →
        (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.space K :=
    fun u I K hK y => (hc (F.gen.triple g t) (F.strataAct g u) K).symm
      (castSpace (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts (himg u I K hK)
        (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I y)))
  have hzz : ∀ u I K hK y, hc (F.gen.triple g t) (F.strataAct g u) K (zz u I K hK y) =
      castSpace (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts (himg u I K hK)
        (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I y)) :=
    fun u I K hK y => (hc (F.gen.triple g t) (F.strataAct g u) K).apply_symm_apply _
  have hzc : ∀ u I K hK, Continuous (zz u I K hK) := by
    intro u I K hK
    exact (hc (F.gen.triple g t) (F.strataAct g u) K).symm.continuous.comp
      ((castSpace _ (himg u I K hK)).continuous.comp
        ((Atl.chartAct g t u _).continuous.comp (hc t u I).continuous))
  have hzl : ∀ (s u : F.X.Strata t) (h : s ≤ u)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
      (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
        (F.strataAct g u))) (hK : ∀ a, a ∈ I ↔ ie u a ∈ K)
      (y : (subB.atlas t u).atlas.charts.space I),
      (subB.atlas t u).chartLevel I y ≤ ⟨s, h⟩ →
      (subB.atlas (F.gen.triple g t) (F.strataAct g u)).chartLevel K (zz u I K hK y) ≤
        ⟨F.strataAct g s, F.strataAct_mono g h⟩ := by
    intro s u h I K hK y hy
    show ((subB.atlas (F.gen.triple g t) (F.strataAct g u)).chartLevel K (zz u I K hK y)).1 ≤
      F.strataAct g s
    rw [hlev, hzz u I K hK, castSpace_level, Atl.chartAct_level]
    apply F.strataAct_mono
    rw [← hlev]
    exact hy
  have hdim : ∀ (s u : F.X.Strata t) (h : s ≤ u),
      (subB.atlas t u).baseStrata.dim ⟨s, h⟩ =
        (subB.atlas (F.gen.triple g t) (F.strataAct g u)).baseStrata.dim
          ⟨F.strataAct g s, F.strataAct_mono g h⟩ := by
    intro s u h
    rw [subB.baseStrata_eq, subB.baseStrata_eq]
    show (F.stratification t).dim s = (F.stratification (F.gen.triple g t)).dim (F.strataAct g s)
    rw [F.stratification_dim, F.stratification_dim]
    show t.vdim - (s.codim : ℤ) = (F.gen.triple g t).vdim - ((F.strataAct g s).codim : ℤ)
    rw [ResolutionPinning.vdim_act g t, ResolutionPinning.codim_strataAct Atl g t s]
  let φ : ResolutionPinning.ChartActFamily data g t := fun s u h =>
    { idx := ie u
      gam := fun a => gamOf (hlab u a)
      obs := fun a => obsOf (hlab u a)
      obs_act := fun a x v => obsOf_act (hlab u a) x v
      dim_eq := hdim s u h
      chart := fun I K hK =>
        ⟨fun y => ⟨zz u I K hK y.val, hzl s u h I K hK y.val y.property⟩,
          ((hzc u I K hK).comp continuous_subtype_val).subtype_mk _⟩
      chart_act := by
        intro I K hK g' x
        refine Subtype.ext ?_
        set g4 := AugmentedFlow.gamEq (AugmentedFlow.LabelIso.fin
          (L := (subB.atlas t u).atlas.lab)
          (M := (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab)
          ⟨ie u, fun a => gamOf (hlab u a), fun a => obsOf (hlab u a),
            fun a x v => obsOf_act (hlab u a) x v⟩ I K hK) g' with hg4
        show zz u I K hK ((subB.atlas t u).atlas.charts.act I g' x.val) =
          (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.act K g4
            (zz u I K hK x.val)
        have hg4a : ∀ a : I, HEq (g4 ⟨ie u a.1, (hK a.1).1 a.2⟩) (g' a) := by
          intro a
          have := AugmentedFlow.gamEq_apply (AugmentedFlow.LabelIso.fin
            (L := (subB.atlas t u).atlas.lab)
            (M := (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab)
            ⟨ie u, fun a => gamOf (hlab u a), fun a => obsOf (hlab u a),
              fun a x v => obsOf_act (hlab u a) x v⟩ I K hK) g' a
          exact (heq_of_eq this).trans (gamOf_heq _ _)
        obtain ⟨hinj1, hl1, hact1, -⟩ := restr t u
        obtain ⟨hinj2, hl2, hact2, -⟩ := Atl.chartAct_isRestriction g t u
        obtain ⟨hinj3, hl3, hact3, -⟩ := restr (F.gen.triple g t) (F.strataAct g u)
        set g1 := pushGam _ _ _ hl1 I g' with hg1
        set g2 := pushGam _ _ _ hl2 _ g1 with hg2
        set g3 := pushGam _ _ _ hl3 K g4 with hg3
        apply (hc (F.gen.triple g t) (F.strataAct g u) K).injective
        erw [hzz u I K hK, hact1 I g' g1 (fun a => pushGam_spec _ _ _ hl1 hinj1 I g' a _),
          hact2 _ g1 g2 (fun a => pushGam_spec _ _ _ hl2 hinj2 _ g1 a _),
          hact3 K g4 g3 (fun a => pushGam_spec _ _ _ hl3 hinj3 K g4 a _), hzz u I K hK]
        refine castSpace_act _ _ g2 g3 (fun c h₁ h₂ => ?_) _
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        have e2 : HEq (g2 ⟨_, h₁⟩) (g1 ⟨_, hb⟩) :=
          pushGam_spec _ _ _ hl2 hinj2 _ g1 ⟨_, hb⟩ h₁
        have e1 : HEq (g1 ⟨_, hb⟩) (g' ⟨a, ha⟩) := pushGam_spec _ _ _ hl1 hinj1 I g' ⟨a, ha⟩ hb
        have hmem : ie u a ∈ K := (hK a).1 ha
        have h3 : Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) (ie u a) ∈
            K.image (Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u)) :=
          Finset.mem_image_of_mem _ hmem
        have e3 : HEq (g3 ⟨_, h3⟩) (g4 ⟨ie u a, hmem⟩) :=
          pushGam_spec _ _ _ hl3 hinj3 K g4 ⟨ie u a, hmem⟩ h3
        exact (gam_congr _ _ g3 (hinc u a).symm h₂ h3).trans
          (e3.trans ((hg4a ⟨a, ha⟩).trans (e1.symm.trans e2.symm)))
      chart_coord := by
        intro I K hK a x
        show (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.coord K
            ⟨ie u a.1, (hK a.1).1 a.2⟩ (zz u I K hK x.val) =
          obsOf (hlab u a.1) ((subB.atlas t u).atlas.charts.coord I a x.val)
        apply eq_of_heq
        obtain ⟨-, -, -, hco1, -⟩ := restr t u
        obtain ⟨-, -, -, hco2, -⟩ := Atl.chartAct_isRestriction g t u
        obtain ⟨-, -, -, hco3, -⟩ := restr (F.gen.triple g t) (F.strataAct g u)
        have hm1 : Resolution.incIdx e t u a.1 ∈ I.image (Resolution.incIdx e t u) :=
          Finset.mem_image_of_mem _ a.2
        have hm2 : Atl.lift g t u (Resolution.incIdx e t u a.1) ∈
            (I.image (Resolution.incIdx e t u)).image (Atl.lift g t u) :=
          Finset.mem_image_of_mem _ hm1
        have hm4 : Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) (ie u a.1) ∈
            (I.image (Resolution.incIdx e t u)).image (Atl.lift g t u) := by
          rw [hinc u a.1]; exact hm2
        have hm3 : Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) (ie u a.1) ∈
            K.image (Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u)) :=
          Finset.mem_image_of_mem _ ((hK a.1).1 a.2)
        have s1 := hco3 K ⟨ie u a.1, (hK a.1).1 a.2⟩ (zz u I K hK x.val)
        erw [hzz u I K hK] at s1
        have s2 := castSpace_coord (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts
          (himg u I K hK) _ hm4 hm3
          (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I x.val))
        have s3 := coord_congr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts _
          (hinc u a.1) hm4 hm2
          (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I x.val))
        have s4 := hco2 _ ⟨_, hm1⟩ (hc t u I x.val)
        have s5 := hco1 I a x.val
        exact s1.symm.trans (s2.trans (s3.trans (s4.trans (s5.trans
          (obsOf_heq _ _).symm))))
      chart_reg := by
        intro I K hK x hx
        change x.val ∈ (subB.atlas t u).atlas.charts.reg I at hx
        show zz u I K hK x.val ∈
          (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.reg K
        obtain ⟨-, -, -, -, -, hr1, -⟩ := restr t u
        obtain ⟨-, -, -, -, -, hr2, -⟩ := Atl.chartAct_isRestriction g t u
        obtain ⟨-, -, -, -, -, hr3, -⟩ := restr (F.gen.triple g t) (F.strataAct g u)
        refine (hr3 K _).2 ?_
        erw [hzz u I K hK]
        exact (castSpace_reg _ _ _).2 ((hr2 _ _).1 ((hr1 I _).1 hx))
      chart_foot := by
        intro I K hK J L hL y x hf
        have hf' := (VA.StratumTotal.foot_closed (subB.atlas t u) (data.valid t u) ⟨s, h⟩
          I J y x).1 hf
        refine (VA.StratumTotal.foot_closed (subB.atlas (F.gen.triple g t) (F.strataAct g u))
          (data.valid _ _) ⟨F.strataAct g s, F.strataAct_mono g h⟩ K L _ _).2 ?_
        show GA.Foot (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.transitions K L
          (zz u J L hL y.val) (zz u I K hK x.val)
        obtain ⟨-, -, -, -, -, -, -, hF1, -⟩ := restr t u
        obtain ⟨-, -, -, -, -, -, -, hF2, -⟩ := Atl.chartAct_isRestriction g t u
        obtain ⟨-, -, -, -, -, -, -, hF3, -⟩ := restr (F.gen.triple g t) (F.strataAct g u)
        refine (hF3 K L _ _).2 ?_
        erw [hzz u J L hL, hzz u I K hK]
        exact (castSpace_foot _ _ (himg u I K hK) (himg u J L hL) _ _).2
          ((hF2 _ _ _ _).1 ((hF1 I J _ _).1 hf')) }
  refine ⟨φ, ⟨fun s u h a => hinc u a, fun s u h a x => gamOf_heq _ _,
    fun s u h a v => obsOf_heq _ _, fun s u h I K hK y => ?_⟩⟩
  show HEq (hc (F.gen.triple g t) (F.strataAct g u) K (zz u I K hK y.val))
    (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I y.val))
  rw [hzz u I K hK]
  exact castSpace_heq _ _ _

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
