import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActRel.Transport
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

/-!
Naturality, unitality, multiplicativity, and face compatibility of the `H`-action on the
augmented relative virtual cochains (Pardon, arXiv:1309.2370v6, §7.3, Definition 7.5.3 (iv),
Remark 7.5.4).
-/

noncomputable section

open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActRel
open scoped Classical

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

section Helpers

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H}

private theorem isTranslateSlot_eq {g : H} {t : FlowTriple P} {x : CornerSlot t}
    {y₁ y₂ : CornerSlot (F.gen.triple g t)}
    (h₁ : IsTranslateSlot F.gen g x y₁) (h₂ : IsTranslateSlot F.gen g x y₂) :
    y₁ = y₂ := by
  have hs : ResolutionPullback.Atlas.SlotSame y₁ y₂ := by
    refine ⟨h₂.1.trans h₁.1.symm, fun k l hkl => ?_, h₂.2.2.1.trans h₁.2.2.1.symm,
      h₂.2.2.2.trans h₁.2.2.2.symm⟩
    have hx : k.val < x.pos.m + 1 := by have := k.isLt; have := h₂.1; omega
    exact (h₂.2.1 k ⟨k.val, hx⟩ rfl).trans (h₁.2.1 l ⟨k.val, hx⟩ hkl.symm).symm
  exact hs.eq

private theorem isTranslateSlot_ofFace {g : H} {T U : FlowTriple P}
    (d : FaceDatum T U) (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U))
    (hd : d'.k.val = d.k.val) {x : CornerSlot U} {y : CornerSlot (F.gen.triple g U)}
    (h : IsTranslateSlot F.gen g x y) :
    IsTranslateSlot F.gen g (x.ofFace d) (y.ofFace d') := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  obtain ⟨k', h0', hn', hU⟩ := d'
  change k'.val = k.val at hd
  have hxy : ∀ {U' : FlowTriple P} (eU : (F.gen.triple g T).omit k' h0' hn' = U')
      (y' : CornerSlot U')
      (h1 : y'.pos.m = x.pos.m)
      (h2 : ∀ (a : Fin (y'.pos.m + 1)) (b : Fin (x.pos.m + 1)), a.val = b.val →
        (y'.pos.emb a).val = (x.pos.emb b).val)
      (h3 : y'.p = ⟨x.p.1, F.gen.act x.p.1 g x.p.2⟩)
      (h4 : y'.q = ⟨x.q.1, F.gen.act x.q.1 g x.q.2⟩),
      IsTranslateSlot F.gen g (x.ofFace ⟨k, h0, hn, rfl⟩)
        (y'.ofFace ⟨k', h0', hn', eU⟩) := by
    intro U' eU y' h1 h2 h3 h4
    subst eU
    refine ⟨h1, fun a b hab => ?_, h3, h4⟩
    have h2' := h2 a b hab
    change ((omitPos k' h0' hn').emb (y'.pos.emb a)).val = ((omitPos k h0 hn).emb (x.pos.emb b)).val
    simp only [omitPos, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all <;> omega
  exact hxy hU y h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem strataAct_injective (g : H) (t : FlowTriple P) :
    Function.Injective (F.strataAct g (t := t)) := by
  intro a c h
  have h1 := (heq_of_eq (F.strataAct_mul g⁻¹ g a)).trans (cast_heq _ _)
  have h2 := (heq_of_eq (F.strataAct_mul g⁻¹ g c)).trans (cast_heq _ _)
  rw [inv_mul_cancel] at h1 h2
  have h1' := ((heq_of_eq (F.strataAct_one a)).trans (cast_heq _ _)).symm.trans h1
  have h2' := ((heq_of_eq (F.strataAct_one c)).trans (cast_heq _ _)).symm.trans h2
  exact eq_of_heq (h1'.trans ((congr_arg_heq (F.strataAct g⁻¹) h).trans h2'.symm))

private theorem spaceCast_heq {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (x : C.space I) :
    HEq (spaceCast C e x) x := by
  subst e; rfl

private theorem upSet_map_restrict {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (e : α ≃ ↥(Set.range f)) (he : ∀ a, (e a).val = f a) (I : Finset α) :
    GA.upSet (Set.range f) (I.map e.toEmbedding) = I.image f := by
  ext z
  rw [GA.mem_upSet, Finset.mem_image]
  constructor
  · rintro ⟨_, hmem⟩
    rw [Finset.mem_map] at hmem
    obtain ⟨a, ha, haeq⟩ := hmem
    exact ⟨a, ha, (he a).symm.trans (congrArg Subtype.val haeq)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, Finset.mem_map.2 ⟨a, ha, Subtype.ext (he a)⟩⟩

private theorem upSet_eq_image_of_iff {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (φ : α ≃ β) (f : β → γ) (e : β ≃ ↥(Set.range f)) (he : ∀ b, (e b).val = f b)
    (I : Finset α) (K : Finset ↥(Set.range f))
    (hK : ∀ a, a ∈ I ↔ e (φ a) ∈ K) :
    GA.upSet (Set.range f) K = (I.map φ.toEmbedding).image f := by
  ext z
  rw [GA.mem_upSet, Finset.mem_image]
  constructor
  · rintro ⟨hz, hmem⟩
    obtain ⟨b, hb⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := φ.surjective b
    have hfa : f (φ a) = z := (he (φ a)).symm.trans (congrArg Subtype.val hb)
    exact ⟨φ a, Finset.mem_map.2 ⟨a, (hK a).2 (hb.symm ▸ hmem), rfl⟩, hfa⟩
  · rintro ⟨b, hb, rfl⟩
    rw [Finset.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨⟨φ a, rfl⟩, by convert (hK a).1 ha using 1; exact Subtype.ext (he (φ a)).symm⟩

private theorem restrMap_gam_heq {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}
    [∀ t, Finite (A.index t)] {R : Type} [CommRing R] (data : AugmentationData A R)
    (t : FlowTriple P) {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u)
    (x : cornerIndex D A.index t u) (gx : (closedA data t (hs.trans h)).lab.Γ x) :
    HEq ((restrMap data t hs h).gam x gx) gx :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.restr_isRestriction t u' u h).2.1 x).symm))).1 gx

private theorem restrMap_obs_heq {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}
    [∀ t, Finite (A.index t)] {R : Type} [CommRing R] (data : AugmentationData A R)
    (t : FlowTriple P) {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u)
    (x : cornerIndex D A.index t u) (vx : (closedA data t (hs.trans h)).lab.E x) :
    HEq ((restrMap data t hs h).obs x vx) vx :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.restr_isRestriction t u' u h).2.1 x).symm))).2.1 vx

private theorem faceRestrMap_gam_heq {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}
    [∀ t, Finite (A.index t)] {R : Type} [CommRing R] (data : AugmentationData A R)
    {T U : FlowTriple P} (d : FaceDatum T U) {a b : D.X.Strata U} (hab : a ≤ b)
    (x : cornerIndex D A.index U b) (gx : (closedA data U hab).lab.Γ x) :
    HEq ((faceRestrMap data d hab).gam x gx) gx :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.face_isRestriction d b).2.1 x).symm))).1 gx

private theorem faceRestrMap_obs_heq {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}
    [∀ t, Finite (A.index t)] {R : Type} [CommRing R] (data : AugmentationData A R)
    {T U : FlowTriple P} (d : FaceDatum T U) {a b : D.X.Strata U} (hab : a ≤ b)
    (x : cornerIndex D A.index U b) (vx : (closedA data U hab).lab.E x) :
    HEq ((faceRestrMap data d hab).obs x vx) vx :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.face_isRestriction d b).2.1 x).symm))).2.1 vx

private theorem lift_restrIdx (Atl : EquivariantCornerAtlas F) (g : H) (t : FlowTriple P)
    {u' u : F.X.Strata t} (h : u' ≤ u) (a : cornerIndex F.toFlowCategoryDiagram Atl.index t u) :
    Atl.lift g t u' (restrIdx Atl.index h a) =
      restrIdx Atl.index (F.strataAct_mono g h) (Atl.lift g t u a) := by
  have h1 := Atl.lift_spec g t u' (restrIdx Atl.index h a)
  have h2 := Atl.lift_spec g t u a
  refine Sigma.ext (Subtype.ext (isTranslateSlot_eq h1.1 h2.1)) ?_
  exact h1.2.trans h2.2.symm

private theorem strataAct_faceStratum (Atl : EquivariantCornerAtlas F) (g : H)
    {T U : FlowTriple P} (d : FaceDatum T U)
    (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (hd : d'.k.val = d.k.val)
    (s : F.X.Strata U) :
    F.strataAct g (faceStratum F.X d s) = faceStratum F.X d' (F.strataAct g s) :=
  ResolutionPullback.Atlas.translate_faceStratum (W := F.X)
    (act := fun z p => F.gen.act z g p) d d' hd
    (fun u => F.strataAct g u) (fun u => F.strataAct g u)
    (fun u => Atl.strataAct_translate g U u)
    (fun u => Atl.strataAct_translate g T u) s

private theorem lift_faceIdx (Atl : EquivariantCornerAtlas F) (g : H)
    {T U : FlowTriple P} (d : FaceDatum T U)
    (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (hd : d'.k.val = d.k.val)
    (u : F.X.Strata U) (a : cornerIndex F.toFlowCategoryDiagram Atl.index U u) :
    HEq (Atl.lift g T (faceStratum F.X d u) (faceIdx Atl.index d u a))
      (faceIdx Atl.index d' (F.strataAct g u) (Atl.lift g U u a)) := by
  have hfs := strataAct_faceStratum Atl g d d' hd u
  have h1 := Atl.lift_spec g T (faceStratum F.X d u) (faceIdx Atl.index d u a)
  have h2 := Atl.lift_spec g U u a
  have hslot : (Atl.lift g T (faceStratum F.X d u) (faceIdx Atl.index d u a)).1.1 =
      (faceIdx Atl.index d' (F.strataAct g u) (Atl.lift g U u a)).1.1 :=
    isTranslateSlot_eq h1.1 (isTranslateSlot_ofFace d d' hd h2.1)
  have hval : HEq (Atl.lift g T (faceStratum F.X d u) (faceIdx Atl.index d u a)).2
      (faceIdx Atl.index d' (F.strataAct g u) (Atl.lift g U u a)).2 := by
    have htr : (a.1.1.ofFace d).triple = a.1.1.triple := a.1.1.triple_ofFace d
    have hca : HEq (faceIdx Atl.index d u a).2 a.2 := cast_heq _ _
    have hcb : HEq (faceIdx Atl.index d' (F.strataAct g u) (Atl.lift g U u a)).2
        (Atl.lift g U u a).2 := cast_heq _ _
    have hba := ResolutionPullback.Atlas.barAct_base_congr Atl g htr hca
    exact h1.2.trans (hba.trans (h2.2.symm.trans hcb.symm))
  have key : ∀ {s₁ s₂ : F.X.Strata (F.gen.triple g T)} (hs : s₁ = s₂)
      (x : cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g T) s₁)
      (y : cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g T) s₂),
      x.1.1 = y.1.1 → HEq x.2 y.2 → HEq x y := by
    intro s₁ s₂ hs x y hx hy
    subst hs
    exact heq_of_eq (Sigma.ext (Subtype.ext hx) hy)
  exact key hfs _ _ hslot hval

private theorem lift_one (Atl : EquivariantCornerAtlas F) (t : FlowTriple P) (u : F.X.Strata t)
    (a : cornerIndex F.toFlowCategoryDiagram Atl.index t u) :
    HEq (Atl.lift 1 t u a) a := by
  have h1 := Atl.lift_spec 1 t u a
  have hslot : ResolutionPullback.Atlas.SlotSame (Atl.lift 1 t u a).1.1 a.1.1 :=
    ResolutionPullback.Atlas.transSlot_one (fun z p => F.gen.act_one z p) h1.1
  have hval : HEq (Atl.lift 1 t u a).2 a.2 := h1.2.trans (Atl.barAct_one _ _)
  have ht : F.gen.triple 1 t = t := F.gen.triple_one t
  have hu : HEq (F.strataAct 1 u) u := (heq_of_eq (F.strataAct_one u)).trans (cast_heq _ _)
  have key : ∀ {t₁ t₂ : FlowTriple P} (ht : t₁ = t₂)
      {s₁ : F.X.Strata t₁} {s₂ : F.X.Strata t₂} (hs : HEq s₁ s₂)
      (x : cornerIndex F.toFlowCategoryDiagram Atl.index t₁ s₁)
      (y : cornerIndex F.toFlowCategoryDiagram Atl.index t₂ s₂),
      ResolutionPullback.Atlas.SlotSame x.1.1 y.1.1 → HEq x.2 y.2 → HEq x y := by
    intro t₁ t₂ ht s₁ s₂ hs x y hslot hval
    subst ht
    obtain rfl := eq_of_heq hs
    exact heq_of_eq (Sigma.ext (Subtype.ext hslot.eq) hval)
  exact key ht hu _ _ hslot hval

private theorem lift_mul (Atl : EquivariantCornerAtlas F) (g h : H) (t : FlowTriple P)
    (u : F.X.Strata t) (a : cornerIndex F.toFlowCategoryDiagram Atl.index t u) :
    HEq (Atl.lift (g * h) t u a)
      (Atl.lift g (F.gen.triple h t) (F.strataAct h u) (Atl.lift h t u a)) := by
  have hgh := Atl.lift_spec (g * h) t u a
  have hh := Atl.lift_spec h t u a
  have hg := Atl.lift_spec g (F.gen.triple h t) (F.strataAct h u) (Atl.lift h t u a)
  have hslot : ResolutionPullback.Atlas.SlotSame (Atl.lift (g * h) t u a).1.1
      (Atl.lift g (F.gen.triple h t) (F.strataAct h u) (Atl.lift h t u a)).1.1 :=
    ResolutionPullback.Atlas.transSlot_mul (fun z p => F.gen.act_mul z g h p) hgh.1 hh.1 hg.1
  have htr : (Atl.lift h t u a).1.1.triple = F.gen.triple h a.1.1.triple :=
    ActChart.triple_translate h _ _ hh.1
  have hval : HEq (Atl.lift (g * h) t u a).2
      (Atl.lift g (F.gen.triple h t) (F.strataAct h u) (Atl.lift h t u a)).2 := by
    have hba := ResolutionPullback.Atlas.barAct_base_congr Atl g htr hh.2
    exact hgh.2.trans ((Atl.barAct_mul g h a.1.1.triple a.2).trans (hba.symm.trans hg.2.symm))
  have ht : F.gen.triple (g * h) t = F.gen.triple g (F.gen.triple h t) := F.gen.triple_mul g h t
  have hu : HEq (F.strataAct (g * h) u) (F.strataAct g (F.strataAct h u)) :=
    (heq_of_eq (F.strataAct_mul g h u)).trans (cast_heq _ _)
  have key : ∀ {t₁ t₂ : FlowTriple P} (ht : t₁ = t₂)
      {s₁ : F.X.Strata t₁} {s₂ : F.X.Strata t₂} (hs : HEq s₁ s₂)
      (x : cornerIndex F.toFlowCategoryDiagram Atl.index t₁ s₁)
      (y : cornerIndex F.toFlowCategoryDiagram Atl.index t₂ s₂),
      ResolutionPullback.Atlas.SlotSame x.1.1 y.1.1 → HEq x.2 y.2 → HEq x y := by
    intro t₁ t₂ ht s₁ s₂ hs x y hslot hval
    subst ht
    obtain rfl := eq_of_heq hs
    exact heq_of_eq (Sigma.ext (Subtype.ext hslot.eq) hval)
  exact key ht hu _ _ hslot hval

/-! ### General `HA.totalDiagram` reindexing lemmas -/

private theorem totalMap_reindex_heq_id {R : Type} [CommRing R]
    {S : Type} [PartialOrder S] [Fintype S]
    (f : S → S) (hf : StrictMono f) (hfeq : ∀ s, f s = s)
    (D : HA.Diagram R S)
    (u : HA.DiagramHom D (comapDiagram f hf D))
    (hu : ∀ a b (h : a ≤ b), HEq (u.app a b h) (𝟙 (D.obj a b h))) :
    HA.totalMap u ≫ reindexTotal f hf D = 𝟙 (HA.totalDiagram D) := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  change reindexSum f hf D q (HA.flagSumMap u q
      (HA.flagSumIn D π q (HA.flagIn D π (q + (π : ℤ)) σ x))) =
    HA.flagSumIn D π q (HA.flagIn D π (q + (π : ℤ)) σ x)
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  have hflag : pushFlag f hf σ = σ := by
    ext i
    exact hfeq (σ i)
  have key : ∀ (τ : HA.BarFlag S π) (hτ : τ = σ)
      (w : (HA.flagValue D τ).X (q + (π : ℤ))),
      HEq w x →
      HA.flagSumIn D π q (HA.flagIn D π (q + (π : ℤ)) τ w) =
        HA.flagSumIn D π q (HA.flagIn D π (q + (π : ℤ)) σ x) := by
    intro τ hτ w hw
    subst hτ
    cases eq_of_heq hw
    rfl
  refine key _ hflag _ ?_
  have hu' := hu (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
  have h0 : f (σ 0) = σ 0 := hfeq (σ 0)
  have hL : f (σ (Fin.last π)) = σ (Fin.last π) := hfeq (σ (Fin.last π))
  have hval : ∀ {a₁ b₁ a₂ b₂ : S} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
      (φ : D.obj a₂ b₂ h₂ ⟶ D.obj a₁ b₁ h₁),
      HEq φ (𝟙 (D.obj a₂ b₂ h₂)) →
      ∀ (y : (D.obj a₂ b₂ h₂).X (q + (π : ℤ))),
      HEq ((φ.f (q + (π : ℤ))).hom y) y := by
    intro a₁ b₁ a₂ b₂ ha hb h₁ h₂ φ hφ y
    subst ha hb
    cases eq_of_heq hφ
    rfl
  exact hval h0 hL _ _ (u.app (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))) hu' x

private theorem totalMap_reindex_comp_heq {R : Type} [CommRing R]
    {S₁ S₂ S₃ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
    [PartialOrder S₃] [Fintype S₃]
    (f₁ : S₁ → S₂) (hf₁ : StrictMono f₁)
    (f₂ : S₂ → S₃) (hf₂ : StrictMono f₂)
    (f₃ : S₁ → S₃) (hf₃ : StrictMono f₃)
    (hf : ∀ s, f₃ s = f₂ (f₁ s))
    (D₁ : HA.Diagram R S₁) (D₂ : HA.Diagram R S₂) (D₃ : HA.Diagram R S₃)
    (u₁ : HA.DiagramHom D₁ (comapDiagram f₁ hf₁ D₂))
    (u₂ : HA.DiagramHom D₂ (comapDiagram f₂ hf₂ D₃))
    (u₃ : HA.DiagramHom D₁ (comapDiagram f₃ hf₃ D₃))
    (hu : ∀ a b (h : a ≤ b),
      HEq (u₃.app a b h) (u₁.app a b h ≫ u₂.app (f₁ a) (f₁ b) (hf₁.monotone h))) :
    HA.totalMap u₃ ≫ reindexTotal f₃ hf₃ D₃ =
      (HA.totalMap u₁ ≫ reindexTotal f₁ hf₁ D₂) ≫ (HA.totalMap u₂ ≫ reindexTotal f₂ hf₂ D₃) := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  change reindexSum f₃ hf₃ D₃ q (HA.flagSumMap u₃ q
      (HA.flagSumIn D₁ π q (HA.flagIn D₁ π (q + (π : ℤ)) σ x))) =
    reindexSum f₂ hf₂ D₃ q (HA.flagSumMap u₂ q
      (reindexSum f₁ hf₁ D₂ q (HA.flagSumMap u₁ q
        (HA.flagSumIn D₁ π q (HA.flagIn D₁ π (q + (π : ℤ)) σ x)))))
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  have hflag : pushFlag f₃ hf₃ σ = pushFlag f₂ hf₂ (pushFlag f₁ hf₁ σ) := by
    ext i
    exact hf (σ i)
  have key : ∀ (τ₁ τ₂ : HA.BarFlag S₃ π) (hτ : τ₁ = τ₂)
      (w₁ : (HA.flagValue D₃ τ₁).X (q + (π : ℤ)))
      (w₂ : (HA.flagValue D₃ τ₂).X (q + (π : ℤ))),
      HEq w₁ w₂ →
      HA.flagSumIn D₃ π q (HA.flagIn D₃ π (q + (π : ℤ)) τ₁ w₁) =
        HA.flagSumIn D₃ π q (HA.flagIn D₃ π (q + (π : ℤ)) τ₂ w₂) := by
    intro τ₁ τ₂ hτ w₁ w₂ hw
    subst hτ
    cases eq_of_heq hw
    rfl
  refine key _ _ hflag _ _ ?_
  have h0 : f₃ (σ 0) = f₂ (f₁ (σ 0)) := hf (σ 0)
  have hL : f₃ (σ (Fin.last π)) = f₂ (f₁ (σ (Fin.last π))) := hf (σ (Fin.last π))
  have hval : ∀ {a₁ b₁ a₂ b₂ : S₃} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
      {C : HA.ComplexOf R}
      (φ₁ : C ⟶ D₃.obj a₁ b₁ h₁) (φ₂ : C ⟶ D₃.obj a₂ b₂ h₂),
      HEq φ₁ φ₂ →
      ∀ (y : C.X (q + (π : ℤ))),
      HEq ((φ₁.f (q + (π : ℤ))).hom y) ((φ₂.f (q + (π : ℤ))).hom y) := by
    intro a₁ b₁ a₂ b₂ ha hb h₁ h₂ C φ₁ φ₂ hφ y
    subst ha hb
    cases eq_of_heq hφ
    rfl
  exact hval h0 hL _ _ _ _ (hu (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))) x

end Helpers

/-! ### Shared helpers for `actRel` -/

private theorem actRel_seedAct
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ)
    {s u : F.X.Strata t} (h : s ≤ u)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    labelAt (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab ((φ s u h).idx a) =
      labelAt (subB.atlas t u).atlas.lab a ∧
    HEq (data.seedAt (F.gen.triple g t) (F.strataAct g u) ((φ s u h).idx a))
      (data.seedAt t u a) := by
  have hidx := hφ.idx s u h a
  have hspec := Atl.lift_spec g t u (Resolution.incIdx e t u a)
  set b := (φ s u h).idx a
  have hb1 : b.1.1 = (Atl.lift g t u (Resolution.incIdx e t u a)).1.1 := by
    have := congrArg (fun x => x.1.1) hidx
    exact this
  have hslot : IsTranslateSlot F.gen g a.1.1 b.1.1 := hb1.symm ▸ hspec.1
  have htr : b.1.1.triple = F.gen.triple g a.1.1.triple :=
    ActChart.triple_translate g a.1.1 b.1.1 hslot
  have hb2_heq : HEq (e b.1.1.triple b.2).val (Atl.barAct g a.1.1.triple (e a.1.1.triple a.2).val) := by
    have hinc2 : HEq (Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u) b).2
        (Atl.lift g t u (Resolution.incIdx e t u a)).2 :=
      ResolutionPullback.Atlas.snd_heq hidx
    exact hinc2.trans hspec.2
  let a' : subB.index (F.gen.triple g a.1.1.triple) := cast (congrArg subB.index htr) b.2
  have ha'_heq : HEq a' b.2 := cast_heq _ _
  have he_eq : (e (F.gen.triple g a.1.1.triple) a').val =
      Atl.barAct g a.1.1.triple (e a.1.1.triple a.2).val := by
    have key : ∀ {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (x₁ : subB.index T₁) (x₂ : subB.index T₂),
        HEq x₁ x₂ → HEq (e T₁ x₁).val (e T₂ x₂).val := by
      intro T₁ T₂ hT x₁ x₂ hx
      subst hT
      cases eq_of_heq hx
      rfl
    exact eq_of_heq ((key htr.symm a' b.2 ha'_heq).trans hb2_heq)
  obtain ⟨hlab_s, hseed_s⟩ := h_seed g a.1.1.triple a.2 a' he_eq
  have hlab_b : data.baseLabel b.1.1.triple b.2 = data.baseLabel (F.gen.triple g a.1.1.triple) a' := by
    have key : ∀ {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (x₁ : subB.index T₁) (x₂ : subB.index T₂),
        HEq x₁ x₂ → data.baseLabel T₁ x₁ = data.baseLabel T₂ x₂ := by
      intro T₁ T₂ hT x₁ x₂ hx
      subst hT
      cases eq_of_heq hx
      rfl
    exact key htr b.2 a' ha'_heq.symm
  have hseed_b : HEq (data.seed b.1.1.triple b.2).val
      (data.seed (F.gen.triple g a.1.1.triple) a').val := by
    have key : ∀ {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (x₁ : subB.index T₁) (x₂ : subB.index T₂),
        HEq x₁ x₂ → HEq (data.seed T₁ x₁).val (data.seed T₂ x₂).val := by
      intro T₁ T₂ hT x₁ x₂ hx
      subst hT
      cases eq_of_heq hx
      rfl
    exact key htr b.2 a' ha'_heq.symm
  refine ⟨?_, ?_⟩
  · rw [data.baseLabel_spec, data.baseLabel_spec, hlab_b, hlab_s]
  · exact (data.seedAt_heq _ _ b).trans (hseed_b.trans (hseed_s.trans (data.seedAt_heq _ _ a).symm))

private theorem actRel_cycleAct
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ)
    {s u : F.X.Strata t} (h : s ≤ u)
    (S : Set (cornerIndex F.toFlowCategoryDiagram subB.index t u)) [Fintype ↥S]
    (S' : Set (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t) (F.strataAct g u)))
    [Fintype ↥S']
    (hSS' : ∀ a, a ∈ S ↔ (φ s u h).idx a ∈ S') :
    ((vectorTransport (atlasMapComplFinIso (φ s u h) S S' hSS') R).f 0).hom
        (data.cycleOn t u (Finset.univ \ GA.upSet S Finset.univ)).val =
      (data.cycleOn (F.gen.triple g t) (F.strataAct g u)
        (Finset.univ \ GA.upSet S' Finset.univ)).val :=
  CycleProduct.cycleProd_vt R
    (subB.atlas t u).atlas.lab (data.seedAt t u)
    (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab
    (data.seedAt (F.gen.triple g t) (F.strataAct g u))
    (Finset.univ \ GA.upSet S Finset.univ)
    (Finset.univ \ GA.upSet S' Finset.univ)
    (atlasMapComplFinIso (φ s u h) S S' hSS')
    (fun a => (actRel_seedAct Atl B subB e hc data h_seed hφ h a.1).1)
    (fun a v => hφ.obs s u h a.1 v)
    (fun a => (actRel_seedAct Atl B subB e hc data h_seed hφ h a.1).2)

private theorem actRel_incRestr
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram)
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (t : FlowTriple P) {u' u : F.X.Strata t} (h : u' ≤ u)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    Resolution.incIdx e t u' (restrIdx subB.index h a) =
      restrIdx Atl.index h (Resolution.incIdx e t u a) := rfl

private theorem actRel_incFace
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram)
    (e : ∀ t, subB.index t ≃ ↥(B t))
    {T U : FlowTriple P} (d : FaceDatum T U) (u : F.X.Strata U)
    (a : cornerIndex F.toFlowCategoryDiagram subB.index U u) :
    Resolution.incIdx e T (faceStratum F.X d u) (faceIdx subB.index d u a) =
      faceIdx Atl.index d u (Resolution.incIdx e U u a) := by
  refine Sigma.ext rfl ?_
  have htr : (a.1.1.ofFace d).triple = a.1.1.triple := a.1.1.triple_ofFace d
  have key : ∀ {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (x : subB.index T₂),
      HEq (e T₁ (cast (congrArg subB.index hT.symm) x)).val
        (cast (congrArg Atl.index hT.symm) (e T₂ x).val) := by
    intro T₁ T₂ hT x
    subst hT
    rfl
  exact key htr a.2

/-! ### Part 1: Naturality (`RelActNatural`) -/

private theorem actRel_natural
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (hlevel : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_restr : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val) :
    ∀ (g : H) (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data g t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ),
      ResolutionPinning.RelActNatural Atl data φ := by
    have hinc_inj : ∀ t u, Function.Injective
        (Resolution.incIdx (D := F.toFlowCategoryDiagram) (full := Atl.toCornerAtlas) e t u) :=
      fun t u => (hrestr t u).1
    have hcycle_act := @actRel_cycleAct Z P H _ F Atl B subB _ e hc R _ data h_seed
    have hinc_restr := @actRel_incRestr Z P H _ F Atl B subB e
    intro g t φ hφ a b c u h i l r
    -- Split `relMap` into `extendMap` square and `pushMap` square
    have hext : extendMap data t (l.trans i) r ≫
          virtualTransport (φ a u (l.trans i)) R (data.units t u)
            (data.units (F.gen.triple g t) (F.strataAct g u)) =
        virtualTransport (φ a b h) R (data.units t b)
            (data.units (F.gen.triple g t) (F.strataAct g b)) ≫
          extendMap data (F.gen.triple g t)
            (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r) := by
      have hidx_comm : ∀ x : cornerIndex F.toFlowCategoryDiagram subB.index t b,
          (φ a u (l.trans i)).idx (restrIdx subB.index r x) =
            restrIdx subB.index (F.strataAct_mono g r) ((φ a b h).idx x) := by
        intro x
        apply hinc_inj
        rw [hφ.idx a u (l.trans i) (restrIdx subB.index r x), hinc_restr,
          lift_restrIdx Atl g t r, hinc_restr, hφ.idx a b h x]
      have hSS' : ∀ y : cornerIndex F.toFlowCategoryDiagram subB.index t u,
          y ∈ Set.range (restrIdx subB.index r) ↔
            (φ a u (l.trans i)).idx y ∈ Set.range (restrIdx subB.index (F.strataAct_mono g r)) := by
        intro y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(φ a b h).idx x, (hidx_comm x).symm⟩
        · rintro ⟨x', hx'⟩
          obtain ⟨x, rfl⟩ := (φ a b h).idx.surjective x'
          refine ⟨x, (φ a u (l.trans i)).idx.injective ?_⟩
          exact (hidx_comm x).trans hx'
      have hcomm : atlasMapComp (restrMap data t (l.trans i) r)
            (atlasMapRestrict (φ a u (l.trans i))
              (Set.range (restrIdx subB.index r))
              (Set.range (restrIdx subB.index (F.strataAct_mono g r)))
              (data.restrValid t a b u (l.trans i) r)
              (data.restrValid (F.gen.triple g t) (F.strataAct g a) (F.strataAct g b)
                (F.strataAct g u) (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))
              hSS') =
          atlasMapComp (φ a b h)
            (restrMap data (F.gen.triple g t)
              (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r)) := by
        refine atlasMap_ext ?_ ?_ ?_ ?_
        · intro x
          exact Subtype.ext (hidx_comm x)
        · intro x gx
          exact (hφ.gam a u (l.trans i) (restrIdx subB.index r x)
              ((restrMap data t (l.trans i) r).gam x gx)).trans
            ((restrMap_gam_heq data t (l.trans i) r x gx).trans
              ((hφ.gam a b h x gx).symm.trans
                (restrMap_gam_heq data (F.gen.triple g t)
                  (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r)
                  ((φ a b h).idx x) ((φ a b h).gam x gx)).symm))
        · intro x vx
          exact (hφ.obs a u (l.trans i) (restrIdx subB.index r x)
              ((restrMap data t (l.trans i) r).obs x vx)).trans
            ((restrMap_obs_heq data t (l.trans i) r x vx).trans
              ((hφ.obs a b h x vx).symm.trans
                (restrMap_obs_heq data (F.gen.triple g t)
                  (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r)
                  ((φ a b h).idx x) ((φ a b h).obs x vx)).symm))
        · intro I K hK hK_rhs y
          refine Subtype.ext ?_
          apply (hc (F.gen.triple g t) (F.strataAct g u)
            (GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K)).injective
          have h1 : HEq (hc (F.gen.triple g t) (F.strataAct g u)
              (GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K)
              ((atlasMapComp (restrMap data t (l.trans i) r)
                (atlasMapRestrict (φ a u (l.trans i)) _ _ _ _ hSS')).chart I K hK y).val)
              (Atl.chartAct g t u _ (hc t u _
                ((restrMap data t (l.trans i) r).chart I (I.map (restrMap data t (l.trans i) r).idx.toEmbedding)
                  ((restrMap data t (l.trans i) r).mem_image I) y).val)) := by
            have hK' : ∀ z, z ∈ GA.upSet (Set.range (restrIdx subB.index r))
                  (I.map (restrMap data t (l.trans i) r).idx.toEmbedding) ↔
                (φ a u (l.trans i)).idx z ∈
                  GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K := by
              intro z
              rw [GA.mem_upSet, GA.mem_upSet]
              constructor
              · rintro ⟨hz, hzI⟩
                rw [Finset.mem_map] at hzI
                obtain ⟨x, hxI, hx_eq⟩ := hzI
                refine ⟨(hSS' z).1 hz, ?_⟩
                have hmem := (hK x).1 hxI
                convert hmem using 1
                apply Subtype.ext
                exact congrArg (φ a u (l.trans i)).idx (congrArg Subtype.val hx_eq).symm
              · rintro ⟨hz', hmem⟩
                have hz : z ∈ Set.range (restrIdx subB.index r) := (hSS' z).2 hz'
                obtain ⟨x, hx⟩ := (atlasMapComp (restrMap data t (l.trans i) r)
                    (atlasMapRestrict (φ a u (l.trans i)) _ _
                      (data.restrValid t a b u (l.trans i) r)
                      (data.restrValid (F.gen.triple g t) (F.strataAct g a) (F.strataAct g b)
                        (F.strataAct g u) (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))
                      hSS')).idx.surjective
                  ⟨(φ a u (l.trans i)).idx z, hz'⟩
                have hxI : x ∈ I := (hK x).2 (hx.symm ▸ hmem)
                have hz_eq : ((restrMap data t (l.trans i) r).idx x) = ⟨z, hz⟩ :=
                  Subtype.ext ((φ a u (l.trans i)).idx.injective (congrArg Subtype.val hx))
                exact ⟨hz, Finset.mem_map.2 ⟨x, hxI, hz_eq⟩⟩
            exact hφ.chart a u (l.trans i) _
              (GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K) hK' _
          have hy_lev : (subB.atlas t b).chartLevel I y.val ≤ ⟨u, r⟩ :=
            le_trans y.property (show (⟨a, h⟩ : CornerStrata F.toFlowCategoryDiagram t b) ≤ ⟨u, r⟩ from l.trans i)
          have hy'_lev : (Atl.atlas t b).chartLevel _ (hc t b I y.val) ≤ ⟨u, r⟩ := by
            change ((Atl.atlas t b).chartLevel _ (hc t b I y.val)).1 ≤ u
            rw [← hlevel t b I y.val]
            exact hy_lev
          have hz_lev : (Atl.atlas (F.gen.triple g t) (F.strataAct g b)).chartLevel _
              (Atl.chartAct g t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val)) ≤
              ⟨F.strataAct g u, F.strataAct_mono g r⟩ := by
            change ((Atl.atlas (F.gen.triple g t) (F.strataAct g b)).chartLevel _ _).1 ≤ F.strataAct g u
            rw [Atl.chartAct_level]
            exact F.strataAct_mono g hy'_lev
          have hJeq_u : GA.upSet (Set.range (restrIdx subB.index r))
                (I.map (restrMap data t (l.trans i) r).idx.toEmbedding) =
              I.image (restrIdx subB.index r) :=
            upSet_map_restrict (restrIdx subB.index r) (restrMap data t (l.trans i) r).idx
              (fun _ => rfl) I
          have h2 : HEq (hc t u _
              ((restrMap data t (l.trans i) r).chart I
                (I.map (restrMap data t (l.trans i) r).idx.toEmbedding)
                ((restrMap data t (l.trans i) r).mem_image I) y).val)
              (Atl.identification.restr t u b r _ ⟨hc t b I y.val, hy'_lev⟩) := by
            have hcast := h_restr t u b r I y.val hy_lev hy'_lev
            have hrm : HEq ((restrMap data t (l.trans i) r).chart I
                (I.map (restrMap data t (l.trans i) r).idx.toEmbedding)
                ((restrMap data t (l.trans i) r).mem_image I) y).val
                (data.ident.restr t u b r I ⟨y.val, hy_lev⟩) :=
              spaceCast_heq (subB.atlas t u).atlas.charts _ _
            have hcc : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)}
                (hJ : J₁ = J₂) (w₁ : (subB.atlas t u).atlas.charts.space J₁)
                (w₂ : (subB.atlas t u).atlas.charts.space J₂),
                HEq w₁ w₂ → HEq (hc t u J₁ w₁) (hc t u J₂ w₂) := by
              intro J₁ J₂ hJ w₁ w₂ hw
              subst hJ
              cases eq_of_heq hw
              rfl
            exact (hcc hJeq_u _ _ hrm).trans hcast
          have h12 : HEq (Atl.chartAct g t u _ (hc t u _
              ((restrMap data t (l.trans i) r).chart I
                (I.map (restrMap data t (l.trans i) r).idx.toEmbedding)
                ((restrMap data t (l.trans i) r).mem_image I) y).val))
              (Atl.chartAct g t u _ (Atl.identification.restr t u b r _ ⟨hc t b I y.val, hy'_lev⟩)) := by
            have hJeq : (GA.upSet (Set.range (restrIdx subB.index r))
                  (I.map (restrMap data t (l.trans i) r).idx.toEmbedding)).image
                (Resolution.incIdx e t u) =
                (I.image (Resolution.incIdx e t b)).image (restrIdx Atl.index r) := by
              rw [hJeq_u, Finset.image_image, Finset.image_image]
              rfl
            have key : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index t u)}
                (hJ : J₁ = J₂) (w₁ : (Atl.atlas t u).atlas.charts.space J₁)
                (w₂ : (Atl.atlas t u).atlas.charts.space J₂),
                HEq w₁ w₂ → HEq (Atl.chartAct g t u J₁ w₁) (Atl.chartAct g t u J₂ w₂) := by
              intro J₁ J₂ hJ w₁ w₂ hw
              subst hJ
              cases eq_of_heq hw
              rfl
            exact key hJeq _ _ h2
          have h3 := Atl.chartAct_restr g t u b r (I.image (Resolution.incIdx e t b))
            (hc t b I y.val) hy'_lev hz_lev
          -- RHS
          set I' := I.map (φ a b h).idx.toEmbedding
          set y' := (φ a b h).chart I I' ((φ a b h).mem_image I) y
          have hy'_sub : (subB.atlas (F.gen.triple g t) (F.strataAct g b)).chartLevel I' y'.val ≤
              ⟨F.strataAct g u, F.strataAct_mono g r⟩ :=
            le_trans y'.property (show (⟨F.strataAct g a, F.strataAct_mono g h⟩ :
              CornerStrata F.toFlowCategoryDiagram (F.gen.triple g t) (F.strataAct g b)) ≤
              ⟨F.strataAct g u, F.strataAct_mono g r⟩ from F.strataAct_mono g (l.trans i))
          have hy'_atl : (Atl.atlas (F.gen.triple g t) (F.strataAct g b)).chartLevel _
              (hc (F.gen.triple g t) (F.strataAct g b) I' y'.val) ≤
              ⟨F.strataAct g u, F.strataAct_mono g r⟩ := by
            change ((Atl.atlas _ _).chartLevel _ _).1 ≤ F.strataAct g u
            rw [← hlevel _ _ I' y'.val]
            exact hy'_sub
          have h4 : HEq (hc (F.gen.triple g t) (F.strataAct g u)
              (GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K)
              ((atlasMapComp (φ a b h) (restrMap data (F.gen.triple g t)
                (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))).chart I K hK_rhs y).val)
              (Atl.identification.restr (F.gen.triple g t) (F.strataAct g u) (F.strataAct g b)
                (F.strataAct_mono g r) _
                ⟨hc (F.gen.triple g t) (F.strataAct g b) I' y'.val, hy'_atl⟩) := by
            have hrm' : HEq ((atlasMapComp (φ a b h) (restrMap data (F.gen.triple g t)
                (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))).chart I K hK_rhs y).val
                (data.ident.restr (F.gen.triple g t) (F.strataAct g u) (F.strataAct g b)
                  (F.strataAct_mono g r) I' ⟨y'.val, hy'_sub⟩) :=
              spaceCast_heq (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts _ _
            have hJeq' : GA.upSet (Set.range (restrIdx subB.index (F.strataAct_mono g r))) K =
                I'.image (restrIdx subB.index (F.strataAct_mono g r)) :=
              upSet_eq_image_of_iff (φ a b h).idx (restrIdx subB.index (F.strataAct_mono g r))
                (restrMap data (F.gen.triple g t) (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r)).idx
                (fun _ => rfl) I K hK_rhs
            have hcc : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index
                  (F.gen.triple g t) (F.strataAct g u))}
                (hJ : J₁ = J₂) (w₁ : (subB.atlas _ _).atlas.charts.space J₁)
                (w₂ : (subB.atlas _ _).atlas.charts.space J₂),
                HEq w₁ w₂ → HEq (hc _ _ J₁ w₁) (hc _ _ J₂ w₂) := by
              intro J₁ J₂ hJ w₁ w₂ hw
              subst hJ
              cases eq_of_heq hw
              rfl
            exact (hcc hJeq' _ _ hrm').trans (h_restr _ _ _ _ I' y'.val hy'_sub hy'_atl)
          have h5 : HEq (Atl.identification.restr (F.gen.triple g t) (F.strataAct g u)
                (F.strataAct g b) (F.strataAct_mono g r) _
                ⟨hc (F.gen.triple g t) (F.strataAct g b) I' y'.val, hy'_atl⟩)
              (Atl.identification.restr (F.gen.triple g t) (F.strataAct g u)
                (F.strataAct g b) (F.strataAct_mono g r) _
                ⟨Atl.chartAct g t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val), hz_lev⟩) := by
            have hJeq : I'.image (Resolution.incIdx e (F.gen.triple g t) (F.strataAct g b)) =
                (I.image (Resolution.incIdx e t b)).image (Atl.lift g t b) := by
              ext z
              simp only [I', Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                exact ⟨Resolution.incIdx e t b x, ⟨x, hxI, rfl⟩, (hφ.idx a b h x).symm⟩
              · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                exact ⟨(φ a b h).idx x, ⟨x, hxI, rfl⟩, hφ.idx a b h x⟩
            have hch := hφ.chart a b h I I' ((φ a b h).mem_image I) y
            have key : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index
                  (F.gen.triple g t) (F.strataAct g b))}
                (hJ : J₁ = J₂)
                (w₁ : (Atl.atlas _ _).atlas.charts.space J₁)
                (w₂ : (Atl.atlas _ _).atlas.charts.space J₂)
                (hw₁ : (Atl.atlas _ _).chartLevel J₁ w₁ ≤ ⟨F.strataAct g u, F.strataAct_mono g r⟩)
                (hw₂ : (Atl.atlas _ _).chartLevel J₂ w₂ ≤ ⟨F.strataAct g u, F.strataAct_mono g r⟩),
                HEq w₁ w₂ →
                HEq (Atl.identification.restr (F.gen.triple g t) (F.strataAct g u)
                    (F.strataAct g b) (F.strataAct_mono g r) J₁ ⟨w₁, hw₁⟩)
                  (Atl.identification.restr (F.gen.triple g t) (F.strataAct g u)
                    (F.strataAct g b) (F.strataAct_mono g r) J₂ ⟨w₂, hw₂⟩) := by
              intro J₁ J₂ hJ w₁ w₂ hw₁ hw₂ hw
              subst hJ
              cases eq_of_heq hw
              rfl
            exact key hJeq _ _ hy'_atl hz_lev hch
          exact eq_of_heq (h1.trans (h12.trans (h3.trans (h5.symm.trans h4.symm))))
      exact virtualTransport_faceComponent (R := R)
        (P := closedA data t h) (Q := closedA data t (l.trans i))
        (P' := closedA data (F.gen.triple g t) (F.strataAct_mono g h))
        (Q' := closedA data (F.gen.triple g t) (F.strataAct_mono g (l.trans i)))
        (data.units t b) (data.units t u)
        (data.units (F.gen.triple g t) (F.strataAct g b))
        (data.units (F.gen.triple g t) (F.strataAct g u))
        (Set.range (restrIdx subB.index r))
        (Set.range (restrIdx subB.index (F.strataAct_mono g r)))
        (data.restrValid t a b u (l.trans i) r)
        (data.restrValid (F.gen.triple g t) (F.strataAct g a) (F.strataAct g b)
          (F.strataAct g u) (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))
        (fun x => data.units t u x.val)
        (fun x => data.units (F.gen.triple g t) (F.strataAct g u) x.val)
        (restrMap data t (l.trans i) r)
        (restrMap data (F.gen.triple g t) (F.strataAct_mono g (l.trans i)) (F.strataAct_mono g r))
        (φ a b h) (φ a u (l.trans i)) hSS' hcomm
        (data.restrCycle t u b r).val (data.restrCycle t u b r).closed
        (data.restrCycle (F.gen.triple g t) (F.strataAct g u) (F.strataAct g b) (F.strataAct_mono g r)).val
        (data.restrCycle (F.gen.triple g t) (F.strataAct g u) (F.strataAct g b) (F.strataAct_mono g r)).closed
        (hcycle_act hφ (l.trans i) _ _ hSS')
    -- Push square
    have hpush : pushMap data t l i ≫ relActApp Atl data φ c u i =
        relActApp Atl data φ a u (l.trans i) ≫
          pushMap data (F.gen.triple g t) (F.strataAct_mono g l) (F.strataAct_mono g i) := by
      by_cases hac : a = c
      · subst hac
        rw [pushMap_self, pushMap_self, Category.id_comp, Category.comp_id]
      · have hac' : F.strataAct g a ≠ F.strataAct g c := fun e =>
          hac (strataAct_injective g t e)
        rw [pushMap_of_ne data t l i hac,
          pushMap_of_ne data (F.gen.triple g t) (F.strataAct_mono g l) (F.strataAct_mono g i) hac']
        have hlab : (φ c u i).toLabelIso = (φ a u (l.trans i)).toLabelIso := by
          have h1 := hφ.idx c u i
          have h2 := hφ.idx a u (l.trans i)
          have h3 := hφ.gam c u i
          have h4 := hφ.gam a u (l.trans i)
          have h5 := hφ.obs c u i
          have h6 := hφ.obs a u (l.trans i)
          generalize φ c u i = ψ₁ at h1 h3 h5 ⊢
          generalize φ a u (l.trans i) = ψ₂ at h2 h4 h6 ⊢
          obtain ⟨⟨idx₁, gam₁, obs₁, oa₁⟩, _, _, _, _, _, _⟩ := ψ₁
          obtain ⟨⟨idx₂, gam₂, obs₂, oa₂⟩, _, _, _, _, _, _⟩ := ψ₂
          dsimp only at h1 h2 h3 h4 h5 h6 ⊢
          have ei : idx₁ = idx₂ := Equiv.ext fun x => hinc_inj _ _ ((h1 x).trans (h2 x).symm)
          subst ei
          have eg : gam₁ = gam₂ := funext fun x => MulEquiv.ext fun gx =>
            eq_of_heq ((h3 x gx).trans (h4 x gx).symm)
          subst eg
          have eo : obs₁ = obs₂ := funext fun x => ContinuousLinearEquiv.ext <| funext fun vx =>
            eq_of_heq ((h5 x vx).trans (h6 x vx).symm)
          subst eo
          rfl
        have hchart : ∀ I K hK hK' (y : (closedA data t (l.trans i)).charts.space I),
            ((φ c u i).chart I K hK' ⟨y.val, le_trans y.property l⟩).val =
              ((φ a u (l.trans i)).chart I K hK y).val := by
          intro I K hK hK' y
          apply (hc (F.gen.triple g t) (F.strataAct g u) K).injective
          exact eq_of_heq ((hφ.chart c u i I K hK' ⟨y.val, le_trans y.property l⟩).trans
            (hφ.chart a u (l.trans i) I K hK y).symm)
        ext q : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hca : (F.strataAct g a).codim = a.codim := codim_strataAct Atl g t a
        have hcc : (F.strataAct g c).codim = c.codim := codim_strataAct Atl g t c
        have key : ∀ (ka kc : ℕ) (hka : ka = a.codim) (hkc : kc = c.codim)
            (hdimB : (subB.atlas (F.gen.triple g t) (F.strataAct g u)).baseStrata.dim
              ⟨F.strataAct g c, F.strataAct_mono g i⟩ =
              (subB.atlas (F.gen.triple g t) (F.strataAct g u)).baseStrata.dim
              ⟨F.strataAct g a, F.strataAct_mono g (l.trans i)⟩ + ((ka : ℤ) - (kc : ℤ))),
            ((eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                (relV data (F.gen.triple g t) (F.strataAct_mono g i))) hkc.symm)).f q).hom
              (((virtualTransport (φ c u i) R (data.units t u)
                  (data.units (F.gen.triple g t) (F.strataAct g u))).f (q - (c.codim : ℤ))).hom
                (pushOp (subB.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
                  (s := ⟨a, l.trans i⟩) (t := ⟨c, i⟩) l ((a.codim : ℤ) - c.codim)
                  (codim_dim t l i) (q - (a.codim : ℤ)) (q - (c.codim : ℤ)) (by omega) x)) =
            pushOp (subB.atlas (F.gen.triple g t) (F.strataAct g u))
              (data.valid (F.gen.triple g t) (F.strataAct g u)) R
              (data.units (F.gen.triple g t) (F.strataAct g u)) (fullSupport _)
              (s := ⟨F.strataAct g a, F.strataAct_mono g (l.trans i)⟩)
              (t := ⟨F.strataAct g c, F.strataAct_mono g i⟩) (F.strataAct_mono g l)
              ((ka : ℤ) - (kc : ℤ)) hdimB (q - (ka : ℤ)) (q - (kc : ℤ)) (by omega)
              (((eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                (relV data (F.gen.triple g t) (F.strataAct_mono g (l.trans i)))) hka.symm)).f q).hom
                (((virtualTransport (φ a u (l.trans i)) R (data.units t u)
                  (data.units (F.gen.triple g t) (F.strataAct g u))).f (q - (a.codim : ℤ))).hom x)) := by
          intro ka kc hka hkc hdimB
          subst hka hkc
          simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
          exact (virtualTransport_pushOp (R := R) (subB.atlas t u)
            (subB.atlas (F.gen.triple g t) (F.strataAct g u))
            (data.valid t u) (data.valid (F.gen.triple g t) (F.strataAct g u))
            (data.units t u) (data.units (F.gen.triple g t) (F.strataAct g u))
            l (F.strataAct_mono g l) ((a.codim : ℤ) - c.codim)
            (codim_dim t l i) hdimB (φ a u (l.trans i)) (φ c u i) hlab hchart
            (q - (a.codim : ℤ)) (q - (c.codim : ℤ)) (by omega) x).symm
        exact key (F.strataAct g a).codim (F.strataAct g c).codim hca hcc
          (codim_dim (F.gen.triple g t) (F.strataAct_mono g l) (F.strataAct_mono g i))
    -- Combine extend square and push square
    unfold relMap
    rw [Category.assoc, hpush, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    unfold relActApp
    rw [← Category.assoc, ← shiftMap_comp, hext, shiftMap_comp, Category.assoc]
    have hca : (F.strataAct g a).codim = a.codim := codim_strataAct Atl g t a
    have key : ∀ (ka : ℕ) (hka : ka = a.codim),
        shiftMap (extendMap data (F.gen.triple g t) (F.strataAct_mono g (l.trans i))
            (F.strataAct_mono g r)) (a.codim : ℤ) ≫
          eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
            (relV data (F.gen.triple g t) (F.strataAct_mono g (l.trans i)))) hka.symm) =
        eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
            (relV data (F.gen.triple g t) (F.strataAct_mono g h))) hka.symm) ≫
          shiftMap (extendMap data (F.gen.triple g t) (F.strataAct_mono g (l.trans i))
            (F.strataAct_mono g r)) (ka : ℤ) := by
      intro ka hka
      subst hka
      simp
    rw [key (F.strataAct g a).codim hca]
    exact (Category.assoc _ _ _).symm

/-! ### Part 2: Unitality (`g = 1`) -/

private theorem actRel_one
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (coh : ∀ t, AugmentedFlow.Coherent data t) :
    ∀ (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data 1 t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data 1 t φ)
      (n : ResolutionPinning.RelActNatural Atl data φ),
      HEq (ResolutionPinning.relActOf Atl data coh φ n) (𝟙 (AugmentedFlow.augRel (coh t))) := by
    have hinc_inj : ∀ t u, Function.Injective
        (Resolution.incIdx (D := F.toFlowCategoryDiagram) (full := Atl.toCornerAtlas) e t u) :=
      fun t u => (hrestr t u).1
    intro t φ hφ n
    unfold relActOf
    have ht : F.gen.triple 1 t = t := F.gen.triple_one t
    have hkey : ∀ (t' : FlowTriple P) (ht' : t' = t)
        (f : F.X.Strata t → F.X.Strata t') (hf : StrictMono f)
        (hfeq : ∀ s, HEq (f s) s)
        (u : HA.DiagramHom (relDiag (coh t)) (comapDiagram f hf (relDiag (coh t'))))
        (hu : ∀ a b (h : a ≤ b), HEq (u.app a b h) (relActApp Atl data φ a b h)),
        HEq (HA.totalMap u ≫ reindexTotal f hf (relDiag (coh t'))) (𝟙 (augRel (coh t))) := by
      intro t' ht' f hf hfeq u hu
      subst t'
      have hterm : ∀ a b (h : a ≤ b), HEq (u.app a b h) (𝟙 ((relDiag (coh t)).obj a b h)) := by
        intro a b h
        have hact : ∀ (t₁ : FlowTriple P) (ht₁ : t₁ = t)
            (f₁ : F.X.Strata t → F.X.Strata t₁) (hf₁ : ∀ s, HEq (f₁ s) s)
            (hmono : ∀ {x y : F.X.Strata t}, x ≤ y → f₁ x ≤ f₁ y)
            (ψ : AtlasMap (closedA data t h) (closedA data t₁ (hmono h)))
            (hidx : ∀ x, Resolution.incIdx e t₁ (f₁ b) (ψ.idx x) =
              cast (congrArg (fun p : Σ T, F.X.Strata T => cornerIndex F.toFlowCategoryDiagram Atl.index p.1 p.2)
                (show (⟨t, b⟩ : Σ T, F.X.Strata T) = ⟨t₁, f₁ b⟩ from
                  Sigma.ext ht₁.symm (hf₁ b).symm)) (Resolution.incIdx e t b x))
            (hgam : ∀ x gx, HEq (ψ.gam x gx) gx)
            (hobs : ∀ x vx, HEq (ψ.obs x vx) vx)
            (hch : ∀ I K hK y, HEq (hc t₁ (f₁ b) K (ψ.chart I K hK y).val) (hc t b I y.val)),
            HEq (shiftMap (virtualTransport ψ R (data.units t b) (data.units t₁ (f₁ b))) (a.codim : ℤ) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) (relV data t₁ (hmono h)))
                  (show a.codim = (f₁ a).codim by
                    subst t₁; rw [eq_of_heq (hf₁ a)])))
              (𝟙 (relTerm data t h)) := by
          intro t₁ ht₁ f₁ hf₁ hmono ψ hidx hgam hobs hch
          subst t₁
          have hf₁_eq : f₁ = id := funext fun s => eq_of_heq (hf₁ s)
          subst hf₁_eq
          have hψ : ψ = atlasMapId (closedA data t h) := by
            refine atlasMap_ext ?_ hgam hobs ?_
            · intro x
              exact hinc_inj t b (hidx x)
            · intro I K hK _ y
              refine Subtype.ext ?_
              apply (hc t b K).injective
              have hIK : I = K := by
                ext x
                have : ψ.idx x = x := hinc_inj t b (hidx x)
                rw [hK x, this]
              subst hIK
              exact eq_of_heq (hch I I hK y)
          subst hψ
          rw [virtualTransport_id, shiftMap_id, eqToHom_refl, Category.id_comp]
          exact HEq.rfl
        have hidx1 : ∀ x, Resolution.incIdx e (F.gen.triple 1 t) (F.strataAct 1 b) ((φ a b h).idx x) =
            cast (congrArg (fun p : Σ T, F.X.Strata T => cornerIndex F.toFlowCategoryDiagram Atl.index p.1 p.2)
              (show (⟨t, b⟩ : Σ T, F.X.Strata T) = ⟨F.gen.triple 1 t, F.strataAct 1 b⟩ from
                Sigma.ext ht.symm ((heq_of_eq (F.strataAct_one b)).trans (cast_heq _ _)).symm)) (Resolution.incIdx e t b x) := by
          intro x
          exact eq_of_heq ((heq_of_eq (hφ.idx a b h x)).trans
            ((lift_one Atl t b (Resolution.incIdx e t b x)).trans (cast_heq _ _).symm))
        have hch1 : ∀ I K hK y,
            HEq (hc (F.gen.triple 1 t) (F.strataAct 1 b) K ((φ a b h).chart I K hK y).val)
              (hc t b I y.val) := fun I K hK y =>
          (hφ.chart a b h I K hK y).trans (Atl.chartAct_one t b _ (hc t b I y.val))
        exact (hu a b h).trans (hact (F.gen.triple 1 t) ht (F.strataAct 1)
          (fun s => (heq_of_eq (F.strataAct_one s)).trans (cast_heq _ _)) (fun h' => F.strataAct_mono 1 h')
          (φ a b h) hidx1 (hφ.gam a b h) (hφ.obs a b h) hch1)
      exact heq_of_eq (totalMap_reindex_heq_id f hf (fun s => eq_of_heq (hfeq s)) (relDiag (coh t)) u hterm)
    exact hkey (F.gen.triple 1 t) ht (F.strataAct 1) (strataAct_strictMono Atl 1 t)
      (fun s => (heq_of_eq (F.strataAct_one s)).trans (cast_heq _ _)) _ (fun _ _ _ => HEq.rfl)
/-! ### Part 3: Multiplicativity (`g * h`) -/

private theorem actRel_mul
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (coh : ∀ t, AugmentedFlow.Coherent data t) :
    ∀ (g h : H) (t : FlowTriple P)
      (φ₁ : ResolutionPinning.ChartActFamily data h t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data h t φ₁)
      (φ₂ : ResolutionPinning.ChartActFamily data g (F.gen.triple h t))
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g (F.gen.triple h t) φ₂)
      (φ₃ : ResolutionPinning.ChartActFamily data (g * h) t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data (g * h) t φ₃)
      (n₁ : ResolutionPinning.RelActNatural Atl data φ₁)
      (n₂ : ResolutionPinning.RelActNatural Atl data φ₂)
      (n₃ : ResolutionPinning.RelActNatural Atl data φ₃),
      HEq (ResolutionPinning.relActOf Atl data coh φ₃ n₃)
        (ResolutionPinning.relActOf Atl data coh φ₁ n₁ ≫
          ResolutionPinning.relActOf Atl data coh φ₂ n₂) := by
    have hinc_inj : ∀ t u, Function.Injective
        (Resolution.incIdx (D := F.toFlowCategoryDiagram) (full := Atl.toCornerAtlas) e t u) :=
      fun t u => (hrestr t u).1
    intro g h t φ₁ hφ₁ φ₂ hφ₂ φ₃ hφ₃ n₁ n₂ n₃
    unfold relActOf
    have ht : F.gen.triple (g * h) t = F.gen.triple g (F.gen.triple h t) := F.gen.triple_mul g h t
    have hkey : ∀ (t₃ : FlowTriple P) (ht₃ : F.gen.triple (g * h) t = t₃)
        (f₃ : F.X.Strata t → F.X.Strata t₃) (hf₃ : StrictMono f₃)
        (hfeq : ∀ s, HEq (f₃ s) (F.strataAct g (F.strataAct h s)))
        (u₃ : HA.DiagramHom (relDiag (coh t)) (comapDiagram f₃ hf₃ (relDiag (coh t₃))))
        (hu₃ : ∀ a b (hab : a ≤ b), HEq (u₃.app a b hab) (relActApp Atl data φ₃ a b hab)),
        HEq (HA.totalMap u₃ ≫ reindexTotal f₃ hf₃ (relDiag (coh t₃)))
          ((HA.totalMap (F := relDiag (coh t))
              (G := comapDiagram (F.strataAct h) (strataAct_strictMono Atl h t)
                (relDiag (coh (F.gen.triple h t))))
              { app := fun a b hab => relActApp Atl data φ₁ a b hab
                naturality := fun hab i l r => n₁ _ _ _ _ hab i l r } ≫
            reindexTotal (F.strataAct h) (strataAct_strictMono Atl h t)
              (relDiag (coh (F.gen.triple h t)))) ≫
          (HA.totalMap (F := relDiag (coh (F.gen.triple h t)))
              (G := comapDiagram (F.strataAct g) (strataAct_strictMono Atl g (F.gen.triple h t))
                (relDiag (coh (F.gen.triple g (F.gen.triple h t)))))
              { app := fun a b hab => relActApp Atl data φ₂ a b hab
                naturality := fun hab i l r => n₂ _ _ _ _ hab i l r } ≫
            reindexTotal (F.strataAct g) (strataAct_strictMono Atl g (F.gen.triple h t))
              (relDiag (coh (F.gen.triple g (F.gen.triple h t)))))) := by
      intro t₃ ht₃ f₃ hf₃ hfeq u₃ hu₃
      have hterm : ∀ a b (hab : a ≤ b),
          HEq (relActApp Atl data φ₃ a b hab)
            (relActApp Atl data φ₁ a b hab ≫
              relActApp Atl data φ₂ (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)) := by
        intro a b hab
        have hact : ∀ (t' : FlowTriple P) (ht' : t' = F.gen.triple g (F.gen.triple h t))
            (f' : F.X.Strata t → F.X.Strata t')
            (hf' : ∀ s, HEq (f' s) (F.strataAct g (F.strataAct h s)))
            (hmono : ∀ {x y : F.X.Strata t}, x ≤ y → f' x ≤ f' y)
            (ψ₃ : AtlasMap (closedA data t hab) (closedA data t' (hmono hab)))
            (hidx : ∀ x, HEq (Resolution.incIdx e t' (f' b) (ψ₃.idx x))
              (Resolution.incIdx e (F.gen.triple g (F.gen.triple h t))
                (F.strataAct g (F.strataAct h b))
                ((atlasMapComp (φ₁ a b hab) (φ₂ (F.strataAct h a) (F.strataAct h b)
                  (F.strataAct_mono h hab))).idx x)))
            (hgam : ∀ x gx, HEq (ψ₃.gam x gx) gx)
            (hobs : ∀ x vx, HEq (ψ₃.obs x vx) vx)
            (hch : ∀ I K hK y, HEq (hc t' (f' b) K (ψ₃.chart I K hK y).val)
              (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b) _
                (Atl.chartAct h t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val)))),
            HEq (shiftMap (virtualTransport ψ₃ R (data.units t b) (data.units t' (f' b))) (a.codim : ℤ) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) (relV data t' (hmono hab)))
                  (show a.codim = (f' a).codim by
                    subst ht'; rw [eq_of_heq (hf' a), codim_strataAct Atl, codim_strataAct Atl])))
              (relActApp Atl data φ₁ a b hab ≫
                relActApp Atl data φ₂ (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)) := by
          intro t' ht' f' hf' hmono ψ₃ hidx hgam hobs hch
          subst ht'
          have hf'_eq : f' = fun s => F.strataAct g (F.strataAct h s) :=
            funext fun s => eq_of_heq (hf' s)
          subst hf'_eq
          have hψ₃ : ψ₃ = atlasMapComp (φ₁ a b hab)
              (φ₂ (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)) := by
            refine atlasMap_ext ?_ ?_ ?_ ?_
            · intro x
              exact hinc_inj _ _ (eq_of_heq (hidx x))
            · intro x gx
              exact (hgam x gx).trans ((hφ₂.gam (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab) ((φ₁ a b hab).idx x) ((φ₁ a b hab).gam x gx)).trans (hφ₁.gam a b hab x gx)).symm
            · intro x vx
              exact (hobs x vx).trans ((hφ₂.obs (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab) ((φ₁ a b hab).idx x) ((φ₁ a b hab).obs x vx)).trans (hφ₁.obs a b hab x vx)).symm
            · intro I K hK hK' y
              refine Subtype.ext ?_
              apply (hc _ _ K).injective
              set I₁ := I.map (φ₁ a b hab).idx.toEmbedding
              set y₁ := (φ₁ a b hab).chart I I₁ ((φ₁ a b hab).mem_image I) y
              have hK₁ : ∀ b₁, b₁ ∈ I₁ ↔ (φ₂ _ _ (F.strataAct_mono h hab)).idx b₁ ∈ K := by
                intro b₁
                obtain ⟨x, rfl⟩ := (φ₁ a b hab).idx.surjective b₁
                rw [← (φ₁ a b hab).mem_image I x]
                exact hK' x
              have h1 := hch I K hK y
              have h2 := hφ₂.chart (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)
                I₁ K hK₁ y₁
              have h3 := hφ₁.chart a b hab I I₁ ((φ₁ a b hab).mem_image I) y
              have hI₁ : I₁.image (Resolution.incIdx e (F.gen.triple h t) (F.strataAct h b)) =
                  (I.image (Resolution.incIdx e t b)).image (Atl.lift h t b) := by
                ext z
                simp only [I₁, Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
                constructor
                · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                  exact ⟨Resolution.incIdx e t b x, ⟨x, hxI, rfl⟩, (hφ₁.idx a b hab x).symm⟩
                · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                  exact ⟨(φ₁ a b hab).idx x, ⟨x, hxI, rfl⟩, hφ₁.idx a b hab x⟩
              have h23 : HEq (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b)
                    (I₁.image (Resolution.incIdx e (F.gen.triple h t) (F.strataAct h b)))
                    (hc (F.gen.triple h t) (F.strataAct h b) I₁ y₁.val))
                  (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b)
                    ((I.image (Resolution.incIdx e t b)).image (Atl.lift h t b))
                    (Atl.chartAct h t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val))) := by
                have key : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index
                      (F.gen.triple h t) (F.strataAct h b))}
                    (hJ : J₁ = J₂) (w₁ : (Atl.atlas _ _).atlas.charts.space J₁)
                    (w₂ : (Atl.atlas _ _).atlas.charts.space J₂),
                    HEq w₁ w₂ →
                    HEq (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b) J₁ w₁)
                      (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b) J₂ w₂) := by
                  intro J₁ J₂ hJ w₁ w₂ hw
                  subst hJ
                  cases eq_of_heq hw
                  rfl
                exact key hI₁ _ _ h3
              exact eq_of_heq (h1.trans (h23.symm.trans h2.symm))
          subst hψ₃
          refine heq_of_eq ?_
          unfold relActApp
          rw [← virtualTransport_comp (φ₁ a b hab) (φ₂ _ _ _)
            (data.units t b) (data.units _ _) (data.units _ _), shiftMap_comp]
          have hc1 : (F.strataAct h a).codim = a.codim := codim_strataAct Atl h t a
          have hc2 : (F.strataAct g (F.strataAct h a)).codim = (F.strataAct h a).codim :=
            codim_strataAct Atl g (F.gen.triple h t) (F.strataAct h a)
          have key : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ = a.codim) (hk₂ : k₂ = k₁),
              (shiftMap (virtualTransport (φ₁ a b hab) R (data.units t b)
                  (data.units (F.gen.triple h t) (F.strataAct h b))) (a.codim : ℤ) ≫
                shiftMap (virtualTransport (φ₂ (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)) R
                  (data.units (F.gen.triple h t) (F.strataAct h b))
                  (data.units (F.gen.triple g (F.gen.triple h t)) (F.strataAct g (F.strataAct h b)))) (a.codim : ℤ)) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                  (relV data (F.gen.triple g (F.gen.triple h t)) (F.strataAct_mono g (F.strataAct_mono h hab)))) (hk₂.trans hk₁).symm) =
              (shiftMap (virtualTransport (φ₁ a b hab) R (data.units t b)
                  (data.units (F.gen.triple h t) (F.strataAct h b))) (a.codim : ℤ) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                  (relV data (F.gen.triple h t) (F.strataAct_mono h hab))) hk₁.symm)) ≫
                shiftMap (virtualTransport (φ₂ (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)) R
                  (data.units (F.gen.triple h t) (F.strataAct h b))
                  (data.units (F.gen.triple g (F.gen.triple h t)) (F.strataAct g (F.strataAct h b)))) (k₁ : ℤ) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                  (relV data (F.gen.triple g (F.gen.triple h t)) (F.strataAct_mono g (F.strataAct_mono h hab)))) hk₂.symm) := by
            intro k₁ k₂ hk₁ hk₂
            subst hk₁ hk₂
            simp
          exact key (F.strataAct h a).codim (F.strataAct g (F.strataAct h a)).codim hc1 hc2
        have hidx3 : ∀ x, HEq (Resolution.incIdx e (F.gen.triple (g * h) t) (F.strataAct (g * h) b)
              ((φ₃ a b hab).idx x))
            (Resolution.incIdx e (F.gen.triple g (F.gen.triple h t))
              (F.strataAct g (F.strataAct h b))
              ((atlasMapComp (φ₁ a b hab) (φ₂ (F.strataAct h a) (F.strataAct h b)
                (F.strataAct_mono h hab))).idx x)) := by
          intro x
          have h1 := hφ₃.idx a b hab x
          have h2 := lift_mul Atl g h t b (Resolution.incIdx e t b x)
          have h3 := hφ₁.idx a b hab x
          have h4 := hφ₂.idx (F.strataAct h a) (F.strataAct h b) (F.strataAct_mono h hab)
            ((φ₁ a b hab).idx x)
          refine (heq_of_eq h1).trans (h2.trans ?_)
          rw [← h3, ← h4]
          rfl
        have hch3 : ∀ I K hK y,
            HEq (hc (F.gen.triple (g * h) t) (F.strataAct (g * h) b) K ((φ₃ a b hab).chart I K hK y).val)
              (Atl.chartAct g (F.gen.triple h t) (F.strataAct h b) _
                (Atl.chartAct h t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val))) :=
          fun I K hK y => (hφ₃.chart a b hab I K hK y).trans
            (Atl.chartAct_mul g h t b (I.image (Resolution.incIdx e t b)) (hc t b I y.val))
        exact hact (F.gen.triple (g * h) t) ht (F.strataAct (g * h))
          (fun s => (heq_of_eq (F.strataAct_mul g h s)).trans (cast_heq _ _)) (fun h' => F.strataAct_mono (g * h) h')
          (φ₃ a b hab) hidx3 (hφ₃.gam a b hab) (hφ₃.obs a b hab) hch3
      have ht_eq : t₃ = F.gen.triple g (F.gen.triple h t) := ht₃.symm.trans ht
      subst ht_eq
      exact heq_of_eq (totalMap_reindex_comp_heq
        (F.strataAct h) (strataAct_strictMono Atl h t)
        (F.strataAct g) (strataAct_strictMono Atl g (F.gen.triple h t))
        f₃ hf₃ (fun s => eq_of_heq (hfeq s))
        (relDiag (coh t)) (relDiag (coh (F.gen.triple h t)))
        (relDiag (coh (F.gen.triple g (F.gen.triple h t))))
        _ _ u₃ (fun a b hab => (hu₃ a b hab).trans (hterm a b hab)))
    exact hkey (F.gen.triple (g * h) t) rfl (F.strataAct (g * h))
      (strataAct_strictMono Atl (g * h) t) (fun s => (heq_of_eq (F.strataAct_mul g h s)).trans (cast_heq _ _)) _ (fun _ _ _ => HEq.rfl)
/-! ### Part 4: Face compatibility (`facePush`) -/

private theorem actRel_face_term
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_face : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
    (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (hd : d'.k.val = d.k.val)
    (φT : ResolutionPinning.ChartActFamily data g T)
    (hφT : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
    (φU : ResolutionPinning.ChartActFamily data g U)
    (hφU : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
    (a b : F.X.Strata U) (hab : a ≤ b) :
    HEq (faceComp data d hab ≫
          shiftMap (relActApp Atl data φT (faceStratum F.X d a) (faceStratum F.X d b)
            (faceStratum_mono F.X d hab)) (-1))
      (relActApp Atl data φU a b hab ≫
        faceComp data d' (F.strataAct_mono g hab)) := by
      have hinc_inj : ∀ t u, Function.Injective
          (Resolution.incIdx (D := F.toFlowCategoryDiagram) (full := Atl.toCornerAtlas) e t u) :=
        fun t u => (hrestr t u).1
      have hseed_act := @actRel_seedAct Z P H _ F Atl B subB _ e hc R _ data h_seed
      have hinc_face := @actRel_incFace Z P H _ F Atl B subB e
      have hfs : ∀ s : F.X.Strata U,
          F.strataAct g (faceStratum F.X d s) = faceStratum F.X d' (F.strataAct g s) :=
        fun s => strataAct_faceStratum Atl g d d' hd s
      -- First prove `faceVirtual` commutes with `virtualTransport` (HEq across `hfs`)
      have hvirt : ∀ (s₁ s₂ : F.X.Strata (F.gen.triple g T))
          (hs₁ : s₁ = faceStratum F.X d' (F.strataAct g a))
          (hs₂ : s₂ = faceStratum F.X d' (F.strataAct g b))
          (h₁₂ : s₁ ≤ s₂)
          (ψT : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h₁₂))
          (hψT : HEq ψT (φT (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab))),
          HEq (faceVirtual data d hab ≫
                virtualTransport ψT R (data.units T (faceStratum F.X d b))
                  (data.units (F.gen.triple g T) s₂))
            (virtualTransport (φU a b hab) R (data.units U b)
                (data.units (F.gen.triple g U) (F.strataAct g b)) ≫
              faceVirtual data d' (F.strataAct_mono g hab)) := by
        intro s₁ s₂ hs₁ hs₂ h₁₂ ψT hψT
        subst hs₁ hs₂
        have hψT_idx : ∀ x, Resolution.incIdx e (F.gen.triple g T)
              (faceStratum F.X d' (F.strataAct g b)) (ψT.idx x) =
            cast (congrArg (fun s => cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g T) s)
              (hfs b)) (Atl.lift g T (faceStratum F.X d b) (Resolution.incIdx e T (faceStratum F.X d b) x)) := by
          intro x
          have h1 := hφT.idx (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab) x
          have key : ∀ {u₁ u₂ : F.X.Strata (F.gen.triple g T)} (hu : u₁ = u₂)
              {v₁ v₂ : F.X.Strata (F.gen.triple g T)} (hv : v₁ = v₂)
              (h12 : u₁ ≤ v₁) (h12' : u₂ ≤ v₂)
              (m₁ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12))
              (m₂ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12')),
              HEq m₁ m₂ → HEq (Resolution.incIdx e _ v₁ (m₁.idx x)) (Resolution.incIdx e _ v₂ (m₂.idx x)) := by
            intro u₁ u₂ hu v₁ v₂ hv h12 h12' m₁ m₂ hm
            subst hu hv
            cases eq_of_heq hm
            rfl
          exact eq_of_heq ((key (hfs a).symm (hfs b).symm _ _ ψT _ hψT).trans
            ((heq_of_eq h1).trans (cast_heq _ _).symm))
        have hψT_gam : ∀ x gx, HEq (ψT.gam x gx) gx := by
          intro x gx
          have h1 := hφT.gam (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab) x gx
          have key : ∀ {u₁ u₂ : F.X.Strata (F.gen.triple g T)} (hu : u₁ = u₂)
              {v₁ v₂ : F.X.Strata (F.gen.triple g T)} (hv : v₁ = v₂)
              (h12 : u₁ ≤ v₁) (h12' : u₂ ≤ v₂)
              (m₁ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12))
              (m₂ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12')),
              HEq m₁ m₂ → HEq (m₁.gam x gx) (m₂.gam x gx) := by
            intro u₁ u₂ hu v₁ v₂ hv h12 h12' m₁ m₂ hm
            subst hu hv; cases eq_of_heq hm; rfl
          exact (key (hfs a).symm (hfs b).symm _ _ ψT _ hψT).trans h1
        have hψT_obs : ∀ x vx, HEq (ψT.obs x vx) vx := by
          intro x vx
          have h1 := hφT.obs (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab) x vx
          have key : ∀ {u₁ u₂ : F.X.Strata (F.gen.triple g T)} (hu : u₁ = u₂)
              {v₁ v₂ : F.X.Strata (F.gen.triple g T)} (hv : v₁ = v₂)
              (h12 : u₁ ≤ v₁) (h12' : u₂ ≤ v₂)
              (m₁ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12))
              (m₂ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12')),
              HEq m₁ m₂ → HEq (m₁.obs x vx) (m₂.obs x vx) := by
            intro u₁ u₂ hu v₁ v₂ hv h12 h12' m₁ m₂ hm
            subst hu hv; cases eq_of_heq hm; rfl
          exact (key (hfs a).symm (hfs b).symm _ _ ψT _ hψT).trans h1
        have hψT_chart : ∀ I K hK y,
            HEq (hc (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)) K (ψT.chart I K hK y).val)
              (Atl.chartAct g T (faceStratum F.X d b)
                (I.image (Resolution.incIdx e T (faceStratum F.X d b)))
                (hc T (faceStratum F.X d b) I y.val)) := by
          intro I K hK y
          have key : ∀ {u₁ : F.X.Strata (F.gen.triple g T)}
              (hu : u₁ = F.strataAct g (faceStratum F.X d a))
              {v₁ : F.X.Strata (F.gen.triple g T)}
              (hv : v₁ = F.strataAct g (faceStratum F.X d b))
              (h12 : u₁ ≤ v₁)
              (m₁ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12)),
              HEq m₁ (φT (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab)) →
              ∀ (K₁ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g T) v₁))
                (hK₁ : ∀ x, x ∈ I ↔ m₁.idx x ∈ K₁),
                HEq (hc (F.gen.triple g T) v₁ K₁ (m₁.chart I K₁ hK₁ y).val)
                  (Atl.chartAct g T (faceStratum F.X d b)
                    (I.image (Resolution.incIdx e T (faceStratum F.X d b)))
                    (hc T (faceStratum F.X d b) I y.val)) := by
            intro u₁ hu v₁ hv h12 m₁ hm K₁ hK₁
            subst hu hv
            cases eq_of_heq hm
            exact hφT.chart (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab)
              I K₁ hK₁ y
          exact key (hfs a).symm (hfs b).symm _ ψT hψT K hK
        have hidx_f : ∀ x : cornerIndex F.toFlowCategoryDiagram subB.index U b,
            ψT.idx (faceIdx subB.index d b x) =
              faceIdx subB.index d' (F.strataAct g b) ((φU a b hab).idx x) := by
          intro x
          apply hinc_inj
          rw [hψT_idx (faceIdx subB.index d b x), hinc_face, hinc_face, hφU.idx a b hab x]
          exact eq_of_heq ((cast_heq _ _).trans (lift_faceIdx Atl g d d' hd b (Resolution.incIdx e U b x)))
        have hSS' : ∀ y : cornerIndex F.toFlowCategoryDiagram subB.index T (faceStratum F.X d b),
            y ∈ Set.range (faceIdx subB.index d b) ↔
              ψT.idx y ∈ Set.range (faceIdx subB.index d' (F.strataAct g b)) := by
          intro y
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨(φU a b hab).idx x, (hidx_f x).symm⟩
          · rintro ⟨x', hx'⟩
            obtain ⟨x, rfl⟩ := (φU a b hab).idx.surjective x'
            refine ⟨x, ψT.idx.injective ?_⟩
            exact (hidx_f x).trans hx'
        have hcomm : atlasMapComp (faceRestrMap data d hab)
              (atlasMapRestrict ψT (Set.range (faceIdx subB.index d b))
                (Set.range (faceIdx subB.index d' (F.strataAct g b)))
                (data.faceValid d a b hab)
                (data.faceValid d' (F.strataAct g a) (F.strataAct g b) (F.strataAct_mono g hab))
                hSS') =
            atlasMapComp (φU a b hab) (faceRestrMap data d' (F.strataAct_mono g hab)) := by
          refine atlasMap_ext ?_ ?_ ?_ ?_
          · intro x; exact Subtype.ext (hidx_f x)
          · intro x gx
            exact (hψT_gam (faceIdx subB.index d b x) ((faceRestrMap data d hab).gam x gx)).trans
              ((faceRestrMap_gam_heq data d hab x gx).trans
                ((hφU.gam a b hab x gx).symm.trans
                  (faceRestrMap_gam_heq data d' (F.strataAct_mono g hab)
                    ((φU a b hab).idx x) ((φU a b hab).gam x gx)).symm))
          · intro x vx
            exact (hψT_obs (faceIdx subB.index d b x) ((faceRestrMap data d hab).obs x vx)).trans
              ((faceRestrMap_obs_heq data d hab x vx).trans
                ((hφU.obs a b hab x vx).symm.trans
                  (faceRestrMap_obs_heq data d' (F.strataAct_mono g hab)
                    ((φU a b hab).idx x) ((φU a b hab).obs x vx)).symm))
          · intro I K hK hK_rhs y
            refine Subtype.ext ?_
            apply (hc (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b))
              (GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) K)).injective
            have hK' : ∀ z, z ∈ GA.upSet (Set.range (faceIdx subB.index d b))
                  (I.map (faceRestrMap data d hab).idx.toEmbedding) ↔
                ψT.idx z ∈ GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) K := by
              intro z
              rw [GA.mem_upSet, GA.mem_upSet]
              constructor
              · rintro ⟨hz, hzI⟩
                rw [Finset.mem_map] at hzI
                obtain ⟨x, hxI, hx_eq⟩ := hzI
                refine ⟨(hSS' z).1 hz, ?_⟩
                have hmem := (hK x).1 hxI
                convert hmem using 1
                apply Subtype.ext
                exact congrArg ψT.idx (congrArg Subtype.val hx_eq).symm
              · rintro ⟨hz', hmem⟩
                have hz : z ∈ Set.range (faceIdx subB.index d b) := (hSS' z).2 hz'
                obtain ⟨x, hx⟩ := (atlasMapComp (faceRestrMap data d hab)
                    (atlasMapRestrict ψT _ _
                      (data.faceValid d a b hab)
                      (data.faceValid d' (F.strataAct g a) (F.strataAct g b) (F.strataAct_mono g hab))
                      hSS')).idx.surjective ⟨ψT.idx z, hz'⟩
                have hxI : x ∈ I := (hK x).2 (hx.symm ▸ hmem)
                have hz_eq : ((faceRestrMap data d hab).idx x) = ⟨z, hz⟩ :=
                  Subtype.ext (ψT.idx.injective (congrArg Subtype.val hx))
                exact ⟨hz, Finset.mem_map.2 ⟨x, hxI, hz_eq⟩⟩
            have h1 := hψT_chart _
              (GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) K) hK'
              ((faceRestrMap data d hab).chart I (I.map (faceRestrMap data d hab).idx.toEmbedding)
                ((faceRestrMap data d hab).mem_image I) y)
            have hJeq_f : GA.upSet (Set.range (faceIdx subB.index d b))
                  (I.map (faceRestrMap data d hab).idx.toEmbedding) =
                I.image (faceIdx subB.index d b) :=
              upSet_map_restrict (faceIdx subB.index d b) (faceRestrMap data d hab).idx
                (fun _ => rfl) I
            have h2 : HEq (hc T (faceStratum F.X d b) _
                ((faceRestrMap data d hab).chart I (I.map (faceRestrMap data d hab).idx.toEmbedding)
                  ((faceRestrMap data d hab).mem_image I) y).val)
                (Atl.identification.face d b _ (hc U b I y.val)) := by
              have hrm : HEq ((faceRestrMap data d hab).chart I
                  (I.map (faceRestrMap data d hab).idx.toEmbedding)
                  ((faceRestrMap data d hab).mem_image I) y).val
                  (data.ident.face d b I y.val) :=
                spaceCast_heq (subB.atlas T (faceStratum F.X d b)).atlas.charts _ _
              have hcc : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index T
                    (faceStratum F.X d b))}
                  (hJ : J₁ = J₂) (w₁ : (subB.atlas _ _).atlas.charts.space J₁)
                  (w₂ : (subB.atlas _ _).atlas.charts.space J₂),
                  HEq w₁ w₂ → HEq (hc _ _ J₁ w₁) (hc _ _ J₂ w₂) := by
                intro J₁ J₂ hJ w₁ w₂ hw
                subst hJ; cases eq_of_heq hw; rfl
              exact (hcc hJeq_f _ _ hrm).trans (h_face d b I y.val)
            have h12 : HEq (Atl.chartAct g T (faceStratum F.X d b) _
                (hc T (faceStratum F.X d b) _
                  ((faceRestrMap data d hab).chart I (I.map (faceRestrMap data d hab).idx.toEmbedding)
                    ((faceRestrMap data d hab).mem_image I) y).val))
                (Atl.chartAct g T (faceStratum F.X d b) _
                  (Atl.identification.face d b _ (hc U b I y.val))) := by
              have hJeq : (GA.upSet (Set.range (faceIdx subB.index d b))
                    (I.map (faceRestrMap data d hab).idx.toEmbedding)).image
                  (Resolution.incIdx e T (faceStratum F.X d b)) =
                  (I.image (Resolution.incIdx e U b)).image (faceIdx Atl.index d b) := by
                rw [hJeq_f, Finset.image_image, Finset.image_image]
                congr 1
                funext x
                exact hinc_face d b x
              have key : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index T
                    (faceStratum F.X d b))}
                  (hJ : J₁ = J₂) (w₁ : (Atl.atlas _ _).atlas.charts.space J₁)
                  (w₂ : (Atl.atlas _ _).atlas.charts.space J₂),
                  HEq w₁ w₂ → HEq (Atl.chartAct g T (faceStratum F.X d b) J₁ w₁)
                    (Atl.chartAct g T (faceStratum F.X d b) J₂ w₂) := by
                intro J₁ J₂ hJ w₁ w₂ hw
                subst hJ; cases eq_of_heq hw; rfl
              exact key hJeq _ _ h2
            have h3 := Atl.chartAct_face g T U d d' hd b (I.image (Resolution.incIdx e U b))
              (hc U b I y.val)
            -- RHS
            set I' := I.map (φU a b hab).idx.toEmbedding
            set y' := (φU a b hab).chart I I' ((φU a b hab).mem_image I) y
            have h4 : HEq (hc (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b))
                (GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) K)
                ((atlasMapComp (φU a b hab) (faceRestrMap data d' (F.strataAct_mono g hab))).chart
                  I K hK_rhs y).val)
                (Atl.identification.face d' (F.strataAct g b) _
                  (hc (F.gen.triple g U) (F.strataAct g b) I' y'.val)) := by
              have hrm' : HEq ((atlasMapComp (φU a b hab)
                  (faceRestrMap data d' (F.strataAct_mono g hab))).chart I K hK_rhs y).val
                  (data.ident.face d' (F.strataAct g b) I' y'.val) :=
                spaceCast_heq (subB.atlas (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b))).atlas.charts _ _
              have hJeq' : GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) K =
                  I'.image (faceIdx subB.index d' (F.strataAct g b)) :=
                upSet_eq_image_of_iff (φU a b hab).idx (faceIdx subB.index d' (F.strataAct g b))
                  (faceRestrMap data d' (F.strataAct_mono g hab)).idx (fun _ => rfl) I K hK_rhs
              have hcc : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index
                    (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)))}
                  (hJ : J₁ = J₂) (w₁ : (subB.atlas _ _).atlas.charts.space J₁)
                  (w₂ : (subB.atlas _ _).atlas.charts.space J₂),
                  HEq w₁ w₂ → HEq (hc _ _ J₁ w₁) (hc _ _ J₂ w₂) := by
                intro J₁ J₂ hJ w₁ w₂ hw
                subst hJ; cases eq_of_heq hw; rfl
              exact (hcc hJeq' _ _ hrm').trans (h_face d' (F.strataAct g b) I' y'.val)
            have h5 : HEq (Atl.identification.face d' (F.strataAct g b) _
                  (hc (F.gen.triple g U) (F.strataAct g b) I' y'.val))
                (Atl.identification.face d' (F.strataAct g b) _
                  (Atl.chartAct g U b (I.image (Resolution.incIdx e U b)) (hc U b I y.val))) := by
              have hJeq : I'.image (Resolution.incIdx e (F.gen.triple g U) (F.strataAct g b)) =
                  (I.image (Resolution.incIdx e U b)).image (Atl.lift g U b) := by
                ext z
                simp only [I', Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
                constructor
                · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                  exact ⟨Resolution.incIdx e U b x, ⟨x, hxI, rfl⟩, (hφU.idx a b hab x).symm⟩
                · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
                  exact ⟨(φU a b hab).idx x, ⟨x, hxI, rfl⟩, hφU.idx a b hab x⟩
              have key : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index
                    (F.gen.triple g U) (F.strataAct g b))}
                  (hJ : J₁ = J₂) (w₁ : (Atl.atlas _ _).atlas.charts.space J₁)
                  (w₂ : (Atl.atlas _ _).atlas.charts.space J₂),
                  HEq w₁ w₂ → HEq (Atl.identification.face d' (F.strataAct g b) J₁ w₁)
                    (Atl.identification.face d' (F.strataAct g b) J₂ w₂) := by
                intro J₁ J₂ hJ w₁ w₂ hw
                subst hJ; cases eq_of_heq hw; rfl
              exact key hJeq _ _ (hφU.chart a b hab I I' ((φU a b hab).mem_image I) y)
            exact eq_of_heq (h1.trans (h12.trans (h3.trans (h5.symm.trans h4.symm))))
        have hcyc : ((vectorTransport (atlasMapComplFinIso ψT
              (Set.range (faceIdx subB.index d b))
              (Set.range (faceIdx subB.index d' (F.strataAct g b))) hSS') R).f 0).hom
              (data.faceCycle d b).val =
            (data.faceCycle d' (F.strataAct g b)).val := by
          have hseed_ψT : ∀ x : cornerIndex F.toFlowCategoryDiagram subB.index T (faceStratum F.X d b),
              labelAt (subB.atlas (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b))).atlas.lab
                (ψT.idx x) = labelAt (subB.atlas T (faceStratum F.X d b)).atlas.lab x ∧
              HEq (data.seedAt (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)) (ψT.idx x))
                (data.seedAt T (faceStratum F.X d b) x) := by
            intro x
            have h1 := hseed_act hφT (faceStratum_mono F.X d hab) x
            have key : ∀ {u₁ u₂ : F.X.Strata (F.gen.triple g T)} (hu : u₁ = u₂)
                {v₁ v₂ : F.X.Strata (F.gen.triple g T)} (hv : v₁ = v₂)
                (h12 : u₁ ≤ v₁) (h12' : u₂ ≤ v₂)
                (m₁ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12))
                (m₂ : AtlasMap (closedA data T (faceStratum_mono F.X d hab)) (closedA data (F.gen.triple g T) h12')),
                HEq m₁ m₂ →
                labelAt (subB.atlas (F.gen.triple g T) v₁).atlas.lab (m₁.idx x) =
                  labelAt (subB.atlas (F.gen.triple g T) v₂).atlas.lab (m₂.idx x) ∧
                HEq (data.seedAt (F.gen.triple g T) v₁ (m₁.idx x))
                  (data.seedAt (F.gen.triple g T) v₂ (m₂.idx x)) := by
              intro u₁ u₂ hu v₁ v₂ hv h12 h12' m₁ m₂ hm
              subst hu hv; cases eq_of_heq hm; exact ⟨rfl, HEq.rfl⟩
            have h2 := key (hfs a).symm (hfs b).symm _ _ ψT _ hψT
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
          exact CycleProduct.cycleProd_vt R
            (subB.atlas T (faceStratum F.X d b)).atlas.lab (data.seedAt T (faceStratum F.X d b))
            (subB.atlas (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b))).atlas.lab
            (data.seedAt (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)))
            (Finset.univ \ GA.upSet (Set.range (faceIdx subB.index d b)) Finset.univ)
            (Finset.univ \ GA.upSet (Set.range (faceIdx subB.index d' (F.strataAct g b))) Finset.univ)
            (atlasMapComplFinIso ψT _ _ hSS')
            (fun x => (hseed_ψT x.1).1)
            (fun x v => hψT_obs x.1 v)
            (fun x => (hseed_ψT x.1).2)
        refine heq_of_eq ?_
        unfold faceVirtual
        change ((faceSignValue : ℤ) • faceComponent _ _ _ _ _ _ _ _ _ _) ≫ _ =
          _ ≫ ((faceSignValue : ℤ) • faceComponent _ _ _ _ _ _ _ _ _ _)
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        congr 1
        exact virtualTransport_faceComponent (R := R)
          (P := closedA data U hab)
          (Q := closedA data T (faceStratum_mono F.X d hab))
          (P' := closedA data (F.gen.triple g U) (F.strataAct_mono g hab))
          (Q' := closedA data (F.gen.triple g T) (faceStratum_mono F.X d' (F.strataAct_mono g hab)))
          (data.units U b) (data.units T (faceStratum F.X d b))
          (data.units (F.gen.triple g U) (F.strataAct g b))
          (data.units (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)))
          (Set.range (faceIdx subB.index d b))
          (Set.range (faceIdx subB.index d' (F.strataAct g b)))
          (data.faceValid d a b hab)
          (data.faceValid d' (F.strataAct g a) (F.strataAct g b) (F.strataAct_mono g hab))
          (fun x => data.units T (faceStratum F.X d b) x.val)
          (fun x => data.units (F.gen.triple g T) (faceStratum F.X d' (F.strataAct g b)) x.val)
          (faceRestrMap data d hab) (faceRestrMap data d' (F.strataAct_mono g hab))
          (φU a b hab) ψT hSS' hcomm
          (data.faceCycle d b).val (data.faceCycle d b).closed
          (data.faceCycle d' (F.strataAct g b)).val (data.faceCycle d' (F.strataAct g b)).closed
          hcyc
      have hv := hvirt (F.strataAct g (faceStratum F.X d a)) (F.strataAct g (faceStratum F.X d b))
        (hfs a) (hfs b) (F.strataAct_mono g (faceStratum_mono F.X d hab))
        (φT (faceStratum F.X d a) (faceStratum F.X d b) (faceStratum_mono F.X d hab)) HEq.rfl
      -- Lift `hv` through shifts (`faceComp` and `relActApp`)
      have hshift : ∀ (s₁ s₂ : F.X.Strata (F.gen.triple g T))
          (hs₁ : s₁ = faceStratum F.X d' (F.strataAct g a))
          (hs₂ : s₂ = faceStratum F.X d' (F.strataAct g b))
          (h₁₂ : s₁ ≤ s₂)
          (vT : relV data T (faceStratum_mono F.X d hab) ⟶ relV data (F.gen.triple g T) h₁₂)
          (hcT : s₁.codim = (faceStratum F.X d a).codim)
          (hcU : (F.strataAct g a).codim = a.codim),
          HEq (faceVirtual data d hab ≫ vT)
            (virtualTransport (φU a b hab) R (data.units U b)
                (data.units (F.gen.triple g U) (F.strataAct g b)) ≫
              faceVirtual data d' (F.strataAct_mono g hab)) →
          HEq (faceComp data d hab ≫
                shiftMap (shiftMap vT ((faceStratum F.X d a).codim : ℤ) ≫
                  eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) (relV data (F.gen.triple g T) h₁₂))
                    hcT.symm)) (-1))
            ((shiftMap (virtualTransport (φU a b hab) R (data.units U b)
                (data.units (F.gen.triple g U) (F.strataAct g b))) (a.codim : ℤ) ≫
              eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                (relV data (F.gen.triple g U) (F.strataAct_mono g hab))) hcU.symm)) ≫
              faceComp data d' (F.strataAct_mono g hab)) := by
        intro s₁ s₂ hs₁ hs₂ h₁₂ vT hcT hcU hv'
        subst hs₁ hs₂
        have hv_eq := eq_of_heq hv'
        refine heq_of_eq ?_
        unfold faceComp
        have hka : (F.strataAct g a).codim = a.codim := hcU
        have hks : (faceStratum F.X d' (F.strataAct g a)).codim = (faceStratum F.X d a).codim := hcT
        ext q : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have key : ∀ (ka ks : ℕ) (hka' : ka = a.codim) (hks' : ks = (faceStratum F.X d a).codim)
            (e1 : (a.codim : ℤ) = -1 + ((faceStratum F.X d a).codim : ℤ))
            (e2 : (ka : ℤ) = -1 + (ks : ℤ)),
            ((shiftMap (faceVirtual data d hab) (a.codim : ℤ) ≫
              shiftCast (-1) ((faceStratum F.X d a).codim : ℤ) (a.codim : ℤ) e1 _ ≫
              shiftMap (shiftMap vT ((faceStratum F.X d a).codim : ℤ) ≫
                eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) (relV data (F.gen.triple g T) h₁₂))
                  hks'.symm)) (-1)).f q).hom x =
            ((shiftMap (virtualTransport (φU a b hab) R (data.units U b)
                (data.units (F.gen.triple g U) (F.strataAct g b))) (a.codim : ℤ) ≫
              eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                (relV data (F.gen.triple g U) (F.strataAct_mono g hab))) hka'.symm) ≫
              shiftMap (faceVirtual data d' (F.strataAct_mono g hab)) (ka : ℤ) ≫
              shiftCast (-1) (ks : ℤ) (ka : ℤ) e2 _).f q).hom x := by
          intro ka ks hka' hks' e1 e2
          subst hka' hks'
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp, HomologicalComplex.comp_f,
            ModuleCat.hom_comp, LinearMap.comp_apply, shiftMap, shiftCast]
          have hxi := ConcreteCategory.congr_hom
            (HomologicalComplex.XIsoOfEq_hom_naturality vT
              (show q - (a.codim : ℤ) = q - -1 - ((faceStratum F.X d a).codim : ℤ) by omega))
            (((faceVirtual data d hab).f (q - (a.codim : ℤ))).hom x)
          refine hxi.symm.trans ?_
          exact congrArg ((relV data (F.gen.triple g T) h₁₂).XIsoOfEq _).hom.hom
            (ConcreteCategory.congr_hom (congrArg (fun m => m.f (q - (a.codim : ℤ))) hv_eq) x)
        have hres := key (F.strataAct g a).codim (faceStratum F.X d' (F.strataAct g a)).codim
          hka hks (by rw [codim_faceStratum]; push_cast; ring)
          (by rw [codim_faceStratum]; push_cast; ring)
        simpa only [Category.assoc] using hres
      exact hshift (F.strataAct g (faceStratum F.X d a)) (F.strataAct g (faceStratum F.X d b))
        (hfs a) (hfs b) (F.strataAct_mono g (faceStratum_mono F.X d hab)) _
        (codim_strataAct Atl g T (faceStratum F.X d a)) (codim_strataAct Atl g U a) hv

private theorem shiftMap_f_hom_apply {R : Type} [CommRing R] {A B : HA.ComplexOf R}
    (u : A ⟶ B) (k q : ℤ) (x : (shiftCx k A).X q) :
    ((shiftMap u k).f q).hom x = (u.f (q - k)).hom x := rfl

private theorem totalMap_f_hom_apply {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    {F G : HA.Diagram R S} (u : HA.DiagramHom F G) (q : ℤ) (x : HA.flagSum F q) :
    ((HA.totalMap u).f q).hom x = HA.flagSumMap u q x := rfl

private theorem reindexTotal_f_hom_apply {R : Type} [CommRing R]
    {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (f : S → T) (hf : StrictMono f) (G : HA.Diagram R T) (q : ℤ)
    (x : HA.flagSum (comapDiagram f hf G) q) :
    ((reindexTotal f hf G).f q).hom x = reindexSum f hf G q x := rfl

private theorem totalShift_f_hom_apply {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (k : ℤ) (G : HA.Diagram R S) (q : ℤ) (x : HA.flagSum (shiftDiagram k G) q) :
    ((totalShift k G).f q).hom x =
      flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' _ => HA.castX (G.obj a b h) (show m - k = m' by omega))
        q (q - k) (by omega) x := rfl

private theorem facePush_relAct_eq {R : Type} [CommRing R]
    {SU ST SU' ST' : Type} [PartialOrder SU] [Fintype SU] [PartialOrder ST] [Fintype ST]
    [PartialOrder SU'] [Fintype SU'] [PartialOrder ST'] [Fintype ST']
    (fU : SU → SU') (hfU : StrictMono fU)
    (fT : ST → ST') (hfT : StrictMono fT)
    (d : SU → ST) (hd : StrictMono d)
    (d' : SU' → ST') (hd' : StrictMono d')
    (hcomm : ∀ s, fT (d s) = d' (fU s))
    (RU : HA.Diagram R SU) (BT : HA.Diagram R ST) (RT : HA.Diagram R ST)
    (RU' : HA.Diagram R SU') (BT' : HA.Diagram R ST') (RT' : HA.Diagram R ST')
    (faceU : HA.DiagramHom RU (comapDiagram d hd (shiftDiagram (-1) BT)))
    (bdT : HA.DiagramHom BT RT)
    (actT : HA.DiagramHom RT (comapDiagram fT hfT RT'))
    (actU : HA.DiagramHom RU (comapDiagram fU hfU RU'))
    (faceU' : HA.DiagramHom RU' (comapDiagram d' hd' (shiftDiagram (-1) BT')))
    (bdT' : HA.DiagramHom BT' RT')
    (hpt : ∀ (q : ℤ) (π : ℕ) (σ : HA.BarFlag SU π) (x : (HA.flagValue RU σ).X (q + (π : ℤ))),
      HEq (((actT.app (d (σ 0)) (d (σ (Fin.last π))) (hd.monotone (σ.monotone (Fin.zero_le _)))).f
              ((q - -1) + (π : ℤ))).hom
            (((bdT.app (d (σ 0)) (d (σ (Fin.last π))) (hd.monotone (σ.monotone (Fin.zero_le _)))).f
              ((q - -1) + (π : ℤ))).hom
              (HA.castX (BT.obj (d (σ 0)) (d (σ (Fin.last π))) (hd.monotone (σ.monotone (Fin.zero_le _))))
                (show (q + (π : ℤ)) - -1 = (q - -1) + (π : ℤ) by omega)
                (((faceU.app (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))).f (q + (π : ℤ))).hom x))))
          (((bdT'.app (d' (fU (σ 0))) (d' (fU (σ (Fin.last π))))
              (hd'.monotone (hfU.monotone (σ.monotone (Fin.zero_le _))))).f ((q - -1) + (π : ℤ))).hom
            (HA.castX (BT'.obj (d' (fU (σ 0))) (d' (fU (σ (Fin.last π))))
              (hd'.monotone (hfU.monotone (σ.monotone (Fin.zero_le _)))))
              (show (q + (π : ℤ)) - -1 = (q - -1) + (π : ℤ) by omega)
              (((faceU'.app (fU (σ 0)) (fU (σ (Fin.last π)))
                (hfU.monotone (σ.monotone (Fin.zero_le _)))).f (q + (π : ℤ))).hom
                (((actU.app (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))).f (q + (π : ℤ))).hom x))))) :
    ((HA.totalMap faceU ≫ reindexTotal d hd (shiftDiagram (-1) BT) ≫ totalShift (-1) BT) ≫
      shiftMap (HA.totalMap bdT) (-1)) ≫
      shiftMap (HA.totalMap actT ≫ reindexTotal fT hfT RT') (-1) =
    (HA.totalMap actU ≫ reindexTotal fU hfU RU') ≫
      ((HA.totalMap faceU' ≫ reindexTotal d' hd' (shiftDiagram (-1) BT') ≫ totalShift (-1) BT') ≫
        shiftMap (HA.totalMap bdT') (-1)) := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine flagSum_linearMap_ext fun π σ x => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftMap_f_hom_apply, totalMap_f_hom_apply,
    reindexTotal_f_hom_apply, totalShift_f_hom_apply]
  have hL :
      ((HA.totalMap faceU).f q).hom (HA.flagSumIn RU π q (HA.flagIn RU π (q + (π : ℤ)) σ x)) =
      HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ
        (((faceU.app (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))).f (q + (π : ℤ))).hom x)) := by
    change HA.flagSumMap faceU q _ = _
    rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  have hR :
      ((HA.totalMap actU).f q).hom (HA.flagSumIn RU π q (HA.flagIn RU π (q + (π : ℤ)) σ x)) =
      HA.flagSumIn _ π q (HA.flagIn _ π (q + (π : ℤ)) σ
        (((actU.app (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))).f (q + (π : ℤ))).hom x)) := by
    change HA.flagSumMap actU q _ = _
    rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  refine (congrArg (fun z =>
    reindexSum fT hfT RT' (q - -1)
      (HA.flagSumMap actT (q - -1)
        (HA.flagSumMap bdT (q - -1)
          (flagShift (shiftDiagram (-1) BT) BT (-(-1)) _ q (q - -1) (by omega)
            (reindexSum d hd (shiftDiagram (-1) BT) q z))))) hL).trans ?_
  refine Eq.trans ?_ (congrArg (fun z =>
    HA.flagSumMap bdT' (q - -1)
      (flagShift (shiftDiagram (-1) BT') BT' (-(-1)) _ q (q - -1) (by omega)
        (reindexSum d' hd' (shiftDiagram (-1) BT') q
          (HA.flagSumMap faceU' q
            (reindexSum fU hfU RU' q z))))) hR.symm)
  dsimp only
  rw [reindexSum_in, reindexColumn_in,
    flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in, HA.flagSumMap_in, HA.flagColumnMap_in,
    reindexSum_in, reindexColumn_in]
  rw [reindexSum_in, reindexColumn_in,
    HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in,
    flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
  have hflag : pushFlag fT hfT (pushFlag d hd σ) = pushFlag d' hd' (pushFlag fU hfU σ) := by
    ext i
    exact hcomm (σ i)
  have hkey : ∀ (τ₁ τ₂ : HA.BarFlag ST' π) (hτ : τ₁ = τ₂)
      (w₁ : (HA.flagValue RT' τ₁).X ((q - -1) + (π : ℤ)))
      (w₂ : (HA.flagValue RT' τ₂).X ((q - -1) + (π : ℤ))),
      HEq w₁ w₂ →
      HA.flagSumIn RT' π (q - -1) (HA.flagIn RT' π ((q - -1) + (π : ℤ)) τ₁ w₁) =
      HA.flagSumIn RT' π (q - -1) (HA.flagIn RT' π ((q - -1) + (π : ℤ)) τ₂ w₂) := by
    intro τ₁ τ₂ hτ w₁ w₂ hw
    subst hτ
    cases eq_of_heq hw
    rfl
  exact hkey _ _ hflag _ _ (hpt q π σ x)

private theorem faceHom_app_eq
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {D : FlowCategoryDiagram Z P} {A : CornerAtlas D} [∀ t, Finite (A.index t)]
    {R : Type} [CommRing R] {data : AugmentationData A R}
    {T U : FlowTriple P} {d : FaceDatum T U}
    (f : FaceCoherent data d) (cohU : Coherent data U) (cohT : Coherent data T)
    (a b : D.X.Strata U) (hab : a ≤ b) :
    ((faceHom f cohU cohT).app a b hab :
        relTerm data U hab ⟶ shiftCx (-1) (bdTerm data T (faceStratum_mono D.X d hab))) =
      faceComp data d hab ≫ eqToHom (congrArg (shiftCx (-1))
        (bdTerm_of_not data T (faceStratum_mono D.X d hab) (not_isTopPair_face d a b)).symm) := rfl

private theorem comp_f_hom_apply' {R : Type} [CommRing R] {A B C : HA.ComplexOf R}
    (u : A ⟶ B) (v : B ⟶ C) (m : ℤ) (x : A.X m) :
    ((u ≫ v).f m).hom x = (v.f m).hom ((u.f m).hom x) := rfl

private theorem actRel_face
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_face : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) :
    ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (_ : d'.k.val = d.k.val)
      (f : AugmentedFlow.FaceCoherent data d) (f' : AugmentedFlow.FaceCoherent data d')
      (φT : ResolutionPinning.ChartActFamily data g T)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
      (φU : ResolutionPinning.ChartActFamily data g U)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
      (nT : ResolutionPinning.RelActNatural Atl data φT)
      (nU : ResolutionPinning.RelActNatural Atl data φU),
      AugmentedFlow.facePush f (coh U) (coh T) ≫
          AugmentedFlow.shiftMap (ResolutionPinning.relActOf Atl data coh φT nT) (-1) =
        ResolutionPinning.relActOf Atl data coh φU nU ≫
          AugmentedFlow.facePush f' (coh (F.gen.triple g U)) (coh (F.gen.triple g T)) := by
    intro g T U d d' hd f f' φT hφT φU hφU nT nU
    have hfs : ∀ s : F.X.Strata U,
        F.strataAct g (faceStratum F.X d s) = faceStratum F.X d' (F.strataAct g s) :=
      fun s => strataAct_faceStratum Atl g d d' hd s
    have hterm : ∀ (a b : F.X.Strata U) (hab : a ≤ b),
        HEq (faceComp data d hab ≫
              shiftMap (relActApp Atl data φT (faceStratum F.X d a) (faceStratum F.X d b)
                (faceStratum_mono F.X d hab)) (-1))
          (relActApp Atl data φU a b hab ≫
            faceComp data d' (F.strataAct_mono g hab)) :=
      fun a b hab => actRel_face_term Atl B subB e hc hrestr data h_face h_seed
        g T U d d' hd φT hφT φU hφU a b hab
    -- Now conclude the global `facePush` identity via `facePush_relAct_eq`
    dsimp only [AugmentedFlow.facePush, AugmentedFlow.faceMap, AugmentedFlow.augArrow,
      ResolutionPinning.relActOf, AugmentedFlow.augRel, AugmentedFlow.augBd]
    refine facePush_relAct_eq (F.strataAct g) (strataAct_strictMono Atl g U)
      (F.strataAct g) (strataAct_strictMono Atl g T)
      (faceStratum F.X d) (faceStratum_strictMono d)
      (faceStratum F.X d') (faceStratum_strictMono d')
      hfs (relDiag (coh U)) (bdDiag (coh T)) (relDiag (coh T))
      (relDiag (coh (F.gen.triple g U))) (bdDiag (coh (F.gen.triple g T)))
      (relDiag (coh (F.gen.triple g T)))
      (faceHom f (coh U) (coh T)) (bdArrow (coh T))
      { app := fun a b h => relActApp Atl data φT a b h, naturality := fun h i l r => nT _ _ _ _ h i l r }
      { app := fun a b h => relActApp Atl data φU a b h, naturality := fun h i l r => nU _ _ _ _ h i l r }
      (faceHom f' (coh (F.gen.triple g U)) (coh (F.gen.triple g T)))
      (bdArrow (coh (F.gen.triple g T)))
      fun q π σ x => ?_
    dsimp only [bdDiag, relDiag, comapDiagram]
    have hpt_ab : ∀ (a b : F.X.Strata U) (hab : a ≤ b) (y : (relTerm data U hab).X (q + ↑π)),
        HEq
          (((relActApp Atl data φT (faceStratum F.X d a) (faceStratum F.X d b)
              (faceStratum_mono F.X d hab)).f (q - -1 + ↑π)).hom
            ((((bdArrow (coh T)).app (faceStratum F.X d a) (faceStratum F.X d b)
                (faceStratum_mono F.X d hab)).f (q - -1 + ↑π)).hom
              ((HA.castX (bdTerm data T (faceStratum_mono F.X d hab))
                  (show (q + ↑π) - -1 = (q - -1) + ↑π by omega))
                ((((faceHom f (coh U) (coh T)).app a b hab).f (q + ↑π)).hom y))))
          ((((bdArrow (coh (F.gen.triple g T))).app
                (faceStratum F.X d' (F.strataAct g a))
                (faceStratum F.X d' (F.strataAct g b))
                (faceStratum_mono F.X d' (F.strataAct_mono g hab))).f
              (q - -1 + ↑π)).hom
            ((HA.castX (bdTerm data (F.gen.triple g T)
                  (faceStratum_mono F.X d' (F.strataAct_mono g hab)))
                (show (q + ↑π) - -1 = (q - -1) + ↑π by omega))
              ((((faceHom f' (coh (F.gen.triple g U)) (coh (F.gen.triple g T))).app
                  (F.strataAct g a) (F.strataAct g b)
                  (F.strataAct_mono g hab)).f (q + ↑π)).hom
                (((relActApp Atl data φU a b hab).f (q + ↑π)).hom y)))) := by
      intro a b hab y
      have hbdL : ((bdArrow (coh T)).app (faceStratum F.X d a) (faceStratum F.X d b)
          (faceStratum_mono F.X d hab) :
            bdTerm data T (faceStratum_mono F.X d hab) ⟶
              relTerm data T (faceStratum_mono F.X d hab)) =
        eqToHom (bdTerm_of_not data T (faceStratum_mono F.X d hab) (not_isTopPair_face d a b)) := by
        change bdArrowApp data T (faceStratum_mono F.X d hab) = _
        rw [bdArrowApp, dif_neg (not_isTopPair_face d a b)]
      have hbdR : ((bdArrow (coh (F.gen.triple g T))).app
          (faceStratum F.X d' (F.strataAct g a)) (faceStratum F.X d' (F.strataAct g b))
          (faceStratum_mono F.X d' (F.strataAct_mono g hab)) :
            bdTerm data (F.gen.triple g T) (faceStratum_mono F.X d' (F.strataAct_mono g hab)) ⟶
              relTerm data (F.gen.triple g T) (faceStratum_mono F.X d' (F.strataAct_mono g hab))) =
        eqToHom (bdTerm_of_not data (F.gen.triple g T)
          (faceStratum_mono F.X d' (F.strataAct_mono g hab))
          (not_isTopPair_face d' (F.strataAct g a) (F.strataAct g b))) := by
        change bdArrowApp data (F.gen.triple g T) _ = _
        rw [bdArrowApp, dif_neg (not_isTopPair_face d' (F.strataAct g a) (F.strataAct g b))]
      have hcancel : ∀ {C D : HA.ComplexOf R} (hCD : C = D) (hDC : shiftCx (-1) D = shiftCx (-1) C)
          (m m' : ℤ) (hm : m - -1 = m') (z : (shiftCx (-1) D).X m),
          ((eqToHom hCD).f m').hom (HA.castX C hm (((eqToHom hDC).f m).hom z)) =
            HA.castX D hm z := by
        intro C D hCD hDC m m' hm z
        subst hCD
        simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      have hcast_heq : ∀ {C₁ C₂ : HA.ComplexOf R} (hC : C₁ = C₂)
          (hm : (q + (π : ℤ)) - -1 = (q - -1) + (π : ℤ))
          (w₁ : C₁.X ((q + (π : ℤ)) - -1)) (w₂ : C₂.X ((q + (π : ℤ)) - -1)),
          HEq w₁ w₂ → HEq (HA.castX C₁ hm w₁) (HA.castX C₂ hm w₂) := by
        intro C₁ C₂ hC hm w₁ w₂ hw
        subst hC; cases eq_of_heq hw; rfl
      have hCeq : relTerm data (F.gen.triple g T) (F.strataAct_mono g (faceStratum_mono F.X d hab)) =
          relTerm data (F.gen.triple g T) (faceStratum_mono F.X d' (F.strataAct_mono g hab)) := by
        have key : ∀ {s₁ s₂ t₁ t₂ : F.X.Strata (F.gen.triple g T)} (hs : s₁ = s₂) (ht : t₁ = t₂)
            (h1 : s₁ ≤ t₁) (h2 : s₂ ≤ t₂), relTerm data (F.gen.triple g T) h1 =
              relTerm data (F.gen.triple g T) h2 := by
          intro s₁ s₂ t₁ t₂ hs ht h1 h2; subst hs ht; rfl
        exact key (hfs a) (hfs b) _ _
      have hterm_val : HEq
          ((((faceComp data d hab ≫ shiftMap (relActApp Atl data φT (faceStratum F.X d a)
            (faceStratum F.X d b) (faceStratum_mono F.X d hab)) (-1)).f (q + (π : ℤ))).hom) y)
          ((((relActApp Atl data φU a b hab ≫ faceComp data d' (F.strataAct_mono g hab)).f
            (q + (π : ℤ))).hom) y) := by
        have key : ∀ {C₁ C₂ : HA.ComplexOf R} (hC : C₁ = C₂)
            (m₁ : relTerm data U hab ⟶ shiftCx (-1) C₁) (m₂ : relTerm data U hab ⟶ shiftCx (-1) C₂),
            HEq m₁ m₂ → HEq ((m₁.f (q + (π : ℤ))).hom y) ((m₂.f (q + (π : ℤ))).hom y) := by
          intro C₁ C₂ hC m₁ m₂ hm
          subst hC; cases eq_of_heq hm; rfl
        exact key hCeq _ _ (hterm a b hab)
      refine (heq_of_eq ?_).trans ((hcast_heq hCeq (by omega) _ _ hterm_val).trans (heq_of_eq ?_).symm)
      · rw [hbdL, faceHom_app_eq, comp_f_hom_apply', comp_f_hom_apply', shiftMap_f_hom_apply]
        trans ((relActApp Atl data φT (faceStratum F.X d a) (faceStratum F.X d b)
            (faceStratum_mono F.X d hab)).f ((q - -1) + (π : ℤ))).hom
          (HA.castX (relTerm data T (faceStratum_mono F.X d hab)) (by omega)
            (((faceComp data d hab).f (q + (π : ℤ))).hom y))
        · apply congrArg
          apply hcancel
        · have hcast_nat : ∀ {C D : HA.ComplexOf R} (u : C ⟶ D) (m m' : ℤ) (hm : m = m') (z : C.X m),
              (u.f m').hom (HA.castX C hm z) = HA.castX D hm ((u.f m).hom z) := by
            intro C D u m m' hm z; subst hm; rfl
          apply hcast_nat
      · rw [hbdR, faceHom_app_eq, comp_f_hom_apply', comp_f_hom_apply']
        apply hcancel
    exact hpt_ab (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _)) x

/-! ### Main theorem -/

theorem actRel
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_hB : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (hlevel : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_restr : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (h_face : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_h_prod : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) :
    (∀ (g : H) (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data g t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ),
      ResolutionPinning.RelActNatural Atl data φ) ∧
    (∀ (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data 1 t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data 1 t φ)
      (n : ResolutionPinning.RelActNatural Atl data φ),
      HEq (ResolutionPinning.relActOf Atl data coh φ n) (𝟙 (AugmentedFlow.augRel (coh t)))) ∧
    (∀ (g h : H) (t : FlowTriple P)
      (φ₁ : ResolutionPinning.ChartActFamily data h t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data h t φ₁)
      (φ₂ : ResolutionPinning.ChartActFamily data g (F.gen.triple h t))
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g (F.gen.triple h t) φ₂)
      (φ₃ : ResolutionPinning.ChartActFamily data (g * h) t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data (g * h) t φ₃)
      (n₁ : ResolutionPinning.RelActNatural Atl data φ₁)
      (n₂ : ResolutionPinning.RelActNatural Atl data φ₂)
      (n₃ : ResolutionPinning.RelActNatural Atl data φ₃),
      HEq (ResolutionPinning.relActOf Atl data coh φ₃ n₃)
        (ResolutionPinning.relActOf Atl data coh φ₁ n₁ ≫
          ResolutionPinning.relActOf Atl data coh φ₂ n₂)) ∧
    (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (_ : d'.k.val = d.k.val)
      (f : AugmentedFlow.FaceCoherent data d) (f' : AugmentedFlow.FaceCoherent data d')
      (φT : ResolutionPinning.ChartActFamily data g T)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
      (φU : ResolutionPinning.ChartActFamily data g U)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
      (nT : ResolutionPinning.RelActNatural Atl data φT)
      (nU : ResolutionPinning.RelActNatural Atl data φU),
      AugmentedFlow.facePush f (coh U) (coh T) ≫
          AugmentedFlow.shiftMap (ResolutionPinning.relActOf Atl data coh φT nT) (-1) =
        ResolutionPinning.relActOf Atl data coh φU nU ≫
          AugmentedFlow.facePush f' (coh (F.gen.triple g U)) (coh (F.gen.triple g T))) :=
  ⟨actRel_natural Atl B subB e hc hrestr hlevel data h_restr h_seed,
   actRel_one Atl B subB e hc hrestr data coh,
   actRel_mul Atl B subB e hc hrestr data coh,
   actRel_face Atl B subB e hc hrestr data h_face h_seed coh⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
