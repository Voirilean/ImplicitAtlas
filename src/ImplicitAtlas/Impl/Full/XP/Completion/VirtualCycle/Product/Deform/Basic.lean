/-
Pardon, *The implicit atlas theorem*, Definition 6.3.1: the product implicit atlas `A ⊔ B`
exists, and for every atlas `P` on `X × Y` whose chart data are the products of the chart data of
`A` and `B` (`IsProductCharts`) the deformation spaces (Definition 4.2.1) of `P` split as
products, compatibly with the supports, the boundary parts, the structure maps (4.2.1) and the
group actions.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Charts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Transport along the equality of labels -/

section LabelCast

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {L₁ : GA.Labels.{0,0} ι}
  {L₂ : GA.Labels.{0,0} κ} {L : GA.Labels.{0,0} (ι ⊕ κ)}

/-- The `inl`-obstruction spaces of labels equal to the product labels. -/
def eqEl (h : L = productLabels L₁ L₂) (a : ι) : L.E (Sum.inl a) ≃L[ℝ] L₁.E a := by
  subst h; exact ContinuousLinearEquiv.refl ℝ (L₁.E a)

/-- The `inr`-obstruction spaces of labels equal to the product labels. -/
def eqEr (h : L = productLabels L₁ L₂) (b : κ) : L.E (Sum.inr b) ≃L[ℝ] L₂.E b := by
  subst h; exact ContinuousLinearEquiv.refl ℝ (L₂.E b)

theorem eqEl_heq (h : L = productLabels L₁ L₂) (a : ι) (v : L.E (Sum.inl a)) :
    HEq (eqEl h a v) v := by
  subst h; rfl

theorem eqEr_heq (h : L = productLabels L₁ L₂) (b : κ) (v : L.E (Sum.inr b)) :
    HEq (eqEr h b v) v := by
  subst h; rfl

variable [Fintype ι] [Fintype κ]

/-- `E_A × E_B ≃ E_P` for labels `L` of `P` equal to the product labels. -/
def obsE (h : L = productLabels L₁ L₂) :
    (GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) ≃L[ℝ] GA.E L Finset.univ := by
  subst h
  exact (splitE L₁ L₂ Finset.univ Finset.univ Finset.univ (fun _ => by simp)
    (fun _ => by simp)).symm

theorem obsE_inl (h : L = productLabels L₁ L₂)
    (v : GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) (a : ι)
    (ha : Sum.inl a ∈ (Finset.univ : Finset (ι ⊕ κ))) :
    eqEl h a (obsE h v ⟨Sum.inl a, ha⟩) = v.1 ⟨a, Finset.mem_univ _⟩ := by
  subst h; rfl

theorem obsE_inr (h : L = productLabels L₁ L₂)
    (v : GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) (b : κ)
    (hb : Sum.inr b ∈ (Finset.univ : Finset (ι ⊕ κ))) :
    eqEr h b (obsE h v ⟨Sum.inr b, hb⟩) = v.2 ⟨b, Finset.mem_univ _⟩ := by
  subst h; rfl

theorem obsE_symm_inl (h : L = productLabels L₁ L₂) (w : GA.E L Finset.univ) (a : ι)
    (ha : a ∈ (Finset.univ : Finset ι)) :
    ((obsE h).symm w).1 ⟨a, ha⟩ = eqEl h a (w ⟨Sum.inl a, Finset.mem_univ _⟩) := by
  subst h; rfl

theorem obsE_symm_inr (h : L = productLabels L₁ L₂) (w : GA.E L Finset.univ) (b : κ)
    (hb : b ∈ (Finset.univ : Finset κ)) :
    ((obsE h).symm w).2 ⟨b, hb⟩ = eqEr h b (w ⟨Sum.inr b, Finset.mem_univ _⟩) := by
  subst h; rfl

theorem isProductObsEquiv_obsE (h : L = productLabels L₁ L₂) :
    IsProductObsEquiv (obsE h) := by
  refine ⟨fun v a => ?_, fun v b => ?_⟩
  · exact (eqEl_heq h a _).symm.trans (heq_of_eq (obsE_inl h v a _))
  · exact (eqEr_heq h b _).symm.trans (heq_of_eq (obsE_inr h v b _))

theorem rhoI_obsE (h : L = productLabels L₁ L₂) (g : GA.Gamma L Finset.univ)
    (v : GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) :
    GA.rhoI L Finset.univ g (obsE h v) =
      obsE h (GA.rhoI L₁ Finset.univ (productGammaLeft h g) v.1,
        GA.rhoI L₂ Finset.univ (productGammaRight h g) v.2) := by
  subst h
  funext ⟨c, hc⟩
  cases c <;> rfl

end LabelCast

/-! ### The deformation spaces of an atlas with product charts -/

section General

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e} {P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)}
  {chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}
  (h : IsProductCharts A B P chart)

include h

theorem coord_left (I : Finset ι) (J : Finset κ) (z : P.charts.space (productIndex I J)) (a : ι)
    (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J) :
    eqEl h.lab a (P.charts.coord (productIndex I J) ⟨Sum.inl a, ha'⟩ z) =
      A.charts.coord I ⟨a, ha⟩ (chart I J z).1 :=
  eq_of_heq ((eqEl_heq h.lab a _).trans (h.coord_left I J z a ha ha'))

theorem coord_right (I : Finset ι) (J : Finset κ) (z : P.charts.space (productIndex I J)) (b : κ)
    (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J) :
    eqEr h.lab b (P.charts.coord (productIndex I J) ⟨Sum.inr b, hb'⟩ z) =
      B.charts.coord J ⟨b, hb⟩ (chart I J z).2 :=
  eq_of_heq ((eqEr_heq h.lab b _).trans (h.coord_right I J z b hb hb'))

theorem chart_act (g : GA.Gamma P.lab Finset.univ) (I : Finset ι) (J : Finset κ)
    (z : P.charts.space (productIndex I J)) :
    chart I J (P.charts.act (productIndex I J)
        (GA.gammaRes P.lab (Finset.subset_univ (productIndex I J)) g) z) =
      (A.charts.act I (GA.gammaRes A.lab (Finset.subset_univ I) (productGammaLeft h.lab g))
          (chart I J z).1,
        B.charts.act J (GA.gammaRes B.lab (Finset.subset_univ J) (productGammaRight h.lab g))
          (chart I J z).2) :=
  h.act I J _ _ _ (fun _ _ _ => (cast_heq _ _).symm) (fun _ _ _ => (cast_heq _ _).symm) z

theorem chart_foot (I : Finset ι) (J : Finset κ) (I' : Finset ι) (J' : Finset κ)
    (y : P.charts.space (productIndex I' J')) (x : P.charts.space (productIndex I J)) :
    GA.Foot P.transitions (productIndex I J) (productIndex I' J') y x ↔
      GA.Foot A.transitions I I' (chart I' J' y).1 (chart I J x).1 ∧
        GA.Foot B.transitions J J' (chart I' J' y).2 (chart I J x).2 :=
  h.foot I J I' J' y x

omit h in
theorem foot_cast {K K' M : Finset (ι ⊕ κ)} (hK : K = K') (x : P.charts.space K)
    (y : P.charts.space M) :
    GA.Foot P.transitions K' M y (cast (congrArg P.charts.space hK) x) ↔
      GA.Foot P.transitions K M y x := by
  subst hK; rfl

theorem chart_foot_base (J₁ : Finset ι) (J₂ : Finset κ) (x₁ : A.charts.space J₁)
    (x₂ : B.charts.space J₂) (p : X × Y) :
    GA.Foot P.transitions ∅ (productIndex J₁ J₂) ((chart J₁ J₂).symm (x₁, x₂)) (P.base p) ↔
      GA.Foot A.transitions ∅ J₁ x₁ (A.base p.1) ∧
        GA.Foot B.transitions ∅ J₂ x₂ (B.base p.2) := by
  rw [← foot_cast (productIndex_empty (ι := ι) (κ := κ)).symm, chart_foot h ∅ ∅ J₁ J₂, h.base,
    Homeomorph.apply_symm_apply]

omit h in
theorem positiveIndex_sum (t : ι ⊕ κ → ℝ) :
    positiveIndex t =
      productIndex (positiveIndex (t ∘ Sum.inl)) (positiveIndex (t ∘ Sum.inr)) := by
  ext (a | b)
  · simp [mem_productIndex]
  · simp [mem_productIndex]

omit h in
theorem exists_foot_index {K K' : Finset (ι ⊕ κ)} (hK : K = K') {J : Finset (ι ⊕ κ)}
    (x : P.charts.space J) :
    (∃ y ∈ P.charts.reg K, GA.Foot P.transitions K J x y) ↔
      ∃ y ∈ P.charts.reg K', GA.Foot P.transitions K' J x y := by
  subst hK; rfl

theorem exists_foot_prod (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ)
    (x : P.charts.space (productIndex J₁ J₂)) :
    (∃ y ∈ P.charts.reg (productIndex I₁ I₂),
        GA.Foot P.transitions (productIndex I₁ I₂) (productIndex J₁ J₂) x y) ↔
      (∃ y₁ ∈ A.charts.reg I₁, GA.Foot A.transitions I₁ J₁ (chart J₁ J₂ x).1 y₁) ∧
        ∃ y₂ ∈ B.charts.reg I₂, GA.Foot B.transitions I₂ J₂ (chart J₁ J₂ x).2 y₂ := by
  constructor
  · rintro ⟨y, hy, hf⟩
    have h' := (chart_foot h I₁ I₂ J₁ J₂ x y).1 hf
    have hr := (h.reg I₁ I₂ y).1 hy
    exact ⟨⟨_, hr.1, h'.1⟩, ⟨_, hr.2, h'.2⟩⟩
  · rintro ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
    refine ⟨(chart I₁ I₂).symm (y₁, y₂), ?_, ?_⟩
    · rw [h.reg, Homeomorph.apply_symm_apply]
      exact ⟨hy₁, hy₂⟩
    · rw [chart_foot h, Homeomorph.apply_symm_apply]
      exact ⟨h₁, h₂⟩

omit h in
theorem subset_of_productIndex_subset {I₁ J₁ : Finset ι} {I₂ J₂ : Finset κ}
    (hs : productIndex I₁ I₂ ⊆ productIndex J₁ J₂) : I₁ ⊆ J₁ ∧ I₂ ⊆ J₂ := by
  have h₁ := toLeft_mono hs
  have h₂ := toRight_mono hs
  rw [toLeft_productIndex, toLeft_productIndex] at h₁
  rw [toRight_productIndex, toRight_productIndex] at h₂
  exact ⟨h₁, h₂⟩

variable (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)

theorem deformPair_mem (z₁ : ↥(deform A I₁ J₁)) (z₂ : ↥(deform B I₂ J₂)) :
    (obsE h.lab (z₁.val.1, z₂.val.1), Sum.elim z₁.val.2.1 z₂.val.2.1,
        (chart J₁ J₂).symm (z₁.val.2.2, z₂.val.2.2)) ∈
      deform P (productIndex I₁ I₂) (productIndex J₁ J₂) := by
  refine ⟨productIndex_mono (deform_subset A I₁ J₁ z₁) (deform_subset B I₂ J₂ z₂), ?_, ?_, ?_,
    ?_, ?_⟩
  · dsimp only
    rw [h.reg, Homeomorph.apply_symm_apply]
    exact ⟨deform_reg A I₁ J₁ z₁, deform_reg B I₂ J₂ z₂⟩
  · rintro (a | b)
    · exact deform_nonneg A I₁ J₁ z₁ a
    · exact deform_nonneg B I₂ J₂ z₂ b
  · rintro (a | b) hc
    · exact deform_time_zero A I₁ J₁ z₁ fun hI => hc (inl_mem_productIndex hI)
    · exact deform_time_zero B I₂ J₂ z₂ fun hI => hc (inr_mem_productIndex hI)
  · rintro ⟨a | b, hm⟩
    · have ha : a ∈ J₁ := by simpa [mem_productIndex] using hm
      apply (eqEl h.lab a).injective
      rw [coord_left h J₁ J₂ _ a ha hm, map_smul, obsE_inl h.lab]
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact deform_coord A I₁ J₁ z₁ ⟨a, ha⟩
    · have hb : b ∈ J₂ := by simpa [mem_productIndex] using hm
      apply (eqEr h.lab b).injective
      rw [coord_right h J₁ J₂ _ b hb hm, map_smul, obsE_inr h.lab]
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact deform_coord B I₂ J₂ z₂ ⟨b, hb⟩
  · dsimp only
    refine (exists_foot_index (positiveIndex_sum (Sum.elim z₁.val.2.1 z₂.val.2.1)) _).2 ?_
    refine (exists_foot_prod h _ _ J₁ J₂ _).2 ?_
    rw [Homeomorph.apply_symm_apply]
    exact ⟨deform_posFoot A I₁ J₁ z₁, deform_posFoot B I₂ J₂ z₂⟩

theorem deformSplit_mem (z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))) :
    (((obsE h.lab).symm z.val.1).1, z.val.2.1 ∘ Sum.inl, (chart J₁ J₂ z.val.2.2).1) ∈
        deform A I₁ J₁ ∧
      (((obsE h.lab).symm z.val.1).2, z.val.2.1 ∘ Sum.inr, (chart J₁ J₂ z.val.2.2).2) ∈
        deform B I₂ J₂ := by
  have hsub := subset_of_productIndex_subset (deform_subset P _ _ z)
  have hreg := (h.reg J₁ J₂ _).1 (deform_reg P _ _ z)
  have hfoot := (exists_foot_prod h _ _ J₁ J₂ z.val.2.2).1
    ((exists_foot_index (positiveIndex_sum z.val.2.1) z.val.2.2).1 (deform_posFoot P _ _ z))
  refine ⟨⟨hsub.1, hreg.1, fun a => deform_nonneg P _ _ z (Sum.inl a),
    fun a ha => deform_time_zero P _ _ z (fun hc => ha ?_), ?_, hfoot.1⟩,
    ⟨hsub.2, hreg.2, fun b => deform_nonneg P _ _ z (Sum.inr b),
    fun b hb => deform_time_zero P _ _ z (fun hc => hb ?_), ?_, hfoot.2⟩⟩
  · simpa [mem_productIndex] using hc
  · rintro ⟨a, ha⟩
    have hm : Sum.inl a ∈ productIndex J₁ J₂ := inl_mem_productIndex ha
    have hc : P.charts.coord (productIndex J₁ J₂) ⟨Sum.inl a, hm⟩ z.val.2.2 =
        z.val.2.1 (Sum.inl a) • z.val.1 ⟨Sum.inl a, Finset.mem_univ _⟩ :=
      deform_coord P _ _ z ⟨Sum.inl a, hm⟩
    change A.charts.coord J₁ ⟨a, ha⟩ (chart J₁ J₂ z.val.2.2).1 =
      z.val.2.1 (Sum.inl a) • ((obsE h.lab).symm z.val.1).1 ⟨a, Finset.mem_univ _⟩
    rw [← coord_left h J₁ J₂ _ a ha hm, hc, map_smul, obsE_symm_inl h.lab]
  · simpa [mem_productIndex] using hc
  · rintro ⟨b, hb⟩
    have hm : Sum.inr b ∈ productIndex J₁ J₂ := inr_mem_productIndex hb
    have hc : P.charts.coord (productIndex J₁ J₂) ⟨Sum.inr b, hm⟩ z.val.2.2 =
        z.val.2.1 (Sum.inr b) • z.val.1 ⟨Sum.inr b, Finset.mem_univ _⟩ :=
      deform_coord P _ _ z ⟨Sum.inr b, hm⟩
    change B.charts.coord J₂ ⟨b, hb⟩ (chart J₁ J₂ z.val.2.2).2 =
      z.val.2.1 (Sum.inr b) • ((obsE h.lab).symm z.val.1).2 ⟨b, Finset.mem_univ _⟩
    rw [← coord_right h J₁ J₂ _ b hb hm, hc, map_smul, obsE_symm_inr h.lab]

/-- `X_{I₁,J₁} × Y_{I₂,J₂} ≃ (X × Y)_{I₁ ⊔ I₂, J₁ ⊔ J₂}`. -/
def prodDeform : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂) ≃ₜ
    ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) where
  toFun z := ⟨_, deformPair_mem h I₁ J₁ I₂ J₂ z.1 z.2⟩
  invFun z := (⟨_, (deformSplit_mem h I₁ J₁ I₂ J₂ z).1⟩, ⟨_, (deformSplit_mem h I₁ J₁ I₂ J₂ z).2⟩)
  left_inv z := by
    obtain ⟨⟨z₁, h₁⟩, ⟨z₂, h₂⟩⟩ := z
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (((obsE h.lab).symm (obsE h.lab (z₁.1, z₂.1))).1, z₁.2.1,
          (chart J₁ J₂ ((chart J₁ J₂).symm (z₁.2.2, z₂.2.2))).1) = z₁
      rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
    · show (((obsE h.lab).symm (obsE h.lab (z₁.1, z₂.1))).2, z₂.2.1,
          (chart J₁ J₂ ((chart J₁ J₂).symm (z₁.2.2, z₂.2.2))).2) = z₂
      rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
  right_inv z := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (obsE h.lab).apply_symm_apply z.val.1
    · funext c
      cases c <;> rfl
    · exact (chart J₁ J₂).symm_apply_apply z.val.2.2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)) _
    · exact (obsE h.lab).continuous.comp (Continuous.prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · refine continuous_pi fun c => ?_
      cases c with
      | inl a => exact (continuous_apply a).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      | inr b => exact (continuous_apply b).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    · exact (chart J₁ J₂).symm.continuous.comp (Continuous.prod_mk
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  continuous_invFun := by
    have hv : Continuous fun z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) =>
        (obsE h.lab).symm z.val.1 :=
      (obsE h.lab).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
    have ht : ∀ c : ι ⊕ κ,
        Continuous fun z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) => z.val.2.1 c :=
      fun c =>
        (continuous_apply c).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have hx : Continuous fun z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) =>
        chart J₁ J₂ z.val.2.2 :=
      (chart J₁ J₂).continuous.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.prod_mk (continuous_fst.comp hv)
        (Continuous.prod_mk (continuous_pi fun a => ht (Sum.inl a)) (continuous_fst.comp hx))
    · exact Continuous.prod_mk (continuous_snd.comp hv)
        (Continuous.prod_mk (continuous_pi fun b => ht (Sum.inr b)) (continuous_snd.comp hx))

theorem prodDeform_supp (K₁ : KSet X) (K₂ : KSet Y) (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    prodDeform h I₁ J₁ I₂ J₂ z ∈
        supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
      z.1 ∈ supp A I₁ J₁ K₁ ∧ z.2 ∈ supp B I₂ J₂ K₂ := by
  have h0 : obsE h.lab (z.1.val.1, z.2.val.1) = 0 ↔ z.1.val.1 = 0 ∧ z.2.val.1 = 0 := by
    rw [ContinuousLinearEquiv.map_eq_zero_iff]
    exact Prod.mk_eq_zero
  constructor
  · rintro ⟨hv, p, hp, hf⟩
    have h' := (chart_foot_base h J₁ J₂ _ _ p).1 hf
    exact ⟨⟨(h0.1 hv).1, p.1, hp.1, h'.1⟩, ⟨(h0.1 hv).2, p.2, hp.2, h'.2⟩⟩
  · rintro ⟨⟨hv₁, p₁, hp₁, hf₁⟩, ⟨hv₂, p₂, hp₂, hf₂⟩⟩
    exact ⟨h0.2 ⟨hv₁, hv₂⟩, (p₁, p₂), ⟨hp₁, hp₂⟩, (chart_foot_base h J₁ J₂ _ _ _).2 ⟨hf₁, hf₂⟩⟩

theorem prodDeform_boundary (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    prodDeform h I₁ J₁ I₂ J₂ z ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
      z.1 ∈ boundaryPart A I₁ J₁ ∨ z.2 ∈ boundaryPart B I₂ J₂ := by
  refine (h.bd J₁ J₂ _).trans ?_
  change (chart J₁ J₂ ((chart J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))).1 ∈ _ ∨
    (chart J₁ J₂ ((chart J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))).2 ∈ _ ↔ _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem prodDeform_map {I₁' J₁' : Finset ι} {I₂' J₂' : Finset κ}
    (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁) (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂')
    (hj₂ : J₂' ⊆ J₂) (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)
        (prodDeform h I₁ J₁ I₂ J₂ z) =
      prodDeform h I₁' J₁' I₂' J₂'
        (deformMap A I₁ J₁ h₁ h₁' hj₁ z.1, deformMap B I₂ J₂ h₂ h₂' hj₂ z.2) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  refine VA.foot_unique P
    (Foot_deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)
      (prodDeform h I₁ J₁ I₂ J₂ z)) ?_
  change GA.Foot P.transitions (productIndex J₁' J₂') (productIndex J₁ J₂)
    ((chart J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))
    ((chart J₁' J₂').symm ((deformMap A I₁ J₁ h₁ h₁' hj₁ z.1).val.2.2,
      (deformMap B I₂ J₂ h₂ h₂' hj₂ z.2).val.2.2))
  rw [chart_foot h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact ⟨Foot_deformMap A I₁ J₁ h₁ h₁' hj₁ z.1, Foot_deformMap B I₂ J₂ h₂ h₂' hj₂ z.2⟩

theorem prodDeform_act (g : GA.Gamma P.lab Finset.univ)
    (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    deformAct P (productIndex I₁ I₂) (productIndex J₁ J₂) g (prodDeform h I₁ J₁ I₂ J₂ z) =
      prodDeform h I₁ J₁ I₂ J₂
        (deformAct A I₁ J₁ (productGammaLeft h.lab g) z.1,
          deformAct B I₂ J₂ (productGammaRight h.lab g) z.2) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · exact rhoI_obsE h.lab g (z.1.val.1, z.2.val.1)
  · apply (chart J₁ J₂).injective
    change chart J₁ J₂ (P.charts.act (productIndex J₁ J₂)
        (GA.gammaRes P.lab (Finset.subset_univ (productIndex J₁ J₂)) g)
        ((chart J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))) =
      chart J₁ J₂ ((chart J₁ J₂).symm
        ((deformAct A I₁ J₁ (productGammaLeft h.lab g) z.1).val.2.2,
          (deformAct B I₂ J₂ (productGammaRight h.lab g) z.2).val.2.2))
    rw [chart_act h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rfl

end General

/-! ### Main theorem -/

/-- Pardon Def. 6.3.1: the product implicit atlas exists and the deformation spaces of every atlas
with product charts split as products. -/
theorem proved :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e),
    (∀ (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
      ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ _ : GA.UnitsAt P.lab R, ProductAtlasData A B P) ∧
    ∀ (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart),
      ∃ Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ,
        IsProductObsEquiv Φ ∧
        ∃ hom : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ),
            ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) ≃ₜ
              ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
          (∀ I₁ J₁ I₂ J₂, IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂
            ⟨(hom I₁ I₂ J₁ J₂).symm, (hom I₁ I₂ J₁ J₂).symm.continuous⟩) ∧
          (∀ I₁ I₂ J₁ J₂ (K₁ : KSet X) (K₂ : KSet Y) z,
            z ∈ supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ supp A I₁ J₁ K₁ ∧
                (hom I₁ I₂ J₁ J₂ z).2 ∈ supp B I₂ J₂ K₂) ∧
          (∀ I₁ I₂ J₁ J₂ z,
            z ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ boundaryPart A I₁ J₁ ∨
                (hom I₁ I₂ J₁ J₂ z).2 ∈ boundaryPart B I₂ J₂) ∧
          (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
              (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
              (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) z,
            hom I₁' I₂' J₁' J₂'
                (deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
                  (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂) z) =
              (deformMap A I₁ J₁ h₁ h₁' hj₁ (hom I₁ I₂ J₁ J₂ z).1,
                deformMap B I₂ J₂ h₂ h₂' hj₂ (hom I₁ I₂ J₁ J₂ z).2)) ∧
          ∀ (hlab : P.lab = productLabels A.lab B.lab) (g : GA.Gamma P.lab Finset.univ)
              (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)
              (z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))),
            hom I₁ I₂ J₁ J₂ (deformAct P (productIndex I₁ I₂) (productIndex J₁ J₂) g z) =
              (deformAct A I₁ J₁ (productGammaLeft hlab g) (hom I₁ I₂ J₁ J₂ z).1,
                deformAct B I₂ J₂ (productGammaRight hlab g) (hom I₁ I₂ J₁ J₂ z).2) := by
  intro X Y _ _ _ _ _ _ ι κ _ _ _ _ d e A B
  refine ⟨fun R _ hA hB => ⟨productAtlas A B, productUnits A B R hA hB, productData A B⟩,
    fun P chart _ h => ?_⟩
  refine ⟨obsE h.lab, isProductObsEquiv_obsE h.lab,
    fun I₁ I₂ J₁ J₂ => (prodDeform h I₁ J₁ I₂ J₂).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro I₁ J₁ I₂ J₂ z
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, (chart J₁ J₂).apply_symm_apply _⟩
  · intro I₁ I₂ J₁ J₂ K₁ K₂ z
    obtain ⟨w, rfl⟩ := (prodDeform h I₁ J₁ I₂ J₂).surjective z
    rw [Homeomorph.symm_apply_apply]
    exact prodDeform_supp h I₁ J₁ I₂ J₂ K₁ K₂ w
  · intro I₁ I₂ J₁ J₂ z
    obtain ⟨w, rfl⟩ := (prodDeform h I₁ J₁ I₂ J₂).surjective z
    rw [Homeomorph.symm_apply_apply]
    exact prodDeform_boundary h I₁ J₁ I₂ J₂ w
  · intro I₁ I₁' J₁ J₁' I₂ I₂' J₂ J₂' h₁ h₁' hj₁ h₂ h₂' hj₂ z
    obtain ⟨w, rfl⟩ := (prodDeform h I₁ J₁ I₂ J₂).surjective z
    rw [prodDeform_map h I₁ J₁ I₂ J₂ h₁ h₁' hj₁ h₂ h₂' hj₂ w, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
  · intro hlab g I₁ J₁ I₂ J₂ z
    obtain ⟨w, rfl⟩ := (prodDeform h I₁ J₁ I₂ J₂).surjective z
    rw [prodDeform_act h I₁ J₁ I₂ J₂ g w, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
end
