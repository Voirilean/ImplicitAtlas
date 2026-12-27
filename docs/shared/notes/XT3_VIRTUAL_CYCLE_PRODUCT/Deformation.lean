/-
Pardon, *The implicit atlas theorem*, Definition 6.3.1: the data of the product atlas are the
products of the data of the factors.  In particular the deformation spaces (Definition 4.2.1) of
`A ⊔ B` are the products of the deformation spaces of `A` and `B`, compatibly with the supports,
the boundary parts, the structure maps (4.2.1) and the group actions.
-/
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Atlas
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)

/-! ### The chart identifications -/

theorem prodChart_fst (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    (prodChart A B I J z).1 = spaceCast A (toLeft_productIndex I J) z.1 := rfl

theorem prodChart_snd (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    (prodChart A B I J z).2 = spaceCast B (toRight_productIndex I J) z.2 := rfl

theorem prodChart_reg (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    z ∈ (productAtlas A B).charts.reg (productIndex I J) ↔
      (prodChart A B I J z).1 ∈ A.charts.reg I ∧ (prodChart A B I J z).2 ∈ B.charts.reg J := by
  rw [prodChart_fst, prodChart_snd, reg_spaceCast, reg_spaceCast]
  rfl

theorem prodChart_bd (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    z ∈ (productAtlas A B).charts.bd (productIndex I J) ↔
      (prodChart A B I J z).1 ∈ A.charts.bd I ∨ (prodChart A B I J z).2 ∈ B.charts.bd J := by
  rw [prodChart_fst, prodChart_snd, bd_spaceCast, bd_spaceCast]
  rfl

theorem prodChart_coord_left (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) (a : ι) (ha : a ∈ I)
    (ha' : Sum.inl a ∈ productIndex I J) :
    (productAtlas A B).charts.coord (productIndex I J) ⟨Sum.inl a, ha'⟩ z =
      A.charts.coord I ⟨a, ha⟩ (prodChart A B I J z).1 :=
  (coord_spaceCast A (toLeft_productIndex I J) z.1 a (Finset.mem_toLeft.2 ha') ha).symm

theorem prodChart_coord_right (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) (b : κ) (hb : b ∈ J)
    (hb' : Sum.inr b ∈ productIndex I J) :
    (productAtlas A B).charts.coord (productIndex I J) ⟨Sum.inr b, hb'⟩ z =
      B.charts.coord J ⟨b, hb⟩ (prodChart A B I J z).2 :=
  (coord_spaceCast B (toRight_productIndex I J) z.2 b (Finset.mem_toRight.2 hb') hb).symm

theorem prodChart_act (I : Finset ι) (J : Finset κ)
    (g : GA.Gamma (productAtlas A B).lab (productIndex I J)) (g₁ : GA.Gamma A.lab I)
    (g₂ : GA.Gamma B.lab J)
    (h₁ : ∀ (a : ι) (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J),
      HEq (g ⟨Sum.inl a, ha'⟩) (g₁ ⟨a, ha⟩))
    (h₂ : ∀ (b : κ) (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J),
      HEq (g ⟨Sum.inr b, hb'⟩) (g₂ ⟨b, hb⟩))
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    prodChart A B I J ((productAtlas A B).charts.act (productIndex I J) g z) =
      (A.charts.act I g₁ (prodChart A B I J z).1, B.charts.act J g₂ (prodChart A B I J z).2) := by
  refine Prod.ext ?_ ?_
  · exact (act_spaceCast A (toLeft_productIndex I J) (gammaL A.lab B.lab g) g₁
      (fun a ha ha' => (eq_of_heq (h₁ a ha' (Finset.mem_toLeft.1 ha))).symm) z.1).symm
  · exact (act_spaceCast B (toRight_productIndex I J) (gammaR A.lab B.lab g) g₂
      (fun b hb hb' => (eq_of_heq (h₂ b hb' (Finset.mem_toRight.1 hb))).symm) z.2).symm

theorem cast_prodSpace {K K' : Finset (ι ⊕ κ)} (h : K = K')
    (w : (productAtlas A B).charts.space K) :
    cast (congrArg (productAtlas A B).charts.space h) w =
      (spaceCast A (congrArg Finset.toLeft h) w.1, spaceCast B (congrArg Finset.toRight h) w.2) := by
  subst h; rfl

theorem spaceCast_spaceCast {I J K : Finset ι} (h : I = J) (k : J = K) (z : A.charts.space I) :
    spaceCast A k (spaceCast A h z) = spaceCast A (h.trans k) z := by
  subst h; subst k; rfl

theorem spaceCast_symm {I J : Finset ι} (h : I = J) (z : A.charts.space J) :
    (spaceCast A h).symm z = spaceCast A h.symm z := by
  subst h; rfl

theorem spaceCast_base (h : (∅ : Finset ι) = ∅) (z : A.charts.space ∅) : spaceCast A h z = z := rfl

theorem spaceCast_heq {I J : Finset ι} (h : I = J) (z : A.charts.space I) :
    HEq (spaceCast A h z) z := by
  subst h; rfl

theorem prodChart_base (p : X × Y) :
    prodChart A B ∅ ∅
        (cast (congrArg (productAtlas A B).charts.space
          (productIndex_empty (ι := ι) (κ := κ)).symm) ((productAtlas A B).base p)) =
      (A.base p.1, B.base p.2) := by
  rw [cast_prodSpace A B (productIndex_empty (ι := ι) (κ := κ)).symm]
  refine Prod.ext (eq_of_heq ?_) (eq_of_heq ?_)
  · exact (spaceCast_heq A _ _).trans ((spaceCast_heq A _ _).trans
      (spaceCast_heq A (toLeft_empty' (ι := ι) (κ := κ)).symm (A.base p.1)))
  · exact (spaceCast_heq B _ _).trans ((spaceCast_heq B _ _).trans
      (spaceCast_heq B (toRight_empty' (ι := ι) (κ := κ)).symm (B.base p.2)))

theorem prodChart_foot (I : Finset ι) (J : Finset κ) (I' : Finset ι) (J' : Finset κ)
    (y : (productAtlas A B).charts.space (productIndex I' J'))
    (x : (productAtlas A B).charts.space (productIndex I J)) :
    GA.Foot (productAtlas A B).transitions (productIndex I J) (productIndex I' J') y x ↔
      GA.Foot A.transitions I I' (prodChart A B I' J' y).1 (prodChart A B I J x).1 ∧
        GA.Foot B.transitions J J' (prodChart A B I' J' y).2 (prodChart A B I J x).2 := by
  refine (foot_prod A B _ _ y x).trans ?_
  rw [prodChart_fst, prodChart_fst, prodChart_snd, prodChart_snd,
    foot_spaceCast A (toLeft_productIndex I J) (toLeft_productIndex I' J'),
    foot_spaceCast B (toRight_productIndex I J) (toRight_productIndex I' J')]

theorem foot_base (J₁ : Finset ι) (J₂ : Finset κ) (x₁ : A.charts.space J₁)
    (x₂ : B.charts.space J₂) (p : X × Y) :
    GA.Foot (productAtlas A B).transitions ∅ (productIndex J₁ J₂)
        ((prodChart A B J₁ J₂).symm (x₁, x₂)) ((productAtlas A B).base p) ↔
      GA.Foot A.transitions ∅ J₁ x₁ (A.base p.1) ∧ GA.Foot B.transitions ∅ J₂ x₂ (B.base p.2) := by
  have e₁ : (prodChart A B J₁ J₂).symm (x₁, x₂) =
      ((spaceCast A (toLeft_productIndex J₁ J₂)).symm x₁,
        (spaceCast B (toRight_productIndex J₁ J₂)).symm x₂) := rfl
  have e₂ : (productAtlas A B).base p =
      (spaceCast A (toLeft_empty' (ι := ι) (κ := κ)).symm (A.base p.1),
        spaceCast B (toRight_empty' (ι := ι) (κ := κ)).symm (B.base p.2)) := rfl
  refine (foot_prod A B _ _ _ _).trans ?_
  rw [e₁, e₂]
  dsimp only
  rw [spaceCast_symm, spaceCast_symm, foot_spaceCast, foot_spaceCast]

variable [Fintype ι] [Fintype κ]

/-! ### The deformation spaces -/

/-- `E_𝒜 × E_ℬ ≃ E_{𝒜 ⊔ ℬ}`. -/
def obsE : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ]
    GA.E (productAtlas A B).lab Finset.univ :=
  (splitE A.lab B.lab Finset.univ Finset.univ Finset.univ (fun _ => by simp)
    (fun _ => by simp)).symm

theorem obsE_inl (v : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) (a : ι)
    (h : Sum.inl a ∈ (Finset.univ : Finset (ι ⊕ κ))) :
    obsE A B v ⟨Sum.inl a, h⟩ = v.1 ⟨a, Finset.mem_univ _⟩ := rfl

theorem obsE_inr (v : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) (b : κ)
    (h : Sum.inr b ∈ (Finset.univ : Finset (ι ⊕ κ))) :
    obsE A B v ⟨Sum.inr b, h⟩ = v.2 ⟨b, Finset.mem_univ _⟩ := rfl

theorem positiveIndex_sum (t : ι ⊕ κ → ℝ) :
    positiveIndex t =
      productIndex (positiveIndex (t ∘ Sum.inl)) (positiveIndex (t ∘ Sum.inr)) := by
  ext (a | b)
  · simp [mem_productIndex]
  · simp [mem_productIndex]

theorem exists_foot_index {K K' : Finset (ι ⊕ κ)} (h : K = K') {J : Finset (ι ⊕ κ)}
    (x : (productAtlas A B).charts.space J) :
    (∃ y ∈ (productAtlas A B).charts.reg K, GA.Foot (productAtlas A B).transitions K J x y) ↔
      ∃ y ∈ (productAtlas A B).charts.reg K',
        GA.Foot (productAtlas A B).transitions K' J x y := by
  subst h; rfl

theorem exists_foot_prod (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ)
    (x : (productAtlas A B).charts.space (productIndex J₁ J₂)) :
    (∃ y ∈ (productAtlas A B).charts.reg (productIndex I₁ I₂),
        GA.Foot (productAtlas A B).transitions (productIndex I₁ I₂) (productIndex J₁ J₂) x y) ↔
      (∃ y₁ ∈ A.charts.reg I₁, GA.Foot A.transitions I₁ J₁ (prodChart A B J₁ J₂ x).1 y₁) ∧
        ∃ y₂ ∈ B.charts.reg I₂, GA.Foot B.transitions I₂ J₂ (prodChart A B J₁ J₂ x).2 y₂ := by
  constructor
  · rintro ⟨y, hy, hf⟩
    have h := (prodChart_foot A B I₁ I₂ J₁ J₂ x y).1 hf
    have hr := (prodChart_reg A B I₁ I₂ y).1 hy
    exact ⟨⟨_, hr.1, h.1⟩, ⟨_, hr.2, h.2⟩⟩
  · rintro ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
    refine ⟨(prodChart A B I₁ I₂).symm (y₁, y₂), ?_, ?_⟩
    · rw [prodChart_reg, Homeomorph.apply_symm_apply]
      exact ⟨hy₁, hy₂⟩
    · rw [prodChart_foot, Homeomorph.apply_symm_apply]
      exact ⟨h₁, h₂⟩

theorem subset_of_productIndex_subset {I₁ J₁ : Finset ι} {I₂ J₂ : Finset κ}
    (h : productIndex I₁ I₂ ⊆ productIndex J₁ J₂) : I₁ ⊆ J₁ ∧ I₂ ⊆ J₂ := by
  have h₁ := toLeft_mono h
  have h₂ := toRight_mono h
  rw [toLeft_productIndex, toLeft_productIndex] at h₁
  rw [toRight_productIndex, toRight_productIndex] at h₂
  exact ⟨h₁, h₂⟩

variable (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)

theorem deformPair_mem (z₁ : ↥(deform A I₁ J₁)) (z₂ : ↥(deform B I₂ J₂)) :
    (obsE A B (z₁.val.1, z₂.val.1), Sum.elim z₁.val.2.1 z₂.val.2.1,
        (prodChart A B J₁ J₂).symm (z₁.val.2.2, z₂.val.2.2)) ∈
      deform (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂) := by
  refine ⟨productIndex_mono (deform_subset A I₁ J₁ z₁) (deform_subset B I₂ J₂ z₂), ?_, ?_, ?_,
    ?_, ?_⟩
  · dsimp only
    rw [prodChart_reg, Homeomorph.apply_symm_apply]
    exact ⟨deform_reg A I₁ J₁ z₁, deform_reg B I₂ J₂ z₂⟩
  · rintro (a | b)
    · exact deform_nonneg A I₁ J₁ z₁ a
    · exact deform_nonneg B I₂ J₂ z₂ b
  · rintro (a | b) h
    · exact deform_time_zero A I₁ J₁ z₁ fun hI => h (inl_mem_productIndex hI)
    · exact deform_time_zero B I₂ J₂ z₂ fun hI => h (inr_mem_productIndex hI)
  · rintro ⟨a | b, h⟩
    · have ha : a ∈ J₁ := by simpa [mem_productIndex] using h
      refine (prodChart_coord_left A B J₁ J₂ _ a ha h).trans ?_
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact deform_coord A I₁ J₁ z₁ ⟨a, ha⟩
    · have hb : b ∈ J₂ := by simpa [mem_productIndex] using h
      refine (prodChart_coord_right A B J₁ J₂ _ b hb h).trans ?_
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact deform_coord B I₂ J₂ z₂ ⟨b, hb⟩
  · dsimp only
    refine (exists_foot_index A B (positiveIndex_sum (Sum.elim z₁.val.2.1 z₂.val.2.1)) _).2 ?_
    refine (exists_foot_prod A B _ _ J₁ J₂ _).2 ?_
    rw [Homeomorph.apply_symm_apply]
    exact ⟨deform_posFoot A I₁ J₁ z₁, deform_posFoot B I₂ J₂ z₂⟩

theorem deformSplit_mem
    (z : ↥(deform (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂))) :
    (((obsE A B).symm z.val.1).1, z.val.2.1 ∘ Sum.inl,
        (prodChart A B J₁ J₂ z.val.2.2).1) ∈ deform A I₁ J₁ ∧
      (((obsE A B).symm z.val.1).2, z.val.2.1 ∘ Sum.inr,
        (prodChart A B J₁ J₂ z.val.2.2).2) ∈ deform B I₂ J₂ := by
  have hsub := subset_of_productIndex_subset (deform_subset (productAtlas A B) _ _ z)
  have hreg := (prodChart_reg A B J₁ J₂ _).1 (deform_reg (productAtlas A B) _ _ z)
  have hfoot := (exists_foot_prod A B _ _ J₁ J₂ z.val.2.2).1
    ((exists_foot_index A B (positiveIndex_sum z.val.2.1) z.val.2.2).1
      (deform_posFoot (productAtlas A B) _ _ z))
  refine ⟨⟨hsub.1, hreg.1, fun a => deform_nonneg (productAtlas A B) _ _ z (Sum.inl a),
    fun a ha => deform_time_zero (productAtlas A B) _ _ z (fun h => ha ?_), ?_, hfoot.1⟩,
    ⟨hsub.2, hreg.2, fun b => deform_nonneg (productAtlas A B) _ _ z (Sum.inr b),
    fun b hb => deform_time_zero (productAtlas A B) _ _ z (fun h => hb ?_), ?_, hfoot.2⟩⟩
  · simpa [mem_productIndex] using h
  · rintro ⟨a, ha⟩
    refine (prodChart_coord_left A B J₁ J₂ _ a ha (inl_mem_productIndex ha)).symm.trans ?_
    exact deform_coord (productAtlas A B) _ _ z ⟨Sum.inl a, inl_mem_productIndex ha⟩
  · simpa [mem_productIndex] using h
  · rintro ⟨b, hb⟩
    refine (prodChart_coord_right A B J₁ J₂ _ b hb (inr_mem_productIndex hb)).symm.trans ?_
    exact deform_coord (productAtlas A B) _ _ z ⟨Sum.inr b, inr_mem_productIndex hb⟩

/-- `X_{I₁,J₁} × X_{I₂,J₂} ≃ (X × Y)_{I₁ ⊔ I₂, J₁ ⊔ J₂}`. -/
def prodDeform : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂) ≃ₜ
    ↥(deform (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂)) where
  toFun z := ⟨_, deformPair_mem A B I₁ J₁ I₂ J₂ z.1 z.2⟩
  invFun z := (⟨_, (deformSplit_mem A B I₁ J₁ I₂ J₂ z).1⟩,
    ⟨_, (deformSplit_mem A B I₁ J₁ I₂ J₂ z).2⟩)
  left_inv z := by
    obtain ⟨⟨z₁, h₁⟩, ⟨z₂, h₂⟩⟩ := z
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (((obsE A B).symm (obsE A B (z₁.1, z₂.1))).1, z₁.2.1,
          (prodChart A B J₁ J₂ ((prodChart A B J₁ J₂).symm (z₁.2.2, z₂.2.2))).1) = z₁
      rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
    · show (((obsE A B).symm (obsE A B (z₁.1, z₂.1))).2, z₂.2.1,
          (prodChart A B J₁ J₂ ((prodChart A B J₁ J₂).symm (z₁.2.2, z₂.2.2))).2) = z₂
      rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
  right_inv z := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (obsE A B).apply_symm_apply z.val.1
    · funext c
      cases c <;> rfl
    · exact (prodChart A B J₁ J₂).symm_apply_apply z.val.2.2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)) _
    · exact (obsE A B).continuous.comp (Continuous.prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · refine continuous_pi fun c => ?_
      cases c with
      | inl a => exact (continuous_apply a).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      | inr b => exact (continuous_apply b).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    · exact (prodChart A B J₁ J₂).symm.continuous.comp (Continuous.prod_mk
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  continuous_invFun := by
    have hv : Continuous fun z : ↥(deform (productAtlas A B) (productIndex I₁ I₂)
        (productIndex J₁ J₂)) => (obsE A B).symm z.val.1 :=
      (obsE A B).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
    have ht : ∀ c : ι ⊕ κ, Continuous fun z : ↥(deform (productAtlas A B) (productIndex I₁ I₂)
        (productIndex J₁ J₂)) => z.val.2.1 c := fun c =>
      (continuous_apply c).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have hx : Continuous fun z : ↥(deform (productAtlas A B) (productIndex I₁ I₂)
        (productIndex J₁ J₂)) => prodChart A B J₁ J₂ z.val.2.2 :=
      (prodChart A B J₁ J₂).continuous.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.prod_mk (continuous_fst.comp hv)
        (Continuous.prod_mk (continuous_pi fun a => ht (Sum.inl a)) (continuous_fst.comp hx))
    · exact Continuous.prod_mk (continuous_snd.comp hv)
        (Continuous.prod_mk (continuous_pi fun b => ht (Sum.inr b)) (continuous_snd.comp hx))

theorem prodDeform_supp (K₁ : KSet X) (K₂ : KSet Y) (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    prodDeform A B I₁ J₁ I₂ J₂ z ∈
        supp (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
      z.1 ∈ supp A I₁ J₁ K₁ ∧ z.2 ∈ supp B I₂ J₂ K₂ := by
  have h0 : obsE A B (z.1.val.1, z.2.val.1) = 0 ↔ z.1.val.1 = 0 ∧ z.2.val.1 = 0 := by
    rw [ContinuousLinearEquiv.map_eq_zero_iff]
    exact Prod.mk_eq_zero
  constructor
  · rintro ⟨hv, p, hp, hf⟩
    have h := (foot_base A B J₁ J₂ _ _ p).1 hf
    exact ⟨⟨(h0.1 hv).1, p.1, hp.1, h.1⟩, ⟨(h0.1 hv).2, p.2, hp.2, h.2⟩⟩
  · rintro ⟨⟨hv₁, p₁, hp₁, hf₁⟩, ⟨hv₂, p₂, hp₂, hf₂⟩⟩
    exact ⟨h0.2 ⟨hv₁, hv₂⟩, (p₁, p₂), ⟨hp₁, hp₂⟩, (foot_base A B J₁ J₂ _ _ _).2 ⟨hf₁, hf₂⟩⟩

theorem prodDeform_boundary (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    prodDeform A B I₁ J₁ I₂ J₂ z ∈
        boundaryPart (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
      z.1 ∈ boundaryPart A I₁ J₁ ∨ z.2 ∈ boundaryPart B I₂ J₂ := by
  refine (prodChart_bd A B J₁ J₂ _).trans ?_
  change (prodChart A B J₁ J₂ ((prodChart A B J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))).1 ∈ _ ∨
    (prodChart A B J₁ J₂ ((prodChart A B J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))).2 ∈ _ ↔ _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem prodDeform_map {I₁' J₁' : Finset ι} {I₂' J₂' : Finset κ}
    (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁) (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂')
    (hj₂ : J₂' ⊆ J₂) (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    deformMap (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)
        (prodDeform A B I₁ J₁ I₂ J₂ z) =
      prodDeform A B I₁' J₁' I₂' J₂'
        (deformMap A I₁ J₁ h₁ h₁' hj₁ z.1, deformMap B I₂ J₂ h₂ h₂' hj₂ z.2) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  refine VA.foot_unique (productAtlas A B)
    (Foot_deformMap (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)
      (prodDeform A B I₁ J₁ I₂ J₂ z)) ?_
  change GA.Foot (productAtlas A B).transitions (productIndex J₁' J₂') (productIndex J₁ J₂)
    ((prodChart A B J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))
    ((prodChart A B J₁' J₂').symm ((deformMap A I₁ J₁ h₁ h₁' hj₁ z.1).val.2.2,
      (deformMap B I₂ J₂ h₂ h₂' hj₂ z.2).val.2.2))
  rw [prodChart_foot, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact ⟨Foot_deformMap A I₁ J₁ h₁ h₁' hj₁ z.1, Foot_deformMap B I₂ J₂ h₂ h₂' hj₂ z.2⟩

/-- The `inl`-part of an element of `Γ_{𝒜 ⊔ ℬ}`. -/
def univL (g : GA.Gamma (productAtlas A B).lab Finset.univ) : GA.Gamma A.lab Finset.univ :=
  fun a => g ⟨Sum.inl a.1, Finset.mem_univ _⟩

/-- The `inr`-part of an element of `Γ_{𝒜 ⊔ ℬ}`. -/
def univR (g : GA.Gamma (productAtlas A B).lab Finset.univ) : GA.Gamma B.lab Finset.univ :=
  fun b => g ⟨Sum.inr b.1, Finset.mem_univ _⟩

theorem rhoI_obsE (g : GA.Gamma (productAtlas A B).lab Finset.univ)
    (v : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) :
    GA.rhoI (productAtlas A B).lab Finset.univ g (obsE A B v) =
      obsE A B (GA.rhoI A.lab Finset.univ (univL A B g) v.1,
        GA.rhoI B.lab Finset.univ (univR A B g) v.2) := by
  funext ⟨c, hc⟩
  cases c <;> rfl

theorem prodDeform_act (g : GA.Gamma (productAtlas A B).lab Finset.univ)
    (z : ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂)) :
    deformAct (productAtlas A B) (productIndex I₁ I₂) (productIndex J₁ J₂) g
        (prodDeform A B I₁ J₁ I₂ J₂ z) =
      prodDeform A B I₁ J₁ I₂ J₂
        (deformAct A I₁ J₁ (univL A B g) z.1, deformAct B I₂ J₂ (univR A B g) z.2) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · exact rhoI_obsE A B g (z.1.val.1, z.2.val.1)
  · apply (prodChart A B J₁ J₂).injective
    change prodChart A B J₁ J₂ ((productAtlas A B).charts.act (productIndex J₁ J₂)
        (GA.gammaRes (productAtlas A B).lab (Finset.subset_univ (productIndex J₁ J₂)) g)
        ((prodChart A B J₁ J₂).symm (z.1.val.2.2, z.2.val.2.2))) =
      prodChart A B J₁ J₂ ((prodChart A B J₁ J₂).symm
        ((deformAct A I₁ J₁ (univL A B g) z.1).val.2.2,
          (deformAct B I₂ J₂ (univR A B g) z.2).val.2.2))
    rw [prodChart_act A B J₁ J₂ _
        (GA.gammaRes A.lab (Finset.subset_univ J₁) (univL A B g))
        (GA.gammaRes B.lab (Finset.subset_univ J₂) (univR A B g))
        (fun _ _ _ => HEq.rfl) (fun _ _ _ => HEq.rfl),
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rfl

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product
end
