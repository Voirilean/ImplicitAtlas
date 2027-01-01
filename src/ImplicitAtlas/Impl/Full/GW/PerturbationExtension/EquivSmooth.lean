import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Basic
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.LocalForm

/-!
# Weighted `Γ`-averaged vertical forms and smoothness (Pardon Lemma 9.2.9)

Defines the top-level weighted average `weightedAvgForm` of finitely many vertical forms
under the `Γ`-action, and proves its `(j, J)`-antilinearity, `AN.IsSmoothVerticalForm`,
and vanishing near `F.regularᶜ ∪ F.markedLocus`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {J : TameJ W} {g n r : ℕ}

/-- A `0`-pointed vertical form depends only on the curve point `p.val.2` and tangent vector
`v.val`, not on the empty tuple `p.val.1` or membership proofs. -/
theorem verticalForm_congr_pt {F : ThickeningFamily g n r}
    (η : AN.VerticalForms F.F 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    {p₁ p₂ : {p : (Fin 0 → F.C) × F.C //
      F.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) p.1 p.2}}
    (hc : p₁.val.2 = p₂.val.2) (x : X)
    (v₁ : F.vertical p₁.val.2) (v₂ : F.vertical p₂.val.2) (hv : v₁.val = v₂.val) :
    η p₁ x v₁ = η p₂ x v₂ := by
  have hp : p₁ = p₂ := by
    apply Subtype.ext
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · exact hc
  subst hp
  congr 1
  exact Subtype.ext hv

/-- Weighted `Γ`-average of `m` vertical forms `forms : Fin m → AN.VerticalForms ...` with
scalar weights `w : F.Γ → Fin m → ℝ`. -/
def weightedAvgForm (F : ThickeningFamily g n r) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (w : F.Γ → Fin m → ℝ) :
    AN.VerticalForms F.F 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X :=
  fun p x =>
    { toFun := fun v =>
        ∑ γ : F.Γ, ∑ k : Fin m,
          w γ k • forms k (F.atRegular (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1))
            x (F.actVertical γ⁻¹ p.val.2 v)
      map_add' := fun v₁ v₂ => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => ?_
        have hlin : F.actVertical γ⁻¹ p.val.2 (v₁ + v₂) =
            F.actVertical γ⁻¹ p.val.2 v₁ + F.actVertical γ⁻¹ p.val.2 v₂ := by
          apply Subtype.ext; exact map_add _ v₁.val v₂.val
        rw [hlin, map_add, smul_add]
      map_smul' := fun t v => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => ?_
        have hlin : F.actVertical γ⁻¹ p.val.2 (t • v) = t • F.actVertical γ⁻¹ p.val.2 v := by
          apply Subtype.ext; exact map_smul _ t v.val
        rw [hlin, map_smul, smul_comm] }

@[simp]
theorem weightedAvgForm_apply (F : ThickeningFamily g n r) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (w : F.Γ → Fin m → ℝ)
    (p : {p : (Fin 0 → F.C) × F.C //
      F.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) p.1 p.2})
    (x : X) (v : F.vertical p.val.2) :
    weightedAvgForm F forms w p x v =
      ∑ γ : F.Γ, ∑ k : Fin m,
        w γ k • forms k (F.atRegular (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1))
          x (F.actVertical γ⁻¹ p.val.2 v) := rfl

/-- `weightedAvgForm` preserves `(j, J)`-antilinearity. -/
theorem weightedAvgForm_antilinear (F : ThickeningFamily g n r) (J : TameJ W) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (hanti : ∀ k p x v,
      forms k p x (F.geom.j p.val.2 p.property.1 v) = -J.ac.endo x (forms k p x v))
    (w : F.Γ → Fin m → ℝ) (p : {p : (Fin 0 → F.C) × F.C //
      F.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) p.1 p.2})
    (x : X) (v : F.vertical p.val.2) :
    weightedAvgForm F forms w p x (F.geom.j p.val.2 p.property.1 v) =
      -J.ac.endo x (weightedAvgForm F forms w p x v) := by
  simp only [weightedAvgForm_apply, map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => ?_
  have hk : forms k (F.atRegular (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1)) x
      (F.geom.j (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1) (F.actVertical γ⁻¹ p.val.2 v)) =
      -J.ac.endo x (forms k (F.atRegular (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1)) x
        (F.actVertical γ⁻¹ p.val.2 v)) :=
    hanti k (F.atRegular (γ⁻¹ • p.val.2) (F.act_regular γ⁻¹ _ p.property.1)) x
      (F.actVertical γ⁻¹ p.val.2 v)
  rw [actVertical_j F γ⁻¹ p.val.2 p.property.1 v, hk, smul_neg]

/-- `weightedAvgForm` preserves `AN.IsSmoothVerticalForm`. -/
theorem weightedAvgForm_smooth (F : ThickeningFamily g n r) (J : TameJ W) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (hsmooth : ∀ k : Fin m, letI := F.geom.total; letI := J.ac.manifold;
      AN.IsSmoothVerticalForm (forms k))
    (w : F.Γ → Fin m → ℝ) :
    letI := F.geom.total
    letI := J.ac.manifold
    AN.IsSmoothVerticalForm (weightedAvgForm F forms w) := by
  classical
  let IB := 𝓘(ℝ, BaseModel g (n + r))
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IC ∞ F.C := F.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  let M_amb := (Fin 0 → F.C) × TangentBundle IC F.C × X
  let IM_amb := (ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod IX)
  let S_dom : Set M_amb :=
    {p | F.F.InFibreProduct IB IC p.1 p.2.1.proj ∧ p.2.1.snd ∈ F.vertical p.2.1.proj}
  choose gk hgk_sm hgk_eq using hsmooth
  let actTan (γ : F.Γ) : M_amb → M_amb := fun p =>
    (p.1, tangentMap IC IC (fun c : F.C => γ⁻¹ • c) p.2.1, p.2.2)
  have hactTan_sm : ∀ γ : F.Γ, ContMDiff IM_amb IM_amb ∞ (actTan γ) := fun γ => by
    have htm : ContMDiff IC.tangent IC.tangent ∞ (tangentMap IC IC (fun c : F.C => γ⁻¹ • c)) :=
      contMDiffOn_univ.mp (by
        simpa using contMDiffOn_tangentMap_open isOpen_univ (F.actC γ⁻¹).contMDiffOn)
    exact contMDiff_fst.prod_mk
      ((htm.comp (contMDiff_fst.comp contMDiff_snd)).prod_mk (contMDiff_snd.comp contMDiff_snd))
  have hbase_X : ContMDiff IM_amb IX ∞ (fun p : M_amb => p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hmaps : ∀ γ : F.Γ, ∀ p ∈ S_dom, actTan γ p ∈ S_dom := fun γ p hp =>
    ⟨⟨F.act_regular γ⁻¹ _ hp.1.1, fun i => Fin.elim0 i⟩,
      (F.actVertical γ⁻¹ p.2.1.proj ⟨p.2.1.snd, hp.2⟩).property⟩
  let g_fn : M_amb → TangentBundle IX X := fun p =>
    ⟨p.2.2, ∑ γ : F.Γ, ∑ k : Fin m, w γ k • (gk k (actTan γ p)).2⟩
  have hterm_sm : ∀ γ ∈ (Finset.univ : Finset F.Γ), ContMDiffOn IM_amb IX.tangent ∞
      (fun p : M_amb => (⟨p.2.2, ∑ k : Fin m, w γ k • (gk k (actTan γ p)).2⟩ :
        TangentBundle IX X)) S_dom := fun γ _ => by
    refine contMDiffOn_tangent_sum Finset.univ hbase_X.contMDiffOn fun k _ => ?_
    have hcomp : ContMDiffOn IM_amb IX.tangent ∞ (fun p => gk k (actTan γ p)) S_dom :=
      (hgk_sm k).comp (hactTan_sm γ).contMDiffOn (hmaps γ)
    have hre : ContMDiffOn IM_amb IX.tangent ∞
        (fun p : M_amb => (⟨p.2.2, (gk k (actTan γ p)).2⟩ : TangentBundle IX X)) S_dom := by
      refine hcomp.congr fun p hp => ?_
      have hq := hgk_eq k p.1 (γ⁻¹ • p.2.1.proj) (hmaps γ p hp).1 p.2.2
        (F.actVertical γ⁻¹ p.2.1.proj ⟨p.2.1.snd, hp.2⟩)
      have hb : (gk k (actTan γ p)).1 = p.2.2 := congrArg Bundle.TotalSpace.proj hq
      rcases hval : gk k (actTan γ p) with ⟨x', v'⟩
      simp only [hval] at hb
      subst hb
      rfl
    exact contMDiffOn_tangent_smul contMDiffOn_const hre
  refine ⟨g_fn, contMDiffOn_tangent_sum Finset.univ hbase_X.contMDiffOn hterm_sm,
    fun pt c h x v => ?_⟩
  refine congrArg (Bundle.TotalSpace.mk x)
    (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => ?_)
  have hq := hgk_eq k pt (γ⁻¹ • c) ⟨F.act_regular γ⁻¹ c h.1, fun i => Fin.elim0 i⟩ x
    (F.actVertical γ⁻¹ c v)
  have hact : actTan γ (pt, ⟨c, v.val⟩, x) =
      (pt, ⟨γ⁻¹ • c, (F.actVertical γ⁻¹ c v).val⟩, x) := rfl
  have hq2 : (gk k (actTan γ (pt, ⟨c, v.val⟩, x))).2 =
      forms k ⟨(pt, γ⁻¹ • c), ⟨F.act_regular γ⁻¹ c h.1, fun i => Fin.elim0 i⟩⟩ x
        (F.actVertical γ⁻¹ c v) := by
    rw [hact, hq]
  rw [hq2]
  congr 1
  refine verticalForm_congr_pt (forms k) ?_ x _ _ ?_
  · rfl
  · rfl

/-- `weightedAvgForm` vanishes on a `Γ`-invariant open neighborhood of
`F.regularᶜ ∪ F.markedLocus`. -/
theorem weightedAvgForm_away (F : ThickeningFamily g n r) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (haway : ∀ k : Fin m, ∃ U : Set F.C, IsOpen U ∧ F.regularᶜ ∪ F.markedLocus ⊆ U ∧
      ∀ z (hz : z ∈ F.regular), z ∈ U → ∀ x, forms k (F.atRegular z hz) x = 0) :
    ∃ U : Set F.C, IsOpen U ∧ F.regularᶜ ∪ F.markedLocus ⊆ U ∧
      ∀ w z (hz : z ∈ F.regular), z ∈ U → ∀ x,
        weightedAvgForm F forms w (F.atRegular z hz) x = 0 := by
  classical
  choose Uk hUk_open hUk_sub hUk_zero using haway
  let U₀ : Set F.C := ⋂ k : Fin m, Uk k
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hUk_open
  have hU₀_sub : F.regularᶜ ∪ F.markedLocus ⊆ U₀ := subset_iInter hUk_sub
  let U : Set F.C := ⋂ γ : F.Γ, (fun c : F.C => γ⁻¹ • c) ⁻¹' U₀
  refine ⟨U, isOpen_iInter_of_finite fun γ => hU₀_open.preimage (F.actC γ⁻¹).continuous, ?_, ?_⟩
  · intro c hc
    refine mem_iInter.mpr fun γ => hU₀_sub ?_
    rcases hc with hnr | hmk
    · exact Or.inl fun hreg => hnr (by simpa using F.act_regular γ _ hreg)
    · exact Or.inr (smul_mem_markedLocus F γ⁻¹ hmk)
  · intro w z hz hzU x
    ext v
    simp only [weightedAvgForm_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ => ?_
    have hzγ : γ⁻¹ • z ∈ Uk k := mem_iInter.mp (mem_iInter.mp hzU γ) k
    have h0 := hUk_zero k (γ⁻¹ • z) (F.act_regular γ⁻¹ z hz) hzγ x
    change w γ k • forms k (F.atRegular (γ⁻¹ • z) (F.act_regular γ⁻¹ z hz)) x _ = 0
    rw [h0, LinearMap.zero_apply, smul_zero]

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
