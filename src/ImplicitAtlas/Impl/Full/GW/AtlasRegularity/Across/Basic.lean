import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Comparison
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Geometry

/-!
# Pardon B.13: Unique extension of an orientation across the nodal locus

Proves `ImplicitAtlas.Full.GW.AtlasRegularityStages.Across`: on a Hausdorff space `Y` covered by
normal-crossing charts `NormalAt S m y`, every continuous orientation on `S` extends uniquely to a
continuous orientation on all of `Y`.
-/

open Set Topology TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Basic

/-- Local continuity predicate at a point `y : Y` for a family of isomorphisms `F`. -/
private def IsContinuousAt {Y : Type} [TopologicalSpace Y] {L : Type} [AddCommGroup L]
    (m : ℕ) (F : ∀ y : Y, L ≃ₗ[ℤ] localLine m y) (y : Y) : Prop :=
  ∀ v : L, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∃ c : AN.SingHom.Chain m Y, c ∈ AN.SingHom.relCycles Uᶜ m ∧
      ∀ z ∈ U, ∃ h : c ∈ AN.SingHom.relCycles ({z}ᶜ) m, AN.SingHom.relClass c h = F z v

/-- Two continuous local orientations in positive degree `k + 1` that agree on the dense smooth
locus `S` agree everywhere. -/
private theorem eq_of_agree_on_smooth {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} {L : Type} [AddCommGroup L] {k : ℕ}
    (hN : ∀ y : Y, NormalAt S (k + 1) y)
    {F₁ F₂ : ∀ y : Y, L ≃ₗ[ℤ] localLine (k + 1) y}
    (hC₁ : ∀ y, IsContinuousAt (k + 1) F₁ y)
    (hC₂ : ∀ y, IsContinuousAt (k + 1) F₂ y)
    (hS : ∀ x : ↥S, F₁ x.1 = F₂ x.1) :
    F₁ = F₂ := by
  haveI : LocallyCompactSpace Y := locallyCompactSpace_of_normalAt hN
  have hE := eucCharts_of_normalAt hN
  have hDense := dense_of_normalAt hN
  funext y
  ext v
  obtain ⟨U₁, hU₁, hyU₁, c₁, hc₁, hrep₁⟩ := hC₁ y v
  obtain ⟨U₂, hU₂, hyU₂, c₂, hc₂, hrep₂⟩ := hC₂ y v
  let U : Opens Y := ⟨U₁ ∩ U₂, hU₁.inter hU₂⟩
  have hyU : y ∈ U := ⟨hyU₁, hyU₂⟩
  obtain ⟨W, hWU, hyW, hWgood⟩ := exists_good (R := ℤ) (n := k + 1) hE y U hyU
  have hc₁W : c₁ ∈ AN.SingHom.relCycles W.1ᶜ (k + 1) :=
    relCycles_mono (compl_subset_compl.mpr fun z hz => (hWU hz).1) (k + 1) hc₁
  have hc₂W : c₂ ∈ AN.SingHom.relCycles W.1ᶜ (k + 1) :=
    relCycles_mono (compl_subset_compl.mpr fun z hz => (hWU hz).2) (k + 1) hc₂
  obtain ⟨s₁, hs₁⟩ := sectionOfCycle k W hc₁W
  obtain ⟨s₂, hs₂⟩ := sectionOfCycle k W hc₂W
  have hWne : (W.1 ∩ S).Nonempty := (dense_iff_inter_open.mp hDense) W.1 W.2 ⟨y, hyW⟩
  obtain ⟨x, hxW, hxS⟩ := hWne
  have heq_x : evP ℤ (k + 1) W x hxW s₁ = evP ℤ (k + 1) W x hxW s₂ := by
    rw [hs₁ x hxW, hs₂ x hxW]
    obtain ⟨h₁, h₁eq⟩ := hrep₁ x (hWU hxW).1
    obtain ⟨h₂, h₂eq⟩ := hrep₂ x (hWU hxW).2
    rw [h₁eq, h₂eq, hS ⟨x, hxS⟩]
  have hs_eq : s₁ = s₂ := (hWgood x hxW).injective heq_x
  have heq_y : evP ℤ (k + 1) W y hyW s₁ = evP ℤ (k + 1) W y hyW s₂ := congrArg _ hs_eq
  rw [hs₁ y hyW, hs₂ y hyW] at heq_y
  obtain ⟨h₁y, h₁yeq⟩ := hrep₁ y hyU₁
  obtain ⟨h₂y, h₂yeq⟩ := hrep₂ y hyU₂
  rw [h₁yeq, h₂yeq] at heq_y
  exact (anRelEquivHa k ({y}ᶜ)).injective heq_y

/-- Local extension of `f` on an open neighbourhood `V` of `y` with `V ∩ S` nonempty and
connected. -/
private lemma smul_eq_of_module (M : Type*) [AddCommGroup M]
    (m₁ m₂ : Module ℤ M) (r : ℤ) (x : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M (@SMulZeroClass.toSMul ℤ M _
      (@SMulWithZero.toSMulZeroClass ℤ M _ _ (@MulActionWithZero.toSMulWithZero ℤ M _ _
        (@Module.toMulActionWithZero ℤ M _ _ m₁))))) r x =
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M (@SMulZeroClass.toSMul ℤ M _
      (@SMulWithZero.toSMulZeroClass ℤ M _ _ (@MulActionWithZero.toSMulWithZero ℤ M _ _
        (@Module.toMulActionWithZero ℤ M _ _ m₂))))) r x := by
  let f₁ : ℤ →+ M :=
    { toFun := fun a => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m₁.toSMul) a x
      map_zero' := add_left_eq_self.mp (@add_smul ℤ M _ _ m₁ 0 0 x).symm
      map_add' := fun a b => @add_smul ℤ M _ _ m₁ a b x }
  let f₂ : ℤ →+ M :=
    { toFun := fun a => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m₂.toSMul) a x
      map_zero' := add_left_eq_self.mp (@add_smul ℤ M _ _ m₂ 0 0 x).symm
      map_add' := fun a b => @add_smul ℤ M _ _ m₂ a b x }
  have h : f₁ = f₂ := AddMonoidHom.ext_int (by
    change @HSMul.hSMul ℤ M M (@instHSMul ℤ M m₁.toSMul) 1 x =
      @HSMul.hSMul ℤ M M (@instHSMul ℤ M m₂.toSMul) 1 x
    rw [@one_smul ℤ M _ m₁.toMulAction x, @one_smul ℤ M _ m₂.toMulAction x])
  exact DFunLike.congr_fun h r

private theorem local_extension {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} {L : Type} [AddCommGroup L] {k : ℕ}
    (hN : ∀ y : Y, NormalAt S (k + 1) y)
    (f : ∀ x : ↥S, L ≃ₗ[ℤ] localLine (k + 1) x.1)
    (hf : continuousOrientation (k + 1) S f)
    (y : Y) :
    ∃ V : Opens Y, y ∈ V ∧
      ∃ F_V : ∀ z : Y, z ∈ V → (L ≃ₗ[ℤ] localLine (k + 1) z),
        (∀ x : ↥S, ∀ hx : x.1 ∈ V, F_V x.1 hx = f x) ∧
        (∀ z (_ : z ∈ V), ∀ v : L,
          ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ hUV : U ⊆ V.1,
            ∃ c : AN.SingHom.Chain (k + 1) Y, c ∈ AN.SingHom.relCycles Uᶜ (k + 1) ∧
              ∀ w (hw : w ∈ U),
                ∃ h : c ∈ AN.SingHom.relCycles ({w}ᶜ) (k + 1),
                  AN.SingHom.relClass c h = F_V w (hUV hw) v) := by
  haveI : LocallyCompactSpace Y := locallyCompactSpace_of_normalAt hN
  have hE := eucCharts_of_normalAt hN
  obtain ⟨W, _, hyW, hWgood⟩ := exists_good (R := ℤ) (n := k + 1) hE y ⊤ trivial
  obtain ⟨σ, hσ⟩ := exists_frame (R := ℤ) (n := k + 1) hE W hWgood y hyW
  obtain ⟨Vset, hVopen, hyV, hVW, hVSconn⟩ := exists_connected_smooth_nbhd hN y W.2 hyW
  let V : Opens Y := ⟨Vset, hVopen⟩
  -- Local trivialization `e_σ z : ℤ ≃ₗ[ℤ] localLine (k + 1) z` for `z ∈ V`
  let e_σ : ∀ z : Y, z ∈ V → (ℤ ≃ₗ[ℤ] localLine (k + 1) z) := fun z hz =>
    (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℤ _ (evP ℤ (k + 1) W z (hVW hz) σ))
      (by
        convert hσ z (hVW hz) using 1
        funext r
        rw [LinearMap.toSpanSingleton_apply]
        exact smul_eq_of_module _ _ _ r _)).trans (anRelEquivHa k ({z}ᶜ)).symm
  -- Compare `f` with `e_σ` on `V ∩ S`
  let g : ∀ x : ↥(V.1 ∩ S), (L ≃ₗ[ℤ] ℤ) := fun x =>
    (f ⟨x.1, x.2.2⟩).trans (e_σ x.1 x.2.1).symm
  -- For each `v : L`, `x ↦ g x v` is locally constant on `V ∩ S`
  have hg_lc : ∀ v : L, IsLocallyConstant (fun x : ↥(V.1 ∩ S) => g x v) := by
    intro v
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨U₁, hU₁, hxU₁, hU₁S, c₁, hc₁, hrep₁⟩ := hf ⟨x.1, x.2.2⟩ v
    let U₂ : Opens Y := ⟨U₁ ∩ V.1, hU₁.inter V.2⟩
    have hxU₂ : x.1 ∈ U₂ := ⟨hxU₁, x.2.1⟩
    have hU₂W : U₂ ≤ W := fun z hz => hVW hz.2
    have hc₁U₂ : c₁ ∈ AN.SingHom.relCycles U₂.1ᶜ (k + 1) :=
      relCycles_mono (compl_subset_compl.mpr Set.inter_subset_left) (k + 1) hc₁
    obtain ⟨s₁, hs₁⟩ := sectionOfCycle k U₂ hc₁U₂
    obtain ⟨U₃, hU₃U₂, hxU₃, r, hr⟩ := frame_coeff (R := ℤ) (n := k + 1) hE W σ hσ U₂ hU₂W s₁ x.1 hxU₂
    have hmem : {z : ↥(V.1 ∩ S) | z.1 ∈ U₃.1} ∈ 𝓝 x :=
      (U₃.2.preimage continuous_subtype_val).mem_nhds hxU₃
    have hval : ∀ z : ↥(V.1 ∩ S), z.1 ∈ U₃.1 → g z v = r := by
      intro z hzU₃
      have h1 := hr z.1 hzU₃
      rw [hs₁ z.1 (hU₃U₂ hzU₃)] at h1
      obtain ⟨hcz, hcz_eq⟩ := hrep₁ ⟨z.1, z.2.2⟩ (hU₃U₂ hzU₃).1
      rw [hcz_eq] at h1
      have h2 : e_σ z.1 z.2.1 r = f ⟨z.1, z.2.2⟩ v := by
        apply (anRelEquivHa k ({z.1}ᶜ)).injective
        change anRelEquivHa k ({z.1}ᶜ) ((anRelEquivHa k ({z.1}ᶜ)).symm
          (LinearMap.toSpanSingleton ℤ _ (evP ℤ (k + 1) W z.1 (hVW z.2.1) σ) r)) = _
        rw [LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply]
        exact (smul_eq_of_module _ _ _ r _).trans h1.symm
      change (e_σ z.1 z.2.1).symm (f ⟨z.1, z.2.2⟩ v) = r
      rw [← h2, LinearEquiv.symm_apply_apply]
    filter_upwards [hmem] with z hz
    rw [hval z hz, hval x hxU₃]
  -- Since `V ∩ S` is nonempty and connected, `g` is constant on `V ∩ S`
  obtain ⟨x₀, hx₀V, hx₀S⟩ := hVSconn.nonempty
  haveI : PreconnectedSpace ↥(V.1 ∩ S) := isPreconnected_iff_preconnectedSpace.mp hVSconn.isPreconnected
  let φ : L ≃ₗ[ℤ] ℤ := g ⟨x₀, hx₀V, hx₀S⟩
  have hg_const : ∀ x : ↥(V.1 ∩ S), g x = φ := by
    intro x
    ext v
    exact (hg_lc v).apply_eq_of_preconnectedSpace x ⟨x₀, hx₀V, hx₀S⟩
  -- Define `F_V z := φ.trans (e_σ z)`
  let F_V : ∀ z : Y, z ∈ V → (L ≃ₗ[ℤ] localLine (k + 1) z) := fun z hz => φ.trans (e_σ z hz)
  refine ⟨V, hyV, F_V, ?_, ?_⟩
  · intro x hxV
    have hgx := hg_const ⟨x.1, hxV, x.2⟩
    ext v
    change e_σ x.1 hxV (φ v) = f x v
    rw [← hgx]
    exact (e_σ x.1 hxV).apply_symm_apply (f x v)
  · intro z hzV v
    obtain ⟨Kset, hKcomp, hzKint, hKsub⟩ := exists_compact_subset V.2 hzV
    let K : KSet Y := ⟨Kset, hKcomp⟩
    have hKW : K.1 ⊆ W.1 := hKsub.trans hVW
    obtain ⟨c_σ, hc_σ, hc_rep⟩ := cycleOfSection k W σ K hKW
    let U : Set Y := interior Kset
    have hUK : U ⊆ Kset := interior_subset
    have hUopen : IsOpen U := isOpen_interior
    have hzU : z ∈ U := hzKint
    have hUV : U ⊆ V.1 := hUK.trans hKsub
    let c : AN.SingHom.Chain (k + 1) Y := (φ v) • c_σ
    have hc : c ∈ AN.SingHom.relCycles Uᶜ (k + 1) :=
      Submodule.smul_mem _ (φ v) (relCycles_mono (compl_subset_compl.mpr hUK) (k + 1) hc_σ)
    refine ⟨U, hUopen, hzU, hUV, c, hc, fun w hw => ?_⟩
    have hwK : w ∈ K.1 := hUK hw
    have hcw : c ∈ AN.SingHom.relCycles ({w}ᶜ) (k + 1) :=
      relCycles_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hw)) (k + 1) hc
    refine ⟨hcw, ?_⟩
    apply (anRelEquivHa k ({w}ᶜ)).injective
    have h1 : AN.SingHom.relClass c hcw =
        (φ v) • AN.SingHom.relClass c_σ
          (relCycles_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hwK)) (k + 1) hc_σ) :=
      rfl
    rw [h1, map_smul, hc_rep w hwK]
    change (φ v) • evP ℤ (k + 1) W w (hVW (hUV hw)) σ =
      anRelEquivHa k ({w}ᶜ) ((anRelEquivHa k ({w}ᶜ)).symm
        (LinearMap.toSpanSingleton ℤ _ (evP ℤ (k + 1) W w (hVW (hUV hw)) σ) (φ v)))
    rw [LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply]

/-- Uniqueness on an open overlap: if `F₁` on `V₁` and `F₂` on `V₂` are both continuous and agree
with `f` on `S`, then `F₁ z = F₂ z` for all `z ∈ V₁ ∩ V₂`. -/
private theorem overlap_eq {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} {L : Type} [AddCommGroup L] {k : ℕ}
    (hN : ∀ y : Y, NormalAt S (k + 1) y)
    (f : ∀ x : ↥S, L ≃ₗ[ℤ] localLine (k + 1) x.1)
    {V₁ V₂ : Opens Y}
    {F₁ : ∀ z : Y, z ∈ V₁ → (L ≃ₗ[ℤ] localLine (k + 1) z)}
    {F₂ : ∀ z : Y, z ∈ V₂ → (L ≃ₗ[ℤ] localLine (k + 1) z)}
    (hS₁ : ∀ x : ↥S, ∀ hx : x.1 ∈ V₁, F₁ x.1 hx = f x)
    (hS₂ : ∀ x : ↥S, ∀ hx : x.1 ∈ V₂, F₂ x.1 hx = f x)
    (hC₁ : ∀ z (_ : z ∈ V₁), ∀ v : L,
      ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ hUV : U ⊆ V₁.1,
        ∃ c : AN.SingHom.Chain (k + 1) Y, c ∈ AN.SingHom.relCycles Uᶜ (k + 1) ∧
          ∀ w (hw : w ∈ U),
            ∃ h : c ∈ AN.SingHom.relCycles ({w}ᶜ) (k + 1),
              AN.SingHom.relClass c h = F₁ w (hUV hw) v)
    (hC₂ : ∀ z (_ : z ∈ V₂), ∀ v : L,
      ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ hUV : U ⊆ V₂.1,
        ∃ c : AN.SingHom.Chain (k + 1) Y, c ∈ AN.SingHom.relCycles Uᶜ (k + 1) ∧
          ∀ w (hw : w ∈ U),
            ∃ h : c ∈ AN.SingHom.relCycles ({w}ᶜ) (k + 1),
              AN.SingHom.relClass c h = F₂ w (hUV hw) v)
    (z : Y) (hz₁ : z ∈ V₁) (hz₂ : z ∈ V₂) :
    F₁ z hz₁ = F₂ z hz₂ := by
  haveI : LocallyCompactSpace Y := locallyCompactSpace_of_normalAt hN
  have hE := eucCharts_of_normalAt hN
  have hDense := dense_of_normalAt hN
  ext v
  obtain ⟨U₁, hU₁, hzU₁, hU₁V, c₁, hc₁, hrep₁⟩ := hC₁ z hz₁ v
  obtain ⟨U₂, hU₂, hzU₂, hU₂V, c₂, hc₂, hrep₂⟩ := hC₂ z hz₂ v
  let U : Opens Y := ⟨U₁ ∩ U₂, hU₁.inter hU₂⟩
  have hzU : z ∈ U := ⟨hzU₁, hzU₂⟩
  obtain ⟨W, hWU, hzW, hWgood⟩ := exists_good (R := ℤ) (n := k + 1) hE z U hzU
  have hc₁W : c₁ ∈ AN.SingHom.relCycles W.1ᶜ (k + 1) :=
    relCycles_mono (compl_subset_compl.mpr fun w hw => (hWU hw).1) (k + 1) hc₁
  have hc₂W : c₂ ∈ AN.SingHom.relCycles W.1ᶜ (k + 1) :=
    relCycles_mono (compl_subset_compl.mpr fun w hw => (hWU hw).2) (k + 1) hc₂
  obtain ⟨s₁, hs₁⟩ := sectionOfCycle k W hc₁W
  obtain ⟨s₂, hs₂⟩ := sectionOfCycle k W hc₂W
  obtain ⟨x, hxW, hxS⟩ := (dense_iff_inter_open.mp hDense) W.1 W.2 ⟨z, hzW⟩
  have heq_x : evP ℤ (k + 1) W x hxW s₁ = evP ℤ (k + 1) W x hxW s₂ := by
    rw [hs₁ x hxW, hs₂ x hxW]
    obtain ⟨h₁, h₁eq⟩ := hrep₁ x (hWU hxW).1
    obtain ⟨h₂, h₂eq⟩ := hrep₂ x (hWU hxW).2
    rw [h₁eq, h₂eq, hS₁ ⟨x, hxS⟩ _, hS₂ ⟨x, hxS⟩ _]
  have hs_eq : s₁ = s₂ := (hWgood x hxW).injective heq_x
  have heq_z : evP ℤ (k + 1) W z hzW s₁ = evP ℤ (k + 1) W z hzW s₂ := congrArg _ hs_eq
  rw [hs₁ z hzW, hs₂ z hzW] at heq_z
  obtain ⟨h₁z, h₁zeq⟩ := hrep₁ z hzU₁
  obtain ⟨h₂z, h₂zeq⟩ := hrep₂ z hzU₂
  rw [h₁zeq, h₂zeq] at heq_z
  exact (anRelEquivHa k ({z}ᶜ)).injective heq_z

theorem proved : ImplicitAtlas.Full.GW.AtlasRegularityStages.Across := by
  intro Y _ _ m S L _ hN f hf
  cases m with
  | zero =>
    have hSuniv : S = Set.univ := zero_dim_univ hN
    have hmem : ∀ y : Y, y ∈ S := fun y => hSuniv.symm ▸ Set.mem_univ y
    let F : ∀ y : Y, L ≃ₗ[ℤ] localLine 0 y := fun y => f ⟨y, hmem y⟩
    refine ⟨F, ⟨?_, fun x => rfl⟩, ?_⟩
    · intro y v
      obtain ⟨U, hU, hyU, _, c, hc, hrep⟩ := hf ⟨y, hmem y⟩ v
      refine ⟨U, hU, hyU, c, hc, fun z hz => hrep ⟨z, hmem z⟩ hz⟩
    · rintro F' ⟨_, hF'⟩
      funext y
      exact hF' ⟨y, hmem y⟩
  | succ k =>
    choose V hyV F_loc hS_loc hC_loc using fun y : Y => local_extension hN f hf y
    let F : ∀ y : Y, L ≃ₗ[ℤ] localLine (k + 1) y := fun y => F_loc y y (hyV y)
    have hF_agree_loc : ∀ y z (hz : z ∈ V y), F z = F_loc y z hz := fun y z hz =>
      overlap_eq hN f (hS_loc z) (hS_loc y) (hC_loc z) (hC_loc y) z (hyV z) hz
    have hF_cont : ∀ y, IsContinuousAt (k + 1) F y := by
      intro y v
      obtain ⟨U, hU, hyU, hUV, c, hc, hrep⟩ := hC_loc y y (hyV y) v
      refine ⟨U, hU, hyU, c, hc, fun w hw => ?_⟩
      obtain ⟨h, heq⟩ := hrep w hw
      refine ⟨h, heq.trans ?_⟩
      exact congrArg (fun e => e v) (hF_agree_loc y w (hUV hw)).symm
    have hF_S : ∀ x : ↥S, F x.1 = f x := fun x => hS_loc x.1 x (hyV x.1)
    refine ⟨F, ⟨hF_cont, hF_S⟩, ?_⟩
    rintro F' ⟨hF'C, hF'S⟩
    exact eq_of_agree_on_smooth hN hF'C hF_cont (fun x => (hF'S x).trans (hF_S x).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Basic
