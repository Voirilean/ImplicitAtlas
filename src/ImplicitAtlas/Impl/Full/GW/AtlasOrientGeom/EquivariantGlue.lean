import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.PosChartsOrient
import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.CoeffOrient
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero

/-!
# Step 4b: Equivariant Gluing of Signed Witness Charts on `Vertical.smoothPart`

Given witness charts `P` with differentiable transitions and a locally constant, transition-compatible,
`T_R`-equivariant sign function `σ`, constructs a small model `(Y, h)` and explicit continuous
orientation `f` (handling both `k = 0` and `k = n + 1`) satisfying the exact `AN.SingHom.relMap`
equivariance equation, and combines it with `exists_coeff_equivariant_orient`.
-/

noncomputable section

open scoped Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Equivariant gluing of signed charts on `S ⊆ R` to a continuous orientation `f_ℤ` on `h '' S`
intertwining every chart-transporting homeomorphism `T_R` with multiplication by `ε : ℤˣ`. -/
theorem equivariant_glue_base {R : Type*} [TopologicalSpace R] [T2Space R] [Small.{0} R]
    (S : Set R) {k : ℕ} (P : PartialHomeomorph R (Par k) → R → Prop)
    (ha : ∀ x ∈ S, ∃ (e : PartialHomeomorph R (Par k)) (N : Set R),
      IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, z ∈ S ∧ P e z)
    (hmem : ∀ e z, P e z → z ∈ e.source)
    (hb : ∀ e e' z, P e z → P e' z → ∃ L : Par k →L[ℝ] Par k,
      HasFDerivAt (fun v => e' (e.symm v)) L (e z) ∧ LinearMap.det L.toLinearMap ≠ 0)
    (σ : PartialHomeomorph R (Par k) → R → ℤˣ)
    (hσ : ∀ e e' z (L : Par k →L[ℝ] Par k), P e z → P e' z →
      HasFDerivAt (fun v => e' (e.symm v)) L (e z) →
      0 < ((σ e z : ℤ) : ℝ) * ((σ e' z : ℤ) : ℝ) * LinearMap.det L.toLinearMap)
    (hσc : ∀ e x, P e x → ∀ᶠ z in 𝓝 x, P e z → σ e z = σ e x) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (h : R ≃ₜ Y)
      (f : ∀ x : ↥(h '' S), ℤ ≃ₗ[ℤ] Vertical.localLine k x.val),
      Vertical.continuousOrientation k (h '' S) f ∧
      ∀ (T_R : R ≃ₜ R) (ε : ℤˣ)
        (_ : ∀ e z, P e z → P (T_R.symm.toPartialHomeomorph.trans e) (T_R z))
        (_ : ∀ e z, P e z → σ (T_R.symm.toPartialHomeomorph.trans e) (T_R z) = ε * σ e z)
        (T : C(Y, Y)) (_ : ∀ y : Y, h.symm (T y) = T_R (h.symm y))
        (x : ↥(h '' S)) (hx' : T x.val ∈ h '' S)
        (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
        (v : ℤ),
        AN.SingHom.relMap T hmapsY k (f x v) = f ⟨T x.val, hx'⟩ ((ε : ℤ) * v) := by
  classical
  let Y : Type := Shrink.{0} R
  letI : TopologicalSpace Y := TopologicalSpace.coinduced (equivShrink R) inferInstance
  let h : R ≃ₜ Y :=
    { toEquiv := equivShrink R
      continuous_toFun := continuous_coinduced_rng
      continuous_invFun := by
        rw [continuous_coinduced_dom]
        change Continuous (fun x : R => (equivShrink R).symm (equivShrink R x))
        simpa using continuous_id }
  haveI : T2Space Y := h.t2Space
  have hSopen : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨_, N, hNo, hxN, hN⟩ := ha x hx
    exact Filter.mem_of_superset (hNo.mem_nhds hxN) fun z hz => (hN z hz).1
  choose ec N hNo hxN hN using fun x : ↥S => ha x.val x.2
  have hwit : ∀ x : ↥S, P (ec x) x.val := fun x => (hN x x.val (hxN x)).2
  let p : ↥(h '' S) → ↥S := fun y =>
    ⟨h.symm y.val, by obtain ⟨z, hz, hzy⟩ := y.2; rwa [← hzy, h.symm_apply_apply]⟩
  choose ρ hρ using fun x : ↥S => exists_det_equiv k (σ (ec x) x.val)
  let F : ↥(h '' S) → PartialHomeomorph Y (Par k) := fun y =>
    h.symm.toPartialHomeomorph.trans ((ec (p y)).trans (ρ (p y)).toHomeomorph.toPartialHomeomorph)
  have hsrc : ∀ (y : ↥(h '' S)) (z : Y), h.symm z ∈ (ec (p y)).source → z ∈ (F y).source :=
    fun _ _ hz => by simpa [F] using hz
  have hFsrc : ∀ y : ↥(h '' S), y.val ∈ (F y).source :=
    fun y => hsrc y _ (hmem _ _ (hwit (p y)))
  cases k with
  | zero =>
    let f : ∀ y : ↥(h '' S), ℤ ≃ₗ[ℤ] Vertical.localLine 0 y.val := fun y =>
      (scaleUnit (σ (ec (p y)) (p y).val)).trans
        (equiv0 y.val (isOpen_singleton_of_chart0 y.val (F y) (hFsrc y)))
    refine ⟨Y, inferInstance, h, f, ?_, ?_⟩
    · intro x v
      refine ⟨{x.val}, isOpen_singleton_of_chart0 x.val (F x) (hFsrc x), rfl,
        Set.singleton_subset_iff.mpr x.2,
        Finsupp.single (⟨fun _ => x.val, continuous_const⟩ : AN.SingHom.Simplex 0 Y)
          ((σ (ec (p x)) (p x).val : ℤ) * v),
        by simp [AN.SingHom.relCycles, AN.SingHom.boundary], fun y hy => ?_⟩
      have hyx : y = x := Subtype.ext (Set.mem_singleton_iff.mp hy)
      rw [hyx]
      exact ⟨by simp [AN.SingHom.relCycles, AN.SingHom.boundary],
        (equiv0_apply x.val (isOpen_singleton_of_chart0 x.val (F x) (hFsrc x))
          ((σ (ec (p x)) (p x).val : ℤ) * v)).symm⟩
    · intro T_R ε hP_act hσ_act T hT x hx' hmapsY v
      let x' : ↥(h '' S) := ⟨T x.val, hx'⟩
      have hpx' : (p x').val = T_R (p x).val := hT x.val
      let e₁ := T_R.symm.toPartialHomeomorph.trans (ec (p x))
      have hw₁ : P e₁ (p x').val := hpx' ▸ hP_act (ec (p x)) (p x).val (hwit (p x))
      have hw₂ : P (ec (p x')) (p x').val := hwit (p x')
      obtain ⟨L, hL, _⟩ := hb e₁ (ec (p x')) (p x').val hw₁ hw₂
      haveI : Subsingleton (Par 0) := Module.finrank_zero_iff (R := ℝ).mp (by simp [Par])
      have hdetL : LinearMap.det L.toLinearMap = 1 := by
        rw [Subsingleton.elim L.toLinearMap LinearMap.id, LinearMap.det_id]
      have hpos := hσ e₁ (ec (p x')) (p x').val L hw₁ hw₂ hL
      rw [hdetL, mul_one] at hpos
      have hsig_eq : σ e₁ (p x').val = σ (ec (p x')) (p x').val := units_eq_of_pos_mul hpos
      have hsig_act : σ e₁ (p x').val = ε * σ (ec (p x)) (p x).val := by
        rw [hpx']; exact hσ_act (ec (p x)) (p x).val (hwit (p x))
      have hcoeff : (σ (ec (p x)) (p x).val : ℤ) * v =
          (σ (ec (p x')) (p x').val : ℤ) * ((ε : ℤ) * v) := by
        rw [← hsig_eq, hsig_act, Units.val_mul]
        calc (σ (ec (p x)) (p x).val : ℤ) * v
            = ((ε : ℤ) * (ε : ℤ)) * ((σ (ec (p x)) (p x).val : ℤ) * v) := by
              rw [units_sq_int, one_mul]
          _ = (ε : ℤ) * (σ (ec (p x)) (p x).val : ℤ) * ((ε : ℤ) * v) := by ring
      change AN.SingHom.relMap T hmapsY 0
          (equiv0 x.val (isOpen_singleton_of_chart0 x.val (F x) (hFsrc x))
            ((σ (ec (p x)) (p x).val : ℤ) * v)) =
        equiv0 (T x.val) (isOpen_singleton_of_chart0 (T x.val) (F x') (hFsrc x'))
          ((σ (ec (p x')) (p x').val : ℤ) * ((ε : ℤ) * v))
      rw [equiv0_apply, equiv0_apply, AN.SingHom.relMap_relClass, hcoeff]
      congr 1
      change Finsupp.mapDomain (fun s => T.comp s)
          (Finsupp.single (⟨fun _ => x.val, continuous_const⟩ : AN.SingHom.Simplex 0 Y) _) = _
      rw [Finsupp.mapDomain_single]; rfl
  | succ n =>
    let f := explicitOrientSucc (h '' S) n F hFsrc
    refine ⟨Y, inferInstance, h, f, ?_, ?_⟩
    · refine explicitOrientSucc_continuous (h '' S) (h.isOpenMap _ hSopen) n F hFsrc (fun x => ?_)
      obtain ⟨x0, hx0⟩ : ∃ z, p x = z := ⟨_, rfl⟩
      obtain ⟨V0, hV0, hV0o, hxV0⟩ := mem_nhds_iff.1 (hσc (ec x0) x0.val (hwit x0))
      refine ⟨h '' (V0 ∩ N x0), h.isOpenMap _ (hV0o.inter (hNo x0)),
        ⟨x0.val, ⟨hxV0, hxN x0⟩, by rw [← hx0]; exact h.apply_symm_apply _⟩, fun y hy => ?_⟩
      have hyV : h.symm y.val ∈ V0 ∩ N x0 := by
        obtain ⟨z, hz, hzy⟩ := hy; rw [← hzy]; simpa using hz
      obtain ⟨y0, hy0⟩ : ∃ z, p y = z := ⟨_, rfl⟩
      have hy0v : y0.val = h.symm y.val := by rw [← hy0]
      have w1 : P (ec x0) y0.val := (hN x0 _ (by rw [hy0v]; exact hyV.2)).2
      have w2 : P (ec y0) y0.val := hwit y0
      refine ⟨hsrc x _ (by rw [hx0, ← hy0v]; exact hmem _ _ w1), ?_⟩
      obtain ⟨L, hL, _⟩ := hb (ec x0) (ec y0) y0.val w1 w2
      let Dg : Par (n + 1) →L[ℝ] Par (n + 1) :=
        (ρ y0 : Par (n + 1) →L[ℝ] Par (n + 1)).comp (L.comp ((ρ x0).symm : Par (n + 1) →L[ℝ] Par (n + 1)))
      refine ⟨Dg, ?_, ?_⟩
      · have hfun : (fun v => F y ((F x).symm v)) =
            fun v => ρ y0 (ec y0 ((ec x0).symm ((ρ x0).symm v))) := by
          funext v; simp [F, hx0, hy0]
        have hpt : F x y.val = ρ x0 (ec x0 y0.val) := by simp [F, hx0, hy0v]
        rw [hfun, hpt]
        exact (ρ y0).hasFDerivAt.comp _ (HasFDerivAt.comp (g := fun w => ec y0 ((ec x0).symm w)) _
          (by simpa using hL) (ρ x0).symm.hasFDerivAt)
      · have hsame : σ (ec x0) y0.val = σ (ec x0) x0.val :=
          hV0 (show y0.val ∈ V0 by rw [hy0v]; exact hyV.1) w1
        have hpos := hσ (ec x0) (ec y0) y0.val L w1 w2 hL
        have hinv := det_symm_eq_unit (ρ x0) (hρ x0 (Nat.succ_pos n))
        have hD : LinearMap.det Dg.toLinearMap =
            ((σ (ec y0) y0.val : ℤ) : ℝ) * (LinearMap.det L.toLinearMap *
              ((σ (ec x0) x0.val : ℤ) : ℝ)) := by
          have : Dg.toLinearMap = ((ρ y0).toLinearEquiv : Par (n + 1) →ₗ[ℝ] Par (n + 1)).comp
              (L.toLinearMap.comp ((ρ x0).symm.toLinearEquiv : Par (n + 1) →ₗ[ℝ] Par (n + 1))) := rfl
          rw [this, LinearMap.det_comp, LinearMap.det_comp, hρ y0 (Nat.succ_pos n), hinv]
        rw [hsame] at hpos; rw [hD]; linarith
    · intro T_R ε hP_act hσ_act T hT x hx' hmapsY v
      let x' : ↥(h '' S) := ⟨T x.val, hx'⟩
      let T_Y : Y ≃ₜ Y := (h.symm.trans T_R).trans h
      have hTY : ∀ y : Y, T y = T_Y y := fun y => by
        apply h.symm.injective; rw [hT y]; exact (h.symm_apply_apply _).symm
      have hpx' : (p x').val = T_R (p x).val := hT x.val
      let e₁ := T_R.symm.toPartialHomeomorph.trans (ec (p x))
      have hw₁ : P e₁ (p x').val := hpx' ▸ hP_act (ec (p x)) (p x).val (hwit (p x))
      have hw₂ : P (ec (p x')) (p x').val := hwit (p x')
      obtain ⟨L, hL, hdetL⟩ := hb e₁ (ec (p x')) (p x').val hw₁ hw₂
      let F_T : PartialHomeomorph Y (Par (n + 1)) := T_Y.symm.toPartialHomeomorph.trans (F x)
      have hFTsrc : T x.val ∈ F_T.source := by
        refine ⟨trivial, ?_⟩
        change T_Y.symm (T x.val) ∈ (F x).source
        rw [hTY x.val, T_Y.symm_apply_apply]
        exact hFsrc x
      let D : Par (n + 1) →L[ℝ] Par (n + 1) :=
        (ρ (p x') : Par (n + 1) →L[ℝ] Par (n + 1)).comp
          (L.comp ((ρ (p x)).symm : Par (n + 1) →L[ℝ] Par (n + 1)))
      have hD_deriv : HasFDerivAt (fun w => F x' (F_T.symm w)) D (F_T (T x.val)) := by
        have hfun : (fun w => F x' (F_T.symm w)) =
            fun w => ρ (p x') (ec (p x') (e₁.symm ((ρ (p x)).symm w))) := by
          funext w; simp [F, F_T, e₁, T_Y]
        have hpt : F_T (T x.val) = ρ (p x) (e₁ (p x').val) := by
          change ρ (p x) (ec (p x) (h.symm (T_Y.symm (T x.val)))) =
            ρ (p x) (ec (p x) (T_R.symm (h.symm (T x.val))))
          rw [hTY x.val, T_Y.symm_apply_apply]
          simp [T_Y]
        rw [hfun, hpt]
        exact (ρ (p x')).hasFDerivAt.comp _ (HasFDerivAt.comp
          (g := fun w => ec (p x') (e₁.symm w)) _ (by simpa using hL) (ρ (p x)).symm.hasFDerivAt)
      have hinv := det_symm_eq_unit (ρ (p x)) (hρ (p x) (Nat.succ_pos n))
      have hdetD : LinearMap.det D.toLinearMap =
          ((σ (ec (p x')) (p x').val : ℤ) : ℝ) * (LinearMap.det L.toLinearMap *
            ((σ (ec (p x)) (p x).val : ℤ) : ℝ)) := by
        have : D.toLinearMap = ((ρ (p x')).toLinearEquiv : Par (n + 1) →ₗ[ℝ] Par (n + 1)).comp
            (L.toLinearMap.comp ((ρ (p x)).symm.toLinearEquiv : Par (n + 1) →ₗ[ℝ] Par (n + 1))) := rfl
        rw [this, LinearMap.det_comp, LinearMap.det_comp, hρ (p x') (Nat.succ_pos n), hinv]
      have hdetD_ne : LinearMap.det D.toLinearMap ≠ 0 := by
        rw [hdetD]
        exact mul_ne_zero (units_coe_ne_zero _) (mul_ne_zero hdetL (units_coe_ne_zero _))
      have hdetD_sign : detSign (LinearMap.det D.toLinearMap) = ε := by
        have hpos := hσ e₁ (ec (p x')) (p x').val L hw₁ hw₂ hL
        have hsig_act : σ e₁ (p x').val = ε * σ (ec (p x)) (p x).val := by
          rw [hpx']; exact hσ_act (ec (p x)) (p x).val (hwit (p x))
        rw [hsig_act, Units.val_mul, Int.cast_mul] at hpos
        refine detSign_eq_of_pos_mul ?_
        rw [hdetD]; linarith
      apply (anRelEquivHa n ({T x.val}ᶜ)).injective
      apply (chartEquiv (F x') (T x.val) (hFsrc x')).injective
      rw [anRelEquivHa_relMap n T hmapsY (f x v),
        chartEquiv_eq_detSign F_T (F x') (T x.val) hFTsrc (hFsrc x') D hD_deriv hdetD_ne,
        hdetD_sign, explicitOrientSucc_eval (h '' S) n F hFsrc x' ((ε : ℤ) * v)]
      have hmapsTY : Set.MapsTo (⟨T_Y, T_Y.continuous⟩ : C(Y, Y)) ({x.val}ᶜ) ({T_Y x.val}ᶜ) :=
        fun y hy h0 => hy (T_Y.injective h0)
      have hcomp_TY : chartEquiv F_T (T x.val) hFTsrc
          (HA.pointMap ℤ x.val (T x.val) (n + 1) T hmapsY (anRelEquivHa n ({x.val}ᶜ) (f x v))) =
          chartEquiv (F x) x.val (hFsrc x) (anRelEquivHa n ({x.val}ᶜ) (f x v)) := by
        have hTyx : T x.val = T_Y x.val := hTY x.val
        revert hFTsrc hmapsY
        rw [hTyx]
        intro hmapsY hFTsrc
        rw [pointMap_congr ℤ x.val (T_Y x.val) (n + 1) T ⟨T_Y, T_Y.continuous⟩ hTY hmapsY hmapsTY]
        exact chartEquiv_comp_homeo T_Y (F x) x.val (hFsrc x) hFTsrc hmapsTY _
      rw [hcomp_TY, explicitOrientSucc_eval (h '' S) n F hFsrc x v]
      change (ε : ℤ) • (modelEquiv (n + 1)).toAddEquiv v =
        (modelEquiv (n + 1)).toAddEquiv ((ε : ℤ) * v)
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_id]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
