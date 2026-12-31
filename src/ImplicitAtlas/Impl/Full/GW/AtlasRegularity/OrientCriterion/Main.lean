import ImplicitAtlas.Specs.Full.GW.VerticalRegularity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Comparison
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Model
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition

/-!
# Pointwise-differentiable positive-transition orientation criterion (`XT3_GW_REG_ORIENT_CRITERION`)

Assembles the `m = 0` (`Zero.lean`) and `m = k + 1` (`ModelCycle.lean`, `Transition.lean`,
`Across.Comparison`) cases to prove `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main.proved`.
-/

noncomputable section

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main

private lemma lift_supp_to_subtype {X : Type} [TopologicalSpace X] (B : Set X) (n : ℕ)
    {c : singularChain ℤ X n} (hc : c ∈ supp ℤ B n) :
    ∃ cB : singularChain ℤ (↥B) n,
      push ℤ n ⟨Subtype.val, continuous_subtype_val⟩ cB = c := by
  let inclB : C(↥B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hle : supp ℤ B n ≤ LinearMap.range (push ℤ n inclB) := by
    refine supp_le_of_single ℤ _ fun σ hσ => ?_
    let σB : C(Pt n, ↥B) := ⟨fun u => ⟨σ u, hσ ⟨u, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    exact ⟨single ℤ σB 1, push_single ℤ n inclB σB 1⟩
  exact hle hc

private lemma push_mapsTo_supp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (n : ℕ) (ψ : C(X, Y)) (hψ : Set.MapsTo ψ A B)
    {c : singularChain ℤ X n} (hc : c ∈ supp ℤ A n) :
    push ℤ n ψ c ∈ supp ℤ B n := by
  have hle : supp ℤ A n ≤ (supp ℤ B n).comap (push ℤ n ψ) := by
    refine supp_le_of_single ℤ _ fun σ hσ => ?_
    change push ℤ n ψ (single ℤ σ 1) ∈ supp ℤ B n
    rw [push_single]
    refine single_mem_supp ℤ ?_ 1
    rintro y ⟨t, rfl⟩
    exact hψ (hσ ⟨t, rfl⟩)
  exact hle hc

private def linEquivToAddEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {instM : Module ℤ M} {instN : Module ℤ N}
    (g : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ instM instN) :
    M ≃+ N :=
  { toFun := g.toFun
    invFun := g.invFun
    left_inv := g.left_inv
    right_inv := g.right_inv
    map_add' := g.map_add' }

private def chartAddEquiv {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source) :
    HA.pointH ℤ y m ≃+ HA.pointH ℤ (0 : VFC.Rn m) m :=
  linEquivToAddEquiv (chartEquiv e y hy)

private lemma smul_eq_zsmul_of_module {M : Type} [AddCommGroup M] (instM : Module ℤ M)
    (v : ℤ) (a : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M instM.toSMul) v a = SubNegMonoid.zsmul v a := by
  refine Int.induction_on v ?_ ?_ ?_
  · exact (instM.zero_smul a).trans (zero_zsmul a).symm
  · intro n ih
    have h1 : SubNegMonoid.zsmul ((n : ℤ) + 1) a = SubNegMonoid.zsmul (n : ℤ) a + a := by
      have := add_zsmul a (n : ℤ) 1
      rwa [one_zsmul] at this
    exact (instM.add_smul (n : ℤ) 1 a).trans (by rw [instM.one_smul, ih, ← h1])
  · intro n ih
    have h1 : SubNegMonoid.zsmul (-(n : ℤ) - 1) a = SubNegMonoid.zsmul (-(n : ℤ)) a - a := by
      have := sub_zsmul a (-(n : ℤ)) 1
      rw [one_zsmul, ← sub_eq_add_neg] at this
      exact this
    have h2 : @HSMul.hSMul ℤ M M (@instHSMul ℤ M instM.toSMul) (-(n : ℤ) - 1) a + a =
        @HSMul.hSMul ℤ M M (@instHSMul ℤ M instM.toSMul) (-(n : ℤ)) a := by
      have h3 := instM.add_smul (-(n : ℤ) - 1) 1 a
      rw [sub_add_cancel, instM.one_smul] at h3
      exact h3.symm
    exact (eq_sub_iff_add_eq.mpr h2).trans (by rw [ih, h1])

private lemma proved_succ {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (S : Set Y) (hS : IsOpen S) (k : ℕ)
    (e : ↥S → PartialHomeomorph Y (VFC.Rn (k + 1)))
    (hsrc : ∀ x : ↥S, x.val ∈ (e x).source)
    (htrans : ∀ x : ↥S, ∃ U : Set Y, IsOpen U ∧ x.val ∈ U ∧
      ∀ y : ↥S, y.val ∈ U → y.val ∈ (e x).source ∧
        ∃ D : VFC.Rn (k + 1) →L[ℝ] VFC.Rn (k + 1),
          HasFDerivAt (fun v => e y ((e x).symm v)) D (e x y.val) ∧
          0 < LinearMap.det D.toLinearMap) :
    ∃ f : ∀ x : ↥S, ℤ ≃ₗ[ℤ] localLine (k + 1) x.val, continuousOrientation (k + 1) S f := by
  let m := k + 1
  let f : ∀ x : ↥S, ℤ ≃ₗ[ℤ] localLine m x.val := fun x =>
    ((modelEquiv m).toAddEquiv.trans
      ((chartAddEquiv (e x) x.val (hsrc x)).symm.trans
        (anRelEquivHa k ({x.val}ᶜ)).symm.toAddEquiv)).toIntLinearEquiv
  refine ⟨f, fun x v => ?_⟩
  obtain ⟨U₁, hU₁_open, hxU₁, hU₁⟩ := htrans x
  let W : Set Y := U₁ ∩ S ∩ (e x).source
  have hW_open : IsOpen W := (hU₁_open.inter hS).inter (e x).open_source
  have hxW : x.val ∈ W := ⟨⟨hxU₁, x.2⟩, hsrc x⟩
  let O : Set (VFC.Rn m) := (e x).target ∩ (e x).symm ⁻¹' W
  have hO_open : IsOpen O := (e x).continuousOn_symm.isOpen_inter_preimage (e x).open_target hW_open
  have hxO : e x x.val ∈ O := by
    refine ⟨(e x).map_source (hsrc x), ?_⟩
    change (e x).symm (e x x.val) ∈ W
    rw [(e x).left_inv (hsrc x)]
    exact hxW
  obtain ⟨r, hr, hballO⟩ := Metric.isOpen_iff.mp hO_open (e x x.val) hxO
  obtain ⟨δ, hδ, hδr, cR, hcR_supp, hcR_bd, hcR_gen⟩ :=
    exists_small_cycle_in_ball k (e x x.val) r hr
  let B : Set (VFC.Rn m) := Metric.ball (e x x.val) r
  let inclB : C(↥B, VFC.Rn m) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨cB, hcB⟩ := lift_supp_to_subtype B m hcR_supp
  have hBt : ∀ w : ↥B, w.1 ∈ (e x).target := fun w => (hballO w.2).1
  let ψ : C(↥B, Y) :=
    ⟨fun w => (e x).symm w.1,
     (e x).continuousOn_symm.comp_continuous continuous_subtype_val hBt⟩
  let U : Set Y := (e x).source ∩ (e x) ⁻¹' Metric.ball (e x x.val) δ
  have hU_open : IsOpen U :=
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  have hxU : x.val ∈ U := ⟨hsrc x, Metric.mem_ball_self hδ⟩
  have hUW : U ⊆ W := fun z hz => by
    have hzO : e x z ∈ O := hballO (Metric.ball_subset_ball hδr hz.2)
    have hinv : (e x).symm (e x z) = z := (e x).left_inv hz.1
    have := hzO.2
    change (e x).symm (e x z) ∈ W at this
    rwa [hinv] at this
  have hUS : U ⊆ S := fun z hz => (hUW hz).1.2
  have hcB_bd : bd ℤ k cB ∈ supp ℤ (inclB ⁻¹' (Metric.ball (e x x.val) δ)ᶜ) k := by
    apply supp_comap ℤ inclB Subtype.val_injective (fun _ h => h)
    rw [← push_bd, hcB]
    exact hcR_bd
  have hψ_bd : Set.MapsTo ψ (inclB ⁻¹' (Metric.ball (e x x.val) δ)ᶜ) Uᶜ := by
    intro w hw hmem
    apply hw
    show w.1 ∈ Metric.ball (e x x.val) δ
    have h1 := hmem.2
    change e x ((e x).symm w.1) ∈ Metric.ball (e x x.val) δ at h1
    rwa [(e x).right_inv (hBt w)] at h1
  let cY : singularChain ℤ Y m := push ℤ m ψ (v • cB)
  have hcY_bd : bd ℤ k cY ∈ supp ℤ Uᶜ k := by
    show bd ℤ k (push ℤ m ψ (v • cB)) ∈ supp ℤ Uᶜ k
    rw [push_bd, map_smul, map_smul]
    exact Submodule.smul_mem _ v (push_mapsTo_supp k ψ hψ_bd hcB_bd)
  let cAN : AN.SingHom.Chain m Y := haToAnChain m cY
  have hcAN_cyc : cAN ∈ AN.SingHom.relCycles Uᶜ m := by
    show AN.SingHom.boundaryPos k (haToAnChain m cY) ∈ AN.SingHom.relChains Uᶜ k
    rw [haToAnChain_bd]
    exact haToAnChain_mem_relChains Uᶜ k hcY_bd
  refine ⟨U, hU_open, hxU, hUS, cAN, hcAN_cyc, fun y hyU => ?_⟩
  have hy_sub : Uᶜ ⊆ ({y.val}ᶜ : Set Y) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hyU)
  have hy_cyc : cAN ∈ AN.SingHom.relCycles ({y.val}ᶜ : Set Y) m :=
    relCycles_mono hy_sub m hcAN_cyc
  refine ⟨hy_cyc, ?_⟩
  have hyW : y.val ∈ W := hUW hyU
  obtain ⟨hy_src, D, hD, hdet⟩ := hU₁ y hyW.1.1
  have hchart_eq : ∀ b, chartEquiv (e y) y.val (hsrc y) b = chartEquiv (e x) y.val hy_src b :=
    chartEquiv_eq_of_pos_det (e x) (e y) y.val hy_src (hsrc y) D hD hdet
  let q : VFC.Rn m := e x y.val
  have hq_delta : q ∈ Metric.ball (e x x.val) δ := hyU.2
  have hqB : q ∈ B := Metric.ball_subset_ball hδr hq_delta
  let qB : ↥B := ⟨q, hqB⟩
  have hψq : ψ qB = y.val := (e x).left_inv hy_src
  have hψsrc : ∀ w : ↥B, ψ w ∈ (e x).source := fun w => (e x).map_target (hBt w)
  have hψm : Set.MapsTo ψ ({qB}ᶜ : Set ↥B) ({y.val}ᶜ : Set Y) := by
    intro w hw h
    apply hw
    apply Subtype.ext
    have h1 := congrArg (e x) h
    change e x ((e x).symm w.1) = e x y.val at h1
    rwa [(e x).right_inv (hBt w)] at h1
  have hcomp_m : Set.MapsTo (⟨fun w : ↥B => e x (ψ w) - q,
      ((e x).continuousOn.comp_continuous ψ.continuous hψsrc).sub continuous_const⟩ : C(↥B, VFC.Rn m))
      ({qB}ᶜ : Set ↥B) ({(0 : VFC.Rn m)}ᶜ) := by
    intro w hw h
    apply hw
    apply Subtype.ext
    have h1 : e x ((e x).symm w.1) = q := sub_eq_zero.mp h
    rwa [(e x).right_inv (hBt w)] at h1
  have hcB_rel : GA.Impl.ReliefStalk.Rel ℤ ({qB}ᶜ : Set ↥B) m cB := by
    rw [rel_succ]
    have hsub : inclB ⁻¹' (Metric.ball (e x x.val) δ)ᶜ ⊆ ({qB}ᶜ : Set ↥B) := by
      intro w hw h
      apply hw
      show w.1 ∈ Metric.ball (e x x.val) δ
      have h1 : w = qB := h
      rw [h1]
      exact hq_delta
    exact supp_mono hsub k hcB_bd
  have hstep : chartEquiv (e y) y.val (hsrc y)
      (anRelEquivHa k ({y.val}ᶜ) (AN.SingHom.relClass cAN hy_cyc)) = modelEquiv m v := by
    rw [hchart_eq, anRelEquivHa_relClass]
    change chartEquiv (e x) y.val hy_src (cl ℤ ({y.val}ᶜ) m (anToHaChain m (haToAnChain m cY))) = _
    rw [anToHa_haToAn]
    have hcY_eq : cl ℤ ({y.val}ᶜ) m cY =
        SubNegMonoid.zsmul v (HA.pointMap ℤ qB y.val m ψ hψm (cl ℤ ({qB}ᶜ) m cB)) := by
      show cl ℤ ({y.val}ᶜ) m (push ℤ m ψ (v • cB)) = _
      rw [map_smul, cl_smul v (pm_cl ψ hψm hcB_rel).1, (pm_cl ψ hψm hcB_rel).2.symm]
      exact smul_eq_zsmul_of_module (HA.pointH ℤ y.val m).isModule v _
    rw [hcY_eq]
    change chartAddEquiv (e x) y.val hy_src
        (v • HA.pointMap ℤ qB y.val m ψ hψm (cl ℤ ({qB}ᶜ) m cB)) = modelEquiv m v
    rw [map_zsmul]
    change v • chartEquiv (e x) y.val hy_src
        (HA.pointMap ℤ qB y.val m ψ hψm (cl ℤ ({qB}ᶜ) m cB)) = modelEquiv m v
    rw [chartEquiv_comp_pointMap (e x) y.val hy_src qB ψ hψq hψsrc hψm hcomp_m]
    have hcomp_eq : HA.pointMap ℤ qB (0 : VFC.Rn m) m
        ⟨fun w : ↥B => e x (ψ w) - q,
          ((e x).continuousOn.comp_continuous ψ.continuous hψsrc).sub continuous_const⟩
        hcomp_m (cl ℤ ({qB}ᶜ) m cB) =
        transEquiv q (cl ℤ ({q}ᶜ) m cR) := by
      have hiB_m : Set.MapsTo inclB ({qB}ᶜ : Set ↥B) ({q}ᶜ : Set (VFC.Rn m)) :=
        fun _ h he => h (Subtype.ext he)
      rw [transEquiv_apply]
      have h1 : HA.pointMap ℤ qB 0 m ((subMap q).comp inclB) ((subMap_mapsTo q).comp hiB_m)
          (cl ℤ ({qB}ᶜ) m cB) =
          HA.pointMap ℤ q 0 m (subMap q) (subMap_mapsTo q) (cl ℤ ({q}ᶜ) m cR) := by
        rw [HA.Impl.LocalCross.pointMap_comp ℤ qB q 0 m inclB (subMap q) hiB_m (subMap_mapsTo q)]
        congr 1
        have hpm := (pm_cl inclB hiB_m hcB_rel).2
        rw [hcB] at hpm
        exact hpm
      rw [← h1]
      exact XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.pointMap_congr
        ℤ qB 0 m _ _ (fun w => by
          show e x ((e x).symm w.1) - q = w.1 - q
          rw [(e x).right_inv (hBt w)]) hcomp_m _ _
    rw [hcomp_eq, hcR_gen q hq_delta, ← modelEquiv_one]
    change v • (modelEquiv m).toAddEquiv 1 = (modelEquiv m).toAddEquiv v
    rw [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  apply (anRelEquivHa k ({y.val}ᶜ)).injective
  apply (chartEquiv (e y) y.val (hsrc y)).injective
  rw [hstep]
  change modelEquiv m v =
    chartAddEquiv (e y) y.val (hsrc y)
      (anRelEquivHa k ({y.val}ᶜ)
        ((anRelEquivHa k ({y.val}ᶜ)).symm
          ((chartAddEquiv (e y) y.val (hsrc y)).symm (modelEquiv m v))))
  simp

/-- Target theorem for `XT3_GW_REG_ORIENT_CRITERION`. -/
theorem proved :
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (S : Set Y), IsOpen S →
      ∀ (m : ℕ) (e : ↥S → PartialHomeomorph Y (EuclideanSpace ℝ (Fin m))),
        (∀ x : ↥S, x.val ∈ (e x).source) →
        (∀ x : ↥S, ∃ U : Set Y, IsOpen U ∧ x.val ∈ U ∧
          ∀ y : ↥S, y.val ∈ U → y.val ∈ (e x).source ∧
            ∃ D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
              HasFDerivAt (fun v => e y ((e x).symm v)) D (e x y.val) ∧
              0 < LinearMap.det D.toLinearMap) →
        ∃ f : ∀ x : ↥S, ℤ ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f := by
  intro Y _ _ S hS m e hsrc htrans
  cases m with
  | zero => exact proved_zero S e hsrc
  | succ k => exact proved_succ S hS k e hsrc htrans

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main
