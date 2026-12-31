import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.ComplexFlow
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.UnstableComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.ExtendFlow
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic

/-!
# Smooth 1-Parameter Automorphism Flows Preserving All Other Marks (`AutFlow`)

Given a minimal stabilizer `stab : Stabilizer a`, a mark index `j₀ : Fin stab.ℓ`, a point
`z₀ : a.domain.curve.N` with `ν z₀ = stab.y j₀`, and any tangent vector `v₀` at `z₀`,
`exists_aut_flow` constructs a jointly `C^∞` 1-parameter family `Φ : ℝ → MarkedCurve.Iso a.domain a.domain`
with `Φ 0 = refl`, fixing `stab.y j` for all `j ≠ j₀`, and having initial velocity `v₀` at `z₀`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

/-- Given a finite set `T ⊆ RiemannSphere` with `|T| ≤ 2` and a point `x ∉ T`,
there exist distinct `p, q` with `T ⊆ {p, q}` and `x ∉ {p, q}`. -/
private theorem exists_pair_avoiding (T : Set AN.RiemannSphere) (hTf : T.Finite)
    (hT2 : T.ncard ≤ 2) (x : AN.RiemannSphere) (hx : x ∉ T) :
    ∃ p q : AN.RiemannSphere, p ≠ q ∧ T ⊆ {p, q} ∧ x ≠ p ∧ x ≠ q := by
  classical
  let S3 : Finset AN.RiemannSphere := {OnePoint.infty, OnePoint.some 0, OnePoint.some 1}
  have hS3 : S3.card = 3 := by
    have h1 : (OnePoint.infty : AN.RiemannSphere) ≠ OnePoint.some 0 := OnePoint.infty_ne_coe 0
    have h2 : (OnePoint.infty : AN.RiemannSphere) ≠ OnePoint.some 1 := OnePoint.infty_ne_coe 1
    have h3 : (OnePoint.some (0 : ℂ) : AN.RiemannSphere) ≠ OnePoint.some 1 := by
      intro h; exact zero_ne_one (OnePoint.coe_eq_coe.mp h)
    simp [S3, h1, h2, h3]
  have hcard_eq : hTf.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card T hTf).symm
  have hle : hTf.toFinset.card ≤ 2 := hcard_eq ▸ hT2
  interval_cases hc : hTf.toFinset.card
  · have hT_emp : T = ∅ := by
      rw [← hTf.coe_toFinset, Finset.card_eq_zero.mp hc]; simp
    have hge : 2 ≤ (S3.erase x).card := by
      have := Finset.pred_card_le_card_erase (s := S3) (a := x)
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (S3.erase x).card)
    exact ⟨p, q, hpq, by rw [hT_emp]; exact empty_subset _,
      Ne.symm (Finset.ne_of_mem_erase hp), Ne.symm (Finset.ne_of_mem_erase hq)⟩
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
    have hTp : T = {p} := by rw [← hTf.coe_toFinset, hp_eq]; simp
    have hxp : x ≠ p := fun h => hx (hTp ▸ h)
    have hge : 1 ≤ ((S3.erase x).erase p).card := by
      have h1 := Finset.pred_card_le_card_erase (s := S3) (a := x)
      have h2 := Finset.pred_card_le_card_erase (s := S3.erase x) (a := p)
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < ((S3.erase x).erase p).card)
    exact ⟨p, q, Ne.symm (Finset.ne_of_mem_erase hq),
      by rw [hTp]; exact singleton_subset_iff.mpr (Or.inl rfl),
      hxp, Ne.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq))⟩
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
    have hTpq : T = {p, q} := by rw [← hTf.coe_toFinset, hpq_eq]; simp
    exact ⟨p, q, hpq, hTpq.subset, fun h => hx (hTpq ▸ Or.inl h), fun h => hx (hTpq ▸ Or.inr h)⟩

private theorem scaleMap_one_eq (y : AN.RiemannSphere) : scaleMap 1 y = y := by
  cases y with
  | none => exact scaleMap_infty 1
  | some z =>
    change scaleMap 1 (z : AN.RiemannSphere) = (z : AN.RiemannSphere)
    rw [scaleMap_coe, one_mul]

/-- Abstract genus-0 holomorphic 1-parameter flow on a compact Riemann surface `M` biholomorphic
to `ℂP¹`, fixing a finite set `S` of size `≤ 2` and moving `x₀ ∉ S` with nonzero derivative. -/
private theorem exists_flow_of_biholo_sphere {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (φ : M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere)
    (S : Set M) (hSf : S.Finite) (hS2 : S.ncard ≤ 2) (x₀ : M) (hx₀ : x₀ ∉ S) :
    ∃ Ψ : ℂ → M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M,
      (∀ x, Ψ 0 x = x) ∧
      (∀ w s, s ∈ S → Ψ w s = s) ∧
      ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω (fun q : ℂ × M => Ψ q.1 q.2) ∧
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w x₀) 0 (1 : ℂ) ≠ 0 := by
  classical
  obtain ⟨p, q, hpq, hsub, hxp, hxq⟩ :=
    exists_pair_avoiding (φ '' S) (hSf.image _) ((Set.ncard_image_le hSf).trans hS2)
      (φ x₀) (fun h => by obtain ⟨u, hu, hu_eq⟩ := h; exact hx₀ (φ.injective hu_eq ▸ hu))
  obtain ⟨ψ, hp, hq⟩ := exists_normalize p q hpq
  let Ψ : ℂ → M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M := fun w =>
    φ.trans (ψ.trans ((scaleDiffeo (Complex.exp w) (Complex.exp_ne_zero w)).trans
      (ψ.symm.trans φ.symm)))
  have hΨ0 : ∀ x, Ψ 0 x = x := fun x => by
    change φ.symm (ψ.symm (scaleMap (Complex.exp 0) (ψ (φ x)))) = x
    rw [Complex.exp_zero, scaleMap_one_eq, ψ.symm_apply_apply, φ.symm_apply_apply]
  have hΨfix : ∀ w s, s ∈ S → Ψ w s = s := by
    intro w s hs
    have hmem : φ s ∈ ({p, q} : Set AN.RiemannSphere) := hsub ⟨s, hs, rfl⟩
    change φ.symm (ψ.symm (scaleMap (Complex.exp w) (ψ (φ s)))) = s
    rcases hmem with h1 | h2
    · rw [h1, hp, scaleMap_infty, ← hp, ψ.symm_apply_apply, ← h1, φ.symm_apply_apply]
    · rw [h2, hq, scaleMap_coe, mul_zero, ← hq, ψ.symm_apply_apply, ← h2, φ.symm_apply_apply]
  have hΨsm : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω (fun q : ℂ × M => Ψ q.1 q.2) := by
    have h1 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun q : ℂ × M => (q.1, ψ (φ q.2))) :=
      contMDiff_fst.prod_mk ((ψ.contMDiff.comp φ.contMDiff).comp contMDiff_snd)
    exact (φ.symm.contMDiff.comp ψ.symm.contMDiff).comp (contMDiff_scaleExp.comp h1)
  have hΨdne : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w x₀) 0 (1 : ℂ) ≠ 0 := by
    intro h0
    have hψφ : (fun w : ℂ => ψ (φ (Ψ w x₀))) =
        fun w => scaleMap (Complex.exp w) (ψ (φ x₀)) := by
      funext w
      change ψ (φ (φ.symm (ψ.symm (scaleMap (Complex.exp w) (ψ (φ x₀)))))) = _
      rw [φ.apply_symm_apply, ψ.apply_symm_apply]
    have hr_ne_inf : ψ (φ x₀) ≠ OnePoint.infty :=
      fun h => hxp (ψ.injective (h.trans hp.symm))
    have hr_ne_0 : ψ (φ x₀) ≠ OnePoint.some 0 :=
      fun h => hxq (ψ.injective (h.trans hq.symm))
    cases hr : ψ (φ x₀) with
    | none => exact hr_ne_inf hr
    | some r₀ =>
      have hr₀ : r₀ ≠ 0 := fun h => hr_ne_0 (hr.trans (congrArg OnePoint.some h))
      have hcomp0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun w : ℂ => scaleMap (Complex.exp w) (OnePoint.some r₀)) 0 (1 : ℂ) = 0 := by
        have hr' : ψ (φ x₀) = (OnePoint.some r₀ : AN.RiemannSphere) := hr
        rw [← hr', ← hψφ]
        have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : M => ψ (φ u)) (Ψ 0 x₀) :=
          (ψ.contMDiff.comp φ.contMDiff).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w x₀) 0 :=
          (hΨsm.comp (contMDiff_id.prod_mk contMDiff_const) 0).mdifferentiableAt (by simp)
        change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          ((fun u : M => ψ (φ u)) ∘ (fun w : ℂ => Ψ w x₀)) 0 (1 : ℂ) = 0
        rw [mfderiv_comp 0 h1 h2]
        simp [h0]
      have hchart_eq : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun w : ℂ => scaleMap (Complex.exp w) (OnePoint.some r₀)) 0 (1 : ℂ) = r₀ := by
        have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
            (fun w : ℂ => scaleMap (Complex.exp w) (OnePoint.some r₀)) 0 :=
          (contMDiff_scaleExp.comp (contMDiff_id.prod_mk contMDiff_const) 0).mdifferentiableAt
            (by simp)
        rw [mfderiv, if_pos hmd]
        have h0_val : scaleMap (Complex.exp 0) (OnePoint.some r₀) = OnePoint.some r₀ := by
          rw [Complex.exp_zero, scaleMap_one_eq]
        simp only [writtenInExtChartAt, extChartAt_self_eq, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
          extChartAt_coe, h0_val]
        have hfun : (fun w : ℂ => chartAt ℂ (OnePoint.some r₀ : AN.RiemannSphere)
            (scaleMap (Complex.exp w) (OnePoint.some r₀))) = fun w => Complex.exp w * r₀ := by
          funext w; rw [scaleMap_coe]
          change (if (OnePoint.some r₀ : AN.RiemannSphere) = OnePoint.infty then
            AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) _ = _
          rw [if_neg (OnePoint.coe_ne_infty r₀)]; rfl
        change fderiv ℂ (fun w : ℂ => chartAt ℂ (OnePoint.some r₀ : AN.RiemannSphere)
            (scaleMap (Complex.exp w) (OnePoint.some r₀))) 0 (1 : ℂ) = r₀
        rw [hfun]
        have hd : HasDerivAt (fun w : ℂ => Complex.exp w * r₀) r₀ 0 := by
          simpa using (Complex.hasDerivAt_exp 0).mul_const r₀
        rw [hd.hasFDerivAt.fderiv]; simp
      exact hr₀ (hchart_eq.symm.trans hcomp0)
  exact ⟨Ψ, hΨ0, hΨfix, hΨsm, hΨdne⟩

private theorem aut_infinite_of_single_comp {g k : ℕ} (A' : MarkedCurve g k)
    (K : ConnectedComponents A'.curve.N) (hE : (compOpen A' K : Set A'.curve.N) = Set.univ)
    (hnot_stab : ¬ IsStable (markedRelation g k) A') :
    Set.Infinite {e : (compOpen A' K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A' K) |
      ∀ s ∈ (∅ : Finset (compOpen A' K)), e s = s} := by
  let U : TopologicalSpace.Opens A'.curve.N := compOpen A' K
  intro hfin
  have hA_fin : Finite (MarkedCurve.Aut A') := by
    let toComp : MarkedCurve.Aut A' →
        {e : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U // ∀ s ∈ (∅ : Finset U), e s = s} := fun e =>
      ⟨diffeoRestrict e.lift U
        (fun x _ => by show e.lift x ∈ (U : Set A'.curve.N); rw [hE]; trivial)
        (fun x _ => by show e.lift.symm x ∈ (U : Set A'.curve.N); rw [hE]; trivial),
       fun _ h => absurd h (Finset.not_mem_empty _)⟩
    have hinj : Function.Injective toComp := fun e₁ e₂ h => by
      apply MarkedCurve.Iso.ext; intro x
      have hx : x ∈ (U : Set A'.curve.N) := by rw [hE]; trivial
      exact congrArg (fun f => ((f.1 ⟨x, hx⟩ : U) : A'.curve.N)) h
    haveI : Finite {e : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U // ∀ s ∈ (∅ : Finset U), e s = s} :=
      hfin.to_subtype
    exact Finite.of_injective toComp hinj
  exact hnot_stab (Finite.of_surjective (autToMarkedAut g k A')
    (autToMarkedAut_surjective g k A'))

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- For a minimal stabilizer `stab` of `a`, any mark `j₀`, its unique lift `z₀`, and any tangent
vector `v₀` at `z₀`, there exists a jointly smooth 1-parameter family of curve automorphisms
`Φ : ℝ → MarkedCurve.Iso a.domain a.domain` fixing all other marks `stab.y j` (`j ≠ j₀`) with
`Φ 0 = refl` and initial velocity `v₀` at `z₀`. -/
theorem exists_aut_flow {a : ThickenedMap J β α} (stab : Stabilizer a)
    (j₀ : Fin stab.ℓ) (z₀ : a.domain.curve.N) (hz₀ : a.domain.curve.ν z₀ = stab.y j₀)
    (v₀ : TangentSpace 𝓘(ℝ, ℂ) z₀) :
    ∃ Φ : ℝ → MarkedCurve.Iso a.domain a.domain,
      Φ 0 = MarkedCurve.Iso.refl a.domain ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2) ∧
      (∀ t : ℝ, ∀ j : Fin stab.ℓ, j ≠ j₀ → (Φ t).hom (stab.y j) = stab.y j) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z₀) 0 (1 : ℝ) = v₀ := by
  classical
  let m := stab.ℓ - 1
  have hℓ : m + 1 = stab.ℓ := by have := j₀.isLt; omega
  let emb : Fin m ↪ Fin stab.ℓ :=
    ⟨fun j => ((j₀.cast hℓ.symm).succAbove j).cast hℓ, fun _ _ h =>
      (j₀.cast hℓ.symm).succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let y' : Fin m → a.domain.curve.C := fun j => stab.y (emb j)
  have hother : ∀ j : Fin stab.ℓ, j ≠ j₀ → ∃ r : Fin m, y' r = stab.y j := by
    intro j hj
    have hj' : j.cast hℓ.symm ≠ j₀.cast hℓ.symm := fun h =>
      hj (Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨r, by
      have hemb_r : emb r = j := Fin.ext (by simpa [emb] using congrArg Fin.val hr)
      simp [y', hemb_r]⟩
  obtain ⟨hy', hcase⟩ := unstable_component_of_minimal stab j₀ z₀ hz₀
  let A' := addMarks a.domain m y' hy'
  let K : ConnectedComponents A'.curve.N := ConnectedComponents.mk z₀
  let U : TopologicalSpace.Opens A'.curve.N := compOpen A' K
  haveI : CompactSpace U := compOpen_compactSpace A' K
  haveI : ConnectedSpace U := compOpen_connectedSpace A' K
  rcases hcase with ⟨hg0, hcard⟩ | ⟨hg1, hemp, hE, hnot_stab⟩
  · obtain ⟨φ⟩ := ImplicitAtlas.Full.DM.Impl.Uniformization.genusZeroUniformization U hg0
    let S : Set U := Subtype.val ⁻¹' specialOn A' K
    have hSf : S.Finite := (specialOn_finite A' K).preimage Subtype.val_injective.injOn
    have hS2 : S.ncard ≤ 2 :=
      le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hu => hu)
        Subtype.val_injective.injOn (specialOn_finite A' K)) hcard
    have hz₀_not_S : (⟨z₀, rfl⟩ : U) ∉ S := by
      intro hzS
      rcases hzS.2 with hbp | ⟨idx, hidx⟩
      · obtain ⟨z', hz', hν'⟩ := hbp
        exact stab.legal.2 (Fin.natAdd n j₀) (by
          have : (Sum.elim a.domain.mark stab.y ∘ finSumFinEquiv.symm)
              (Fin.natAdd n j₀) = stab.y j₀ := by rw [← finSumFinEquiv_apply_right]; simp
          rw [this]
          exact ⟨z', z₀, hz'.symm, (hν'.symm : a.domain.curve.ν z' = a.domain.curve.ν z₀).trans hz₀, hz₀⟩)
      · induction idx using Fin.addCases with
        | left l =>
          have h1 : A'.mark (Fin.castAdd m l) = a.domain.mark l := by
            rw [← finSumFinEquiv_apply_left]; simp [A', addMarks]
          change A'.mark (Fin.castAdd m l) = a.domain.curve.ν z₀ at hidx
          rw [h1, hz₀] at hidx
          have hinj := stab.legal.1 (a₁ := Fin.castAdd stab.ℓ l) (a₂ := Fin.natAdd n j₀) (by
            rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]; simp [hidx])
          have hval := congrArg Fin.val hinj
          simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hval
          have := l.isLt; omega
        | right r =>
          have h1 : A'.mark (Fin.natAdd n r) = y' r := by
            rw [← finSumFinEquiv_apply_right]; simp [A', addMarks]
          change A'.mark (Fin.natAdd n r) = a.domain.curve.ν z₀ at hidx
          rw [h1, hz₀] at hidx
          have hinj := stab.legal.1 (a₁ := Fin.natAdd n (emb r)) (a₂ := Fin.natAdd n j₀) (by
            rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right]; simp [y', hidx])
          have hr_eq : emb r = j₀ := Fin.ext (by
            have hval := congrArg Fin.val hinj
            simp only [Fin.coe_natAdd] at hval; omega)
          exact (j₀.cast hℓ.symm).succAbove_ne r (Fin.ext (by simpa [emb] using congrArg Fin.val hr_eq))
    obtain ⟨Ψ, hΨ0, hΨfix, hΨsm, hΨdne⟩ := exists_flow_of_biholo_sphere φ S hSf hS2 ⟨z₀, rfl⟩ hz₀_not_S
    exact extend_flow_to_curve stab j₀ z₀ hy' hother Ψ hΨ0 hΨfix hΨsm hΨdne v₀
  · have hinf := aut_infinite_of_single_comp A' K (by rw [compOpen_coe]; exact hE) hnot_stab
    obtain ⟨Ψ, hΨ0, hΨsm, hΨdne⟩ := exists_joint_flow_genusOne U hg1 hinf ⟨z₀, rfl⟩
    exact extend_flow_to_curve stab j₀ z₀ hy' hother Ψ hΨ0
      (fun _ _ hs => absurd hs (by rw [hemp]; exact not_mem_empty _)) hΨsm hΨdne v₀

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
