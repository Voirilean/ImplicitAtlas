import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdNonemptyStages
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Remark.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages
open ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Basic

set_option maxHeartbeats 2400000

section Helpers

private lemma mfderiv_real_of_biholo {S₁ S₂ : AN.NormalizingSurface}
    (φ : S₁.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S₂.carrier)
    (q : S₁.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q (S₁.j q v) =
      S₂.j (φ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q v) := by
  have hC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q) :=
    (φ.contMDiff.mdifferentiable le_top q).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q).restrictScalars ℝ) :=
    ⟨hC.1, hC.2.restrictScalars ℝ⟩
  rw [hR.mfderiv]
  let vC : TangentSpace 𝓘(ℂ, ℂ) q := v
  exact map_smul (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q) Complex.I vC

private lemma hausdorff_image_continuousOn
    {Y : Type*} [TopologicalSpace Y]
    {C₁ C₂ X : Type} [TopologicalSpace C₁] [TopologicalSpace C₂] [TopologicalSpace X]
    (gm₁ : AN.GraphMetric C₁ X) (gm₂ : AN.GraphMetric C₂ X)
    {V : Set Y} (hV : IsOpen V)
    {D : Set (Y × (C₁ × X))}
    {Ψ : Y × (C₁ × X) → C₂ × X} (hΨ : ContinuousOn Ψ D)
    {K : Y → Set (C₁ × X)}
    (hKcont : @ContinuousOn Y (Set (C₁ × X)) _ gm₁.hausdorffTopology K V)
    (hKcomp : ∀ y ∈ V, IsCompact (K y))
    (hKD : ∀ y ∈ V, ∀ p ∈ K y, (y, p) ∈ D) :
    @ContinuousOn Y (Set (C₂ × X)) _ gm₂.hausdorffTopology
      (fun y => (fun p => Ψ (y, p)) '' K y) V := by
  letI : TopologicalSpace (Set (C₁ × X)) := gm₁.hausdorffTopology
  letI : TopologicalSpace (Set (C₂ × X)) := gm₂.hausdorffTopology
  intro y₁ hy₁
  rw [continuousWithinAt_iff_continuousAt (hV.mem_nhds hy₁)]
  change Tendsto (fun y => (fun p => Ψ (y, p)) '' K y) (𝓝 y₁)
    (@nhds (Set (C₂ × X)) gm₂.hausdorffTopology ((fun p => Ψ (y₁, p)) '' K y₁))
  letI : PseudoEMetricSpace (Set (C₂ × X)) := gm₂.setPseudoEMetric
  rw [EMetric.tendsto_nhds]
  intro ε hε
  let η : ENNReal := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have hη_lt : η < ε := by
    by_cases htop : ε = ⊤
    · subst htop
      exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hε.ne' htop)
  have hη2_pos : 0 < η / 2 := ENNReal.half_pos hη_pos.ne'
  have hlocal : ∀ p ∈ K y₁, ∃ (W : Set Y) (r : ENNReal),
      IsOpen W ∧ y₁ ∈ W ∧ 0 < r ∧
      ∀ y ∈ W, ∀ q, (letI := gm₁.metric; edist q p < r + r) → (y, q) ∈ D →
        (letI := gm₂.metric; edist (Ψ (y, q)) (Ψ (y₁, p)) < η / 2) := by
    intro p hp
    have hcont_at : ContinuousWithinAt Ψ D (y₁, p) := hΨ (y₁, p) (hKD y₁ hy₁ p hp)
    have hball_nhds : {z : C₂ × X | (letI := gm₂.metric; edist z (Ψ (y₁, p)) < η / 2)} ∈
        𝓝 (Ψ (y₁, p)) := by
      have hopen : @IsOpen (C₂ × X) (gm₂.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
          {z | (letI := gm₂.metric; edist z (Ψ (y₁, p)) < η / 2)} :=
        @EMetric.isOpen_ball _ gm₂.metric.toPseudoEMetricSpace (Ψ (y₁, p)) (η / 2)
      rw [gm₂.compatible] at hopen
      exact hopen.mem_nhds (by letI := gm₂.metric; simpa using hη2_pos)
    have hpre : Ψ ⁻¹' {z : C₂ × X | (letI := gm₂.metric; edist z (Ψ (y₁, p)) < η / 2)} ∈
        𝓝[D] (y₁, p) := hcont_at hball_nhds
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
    obtain ⟨O, hO, hOsub⟩ := hpre
    rw [mem_nhds_prod_iff] at hO
    obtain ⟨W, hW, T, hT, hWT⟩ := hO
    obtain ⟨W', hW'sub, hW'open, hy₁W'⟩ := mem_nhds_iff.mp hW
    have hT' : T ∈ @nhds (C₁ × X)
        (gm₁.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) p := by
      rwa [gm₁.compatible]
    obtain ⟨ρ, hρ, hρsub⟩ := (@EMetric.mem_nhds_iff _ gm₁.metric.toPseudoEMetricSpace p T).mp hT'
    refine ⟨W', ρ / 2, hW'open, hy₁W', ENNReal.half_pos hρ.ne', ?_⟩
    intro y hy q hq hD
    have hq' : (letI := gm₁.metric; edist q p < ρ) := by
      calc (letI := gm₁.metric; edist q p) < ρ / 2 + ρ / 2 := hq
        _ = ρ := ENNReal.add_halves ρ
    have hmemO : (y, q) ∈ O := hWT ⟨hW'sub hy, hρsub hq'⟩
    exact hOsub ⟨hmemO, hD⟩
  choose W r hWopen hy₁W hrpos hWball using hlocal
  have hcover : K y₁ ⊆ ⋃ p : ↥(K y₁),
      {q : C₁ × X | (letI := gm₁.metric; edist q p.1 < r p.1 p.2)} := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    letI := gm₁.metric
    simpa using hrpos p hp
  have hopen_ball : ∀ p : ↥(K y₁),
      IsOpen {q : C₁ × X | (letI := gm₁.metric; edist q p.1 < r p.1 p.2)} := by
    intro p
    have ho := @EMetric.isOpen_ball _ gm₁.metric.toPseudoEMetricSpace p.1 (r p.1 p.2)
    rwa [gm₁.compatible] at ho
  obtain ⟨s, hs⟩ := (hKcomp y₁ hy₁).elim_finite_subcover _ hopen_ball hcover
  let W_all : Set Y := V ∩ ⋂ p ∈ s, W p.1 p.2
  have hW_all_open : IsOpen W_all :=
    hV.inter (isOpen_biInter_finset fun p _ => hWopen p.1 p.2)
  have hy₁W_all : y₁ ∈ W_all := ⟨hy₁, mem_iInter₂.mpr fun p _ => hy₁W p.1 p.2⟩
  let r_min : ENNReal := s.inf (fun p => r p.1 p.2)
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf_iff (by simp)]
    intro p _
    exact hrpos p.1 p.2
  have hK_tend : Tendsto K (𝓝 y₁) (@nhds (Set (C₁ × X)) gm₁.hausdorffTopology (K y₁)) :=
    (hKcont.continuousAt (hV.mem_nhds hy₁)).tendsto
  have hK_ev : ∀ᶠ y in 𝓝 y₁, gm₁.hausdorffEdist (K y) (K y₁) < r_min := by
    letI : PseudoEMetricSpace (Set (C₁ × X)) := gm₁.setPseudoEMetric
    exact (EMetric.tendsto_nhds.mp hK_tend) r_min hr_min_pos
  filter_upwards [hW_all_open.mem_nhds hy₁W_all, hK_ev] with y hyW hyH
  have hle : gm₂.hausdorffEdist ((fun p => Ψ (y, p)) '' K y)
      ((fun p => Ψ (y₁, p)) '' K y₁) ≤ η / 2 + η / 2 := by
    letI := gm₂.metric
    refine EMetric.hausdorffEdist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have hinf1 : (letI := gm₁.metric; EMetric.infEdist q (K y₁) < r_min) :=
        lt_of_le_of_lt
          (@EMetric.infEdist_le_hausdorffEdist_of_mem _ gm₁.metric.toPseudoEMetricSpace q (K y) (K y₁) hq)
          hyH
      obtain ⟨p, hp, hqp⟩ : ∃ p ∈ K y₁, (letI := gm₁.metric; edist q p < r_min) := by
        letI := gm₁.metric
        unfold EMetric.infEdist at hinf1
        simpa [iInf_lt_iff] using hinf1
      obtain ⟨p₀, hp₀s, hpp₀⟩ := mem_iUnion₂.mp (hs hp)
      have hqp₀ : (letI := gm₁.metric; edist q p₀.1 < r p₀.1 p₀.2 + r p₀.1 p₀.2) := by
        letI := gm₁.metric
        calc edist q p₀.1 ≤ edist q p + edist p p₀.1 := edist_triangle q p p₀.1
          _ < r_min + r p₀.1 p₀.2 := ENNReal.add_lt_add hqp hpp₀
          _ ≤ r p₀.1 p₀.2 + r p₀.1 p₀.2 := add_le_add_right (Finset.inf_le hp₀s) _
      refine ⟨Ψ (y₁, p₀.1), ⟨p₀.1, p₀.2, rfl⟩, ?_⟩
      have hd := hWball p₀.1 p₀.2 y (mem_iInter₂.mp hyW.2 p₀ hp₀s) q hqp₀ (hKD y hyW.1 q hq)
      exact hd.le.trans le_self_add
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨p₀, hp₀s, hpp₀⟩ := mem_iUnion₂.mp (hs hp)
      have hyH' : gm₁.hausdorffEdist (K y₁) (K y) < r_min := by
        rwa [show gm₁.hausdorffEdist (K y₁) (K y) = gm₁.hausdorffEdist (K y) (K y₁) from
          @EMetric.hausdorffEdist_comm _ gm₁.metric.toPseudoEMetricSpace (K y₁) (K y)]
      have hinf2 : (letI := gm₁.metric; EMetric.infEdist p (K y) < r_min) :=
        lt_of_le_of_lt
          (@EMetric.infEdist_le_hausdorffEdist_of_mem _ gm₁.metric.toPseudoEMetricSpace p (K y₁) (K y) hp)
          hyH'
      obtain ⟨q, hq, hpq⟩ : ∃ q ∈ K y, (letI := gm₁.metric; edist p q < r_min) := by
        letI := gm₁.metric
        unfold EMetric.infEdist at hinf2
        simpa [iInf_lt_iff] using hinf2
      have hqp₀ : (letI := gm₁.metric; edist q p₀.1 < r p₀.1 p₀.2 + r p₀.1 p₀.2) := by
        letI := gm₁.metric
        calc edist q p₀.1 ≤ edist q p + edist p p₀.1 := edist_triangle q p p₀.1
          _ = edist p q + edist p p₀.1 := by rw [edist_comm]
          _ < r_min + r p₀.1 p₀.2 := ENNReal.add_lt_add hpq hpp₀
          _ ≤ r p₀.1 p₀.2 + r p₀.1 p₀.2 := add_le_add_right (Finset.inf_le hp₀s) _
      have hpp₀' : (letI := gm₁.metric; edist p p₀.1 < r p₀.1 p₀.2 + r p₀.1 p₀.2) :=
        lt_of_lt_of_le hpp₀ le_self_add
      have hd1 := hWball p₀.1 p₀.2 y₁ (hy₁W p₀.1 p₀.2) p hpp₀' (hKD y₁ hy₁ p hp)
      have hd2 := hWball p₀.1 p₀.2 y (mem_iInter₂.mp hyW.2 p₀ hp₀s) q hqp₀ (hKD y hyW.1 q hq)
      refine ⟨Ψ (y, q), ⟨q, hq, rfl⟩, ?_⟩
      calc edist (Ψ (y₁, p)) (Ψ (y, q))
          ≤ edist (Ψ (y₁, p)) (Ψ (y₁, p₀.1)) + edist (Ψ (y₁, p₀.1)) (Ψ (y, q)) :=
            edist_triangle _ _ _
        _ = edist (Ψ (y₁, p)) (Ψ (y₁, p₀.1)) + edist (Ψ (y, q)) (Ψ (y₁, p₀.1)) := by
            rw [edist_comm (Ψ (y₁, p₀.1))]
        _ ≤ η / 2 + η / 2 := add_le_add hd1.le hd2.le
  exact lt_of_le_of_lt (hle.trans_eq (ENNReal.add_halves η)) hη_lt

private lemma continuous_coeff_symm
    {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
    {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (S : Slice a) :
    @Continuous (Coeff α) S.E (paramTopology α) _ S.coeff.symm := by
  letI : ∀ i, TopologicalSpace (α i).E := fun i => moduleTopology ℝ (α i).E
  have hsum : (S.coeff.symm : Coeff α → S.E) =
      fun e => ∑ i : ι, S.coeff.symm (Pi.single i (e i)) := by
    funext e
    rw [← map_sum, Finset.univ_sum_single]
  rw [hsum]
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  haveI : IsModuleTopology ℝ (α i).E := ⟨rfl⟩
  let L : (α i).E →ₗ[ℝ] S.E := S.coeff.symm.toLinearMap.comp (LinearMap.single ℝ (fun i => (α i).E) i)
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  exact hL.comp (continuous_apply i)

private lemma remarkCurve_iso_of_addMarks
    {g n ℓ r : ℕ} {A : MarkedCurve g n}
    {y : Fin r → A.curve.C} {hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm)}
    {B : MarkedCurve g (n + ℓ)} {C : MarkedCurve g (n + r)}
    (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) B))
    (iso : MarkedCurve.Iso (addMarks A r y hy) C) :
    ∃ (h₀ : legalMarks B.curve.ν (newLabels (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k))))
      (iso₀ : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k)) h₀) C),
      ∀ z, iso₀.hom (κ.hom z) = iso.hom z := by
  have hmark : ∀ j : Fin (n + r),
      newLabels (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k)) j =
        κ.hom ((addMarks A r y hy).mark j) := by
    intro j
    obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective j
    cases u with
    | inl i =>
      simp only [newLabels, addMarks, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      exact (κ.hom_mark i).symm
    | inr k =>
      simp only [newLabels, addMarks, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have h₀ : legalMarks B.curve.ν (newLabels (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k))) := by
    constructor
    · intro j₁ j₂ h
      rw [hmark j₁, hmark j₂] at h
      exact hy.1 (κ.hom.injective h)
    · intro j hnode
      rw [hmark j] at hnode
      obtain ⟨p₁, p₂, hne, hp₁, hp₂⟩ := hnode
      refine hy.2 j ⟨κ.lift.symm p₁, κ.lift.symm p₂, fun h => hne (κ.lift.symm.injective h), ?_, ?_⟩
      · apply κ.hom.injective
        rw [κ.hom_ν, Diffeomorph.apply_symm_apply]
        exact hp₁
      · apply κ.hom.injective
        rw [κ.hom_ν, Diffeomorph.apply_symm_apply]
        exact hp₂
  let iso₀ : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k)) h₀) C :=
    { lift := κ.symm.lift.trans iso.lift
      hom := κ.symm.hom.trans iso.hom
      hom_ν := fun p => by
        show iso.hom (κ.symm.hom (B.curve.ν p)) = C.curve.ν (iso.lift (κ.symm.lift p))
        have hν : κ.symm.hom (B.curve.ν p) = A.curve.ν (κ.symm.lift p) := κ.symm.hom_ν p
        rw [hν]
        exact iso.hom_ν (κ.symm.lift p)
      hom_mark := fun j => by
        show iso.hom (κ.symm.hom (newLabels (n := n) (ℓ := ℓ) B (fun k => κ.hom (y k)) j)) = C.mark j
        rw [hmark j]
        show iso.hom (κ.hom.symm (κ.hom ((addMarks A r y hy).mark j))) = C.mark j
        rw [κ.hom.symm_apply_apply]
        exact iso.hom_mark j }
  refine ⟨h₀, iso₀, fun z => ?_⟩
  show iso.hom (κ.hom.symm (κ.hom z)) = iso.hom z
  rw [κ.hom.symm_apply_apply]

private def dropAux_iso_of_remark {g n ℓ r : ℕ}
    {B : MarkedCurve g (n + ℓ)} {y : Fin r → B.curve.C}
    {h : legalMarks B.curve.ν (newLabels (n := n) (ℓ := ℓ) B y)}
    {C : MarkedCurve g (n + r)}
    (e : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) B y h) C) :
    MarkedCurve.Iso (dropAux (n := n) (r := ℓ) B) (dropAux (n := n) (r := r) C) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    have h1 : (dropAux (n := n) (r := ℓ) B).mark i =
        (remarkCurve (n := n) (ℓ := ℓ) B y h).mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin r)) :=
      (remarkCurve_old (n := n) (ℓ := ℓ) B y h i).symm
    have h2 : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin r) = Fin.castAdd r i :=
      finSumFinEquiv_apply_left i
    rw [h1, h2]
    exact e.hom_mark (Fin.castAdd r i)

private lemma lifting_gamma_exists
    {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (S : Slice a)
    (r : StableThickened J β α) (s : S.P.B)
    (e : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj s).val))
    (i : ι) (e_i : ↥(r.val.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r)
    (hdom : (s, listPoints S.P s (fun j => e.hom (e_i.symm j).val)) ∈ (S.lift i).domain) :
    ∃ γ : (α i).Γ, ∀ z : r.val.domain.curve.C,
      (S.lift i).lift (listPoints S.P s (fun j => e.hom (e_i.symm j).val))
        (S.P.realise s (e.hom z)).val = γ • r.val.φ i z := by
  let y_i : Fin (α i).r → (S.P.obj s).val.curve.C := fun j => e.hom (e_i.symm j).val
  obtain ⟨h_rem, m', σ', e_lift, hlift_eq⟩ := (S.lift i).classifies s y_i hdom
  obtain ⟨e_r, m_r, σ_r, ι_r, hφ_eq⟩ := r.val.identifies i
  let τ : Equiv.Perm (Fin (α i).r) :=
    σ'.trans ((e_i.symm.trans e_r).trans σ_r.symm)
  let e_tot : AuxiliaryIso (n := n) ((α i).family.obj m_r) ((α i).family.obj m') τ :=
    { lift := (ι_r.symm.lift.trans e.lift).trans e_lift.lift
      hom := (ι_r.symm.hom.trans e.hom).trans e_lift.hom
      hom_ν := fun p => by
        show e_lift.hom (e.hom (ι_r.symm.hom (((α i).family.obj m_r).val.curve.ν p))) =
          ((α i).family.obj m').val.curve.ν (e_lift.lift (e.lift (ι_r.symm.lift p)))
        have hν1 : ι_r.symm.hom (((α i).family.obj m_r).val.curve.ν p) =
            r.val.domain.curve.ν (ι_r.symm.lift p) := ι_r.symm.hom_ν p
        rw [hν1, e.hom_ν]
        exact e_lift.hom_ν (e.lift (ι_r.symm.lift p))
      hom_mark := fun k => by
        obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := (α i).r)).surjective k
        cases u with
        | inl j =>
          have h1 : ((α i).family.obj m_r).val.mark (finSumFinEquiv (.inl j)) =
              (reindex (n := n) ((α i).family.obj m_r).val σ_r).mark (finSumFinEquiv (.inl j)) := by
            simp only [reindex, Function.comp_apply, auxIndex_apply, Equiv.sumCongr_apply,
              Sum.map_inl, Equiv.refl_apply]
          have h2 : ι_r.symm.hom ((reindex (n := n) ((α i).family.obj m_r).val σ_r).mark
              (finSumFinEquiv (.inl j))) =
              ((α i).withIntersections (r.val.incident i) e_r).mark (finSumFinEquiv (.inl j)) :=
            ι_r.symm.hom_mark (finSumFinEquiv (.inl j))
          have h3 : ((α i).withIntersections (r.val.incident i) e_r).mark (finSumFinEquiv (.inl j)) =
              r.val.domain.mark j := by
            simp [ThickeningDatum.withIntersections, finSumFinEquiv_apply_left]
          have h4 : e.hom (r.val.domain.mark j) =
              (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj s).val y_i h_rem).mark
                (finSumFinEquiv (.inl j)) := by
            rw [remarkCurve_old]
            exact e.hom_mark j
          have h5 : e_lift.hom ((remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj s).val y_i h_rem).mark
              (finSumFinEquiv (.inl j))) =
              (reindex (n := n) ((α i).family.obj m').val σ').mark (finSumFinEquiv (.inl j)) :=
            e_lift.hom_mark (finSumFinEquiv (.inl j))
          show e_lift.hom (e.hom (ι_r.symm.hom (((α i).family.obj m_r).val.mark (finSumFinEquiv (.inl j))))) =
            (reindex (n := n) ((α i).family.obj m').val τ).mark (finSumFinEquiv (.inl j))
          rw [h1, h2, h3, h4, h5]
          simp only [reindex, Function.comp_apply, auxIndex_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.refl_apply]
        | inr j =>
          have h1 : ((α i).family.obj m_r).val.mark (finSumFinEquiv (.inr j)) =
              (reindex (n := n) ((α i).family.obj m_r).val σ_r).mark
                (finSumFinEquiv (.inr (σ_r j))) := by
            simp only [reindex, Function.comp_apply, auxIndex_apply, Equiv.sumCongr_apply,
              Sum.map_inr, Equiv.symm_apply_apply]
          have h2 : ι_r.symm.hom ((reindex (n := n) ((α i).family.obj m_r).val σ_r).mark
              (finSumFinEquiv (.inr (σ_r j)))) =
              ((α i).withIntersections (r.val.incident i) e_r).mark
                (finSumFinEquiv (.inr (σ_r j))) :=
            ι_r.symm.hom_mark (finSumFinEquiv (.inr (σ_r j)))
          have h3 : ((α i).withIntersections (r.val.incident i) e_r).mark
              (finSumFinEquiv (.inr (σ_r j))) = (e_r.symm (σ_r j)).val := by
            simp [ThickeningDatum.withIntersections, ThickeningDatum.extra, finSumFinEquiv_apply_right]
          have h4 : e.hom (e_r.symm (σ_r j)).val =
              (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj s).val y_i h_rem).mark
                (finSumFinEquiv (.inr (e_i (e_r.symm (σ_r j))))) := by
            rw [remarkCurve_new]
            simp [y_i]
          have h5 : e_lift.hom ((remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj s).val y_i h_rem).mark
              (finSumFinEquiv (.inr (e_i (e_r.symm (σ_r j)))))) =
              (reindex (n := n) ((α i).family.obj m').val σ').mark
                (finSumFinEquiv (.inr (e_i (e_r.symm (σ_r j))))) :=
            e_lift.hom_mark (finSumFinEquiv (.inr (e_i (e_r.symm (σ_r j)))))
          show e_lift.hom (e.hom (ι_r.symm.hom (((α i).family.obj m_r).val.mark (finSumFinEquiv (.inr j))))) =
            (reindex (n := n) ((α i).family.obj m').val τ).mark (finSumFinEquiv (.inr j))
          rw [h1, h2, h3, h4, h5]
          simp only [reindex, Function.comp_apply, auxIndex_apply, Equiv.sumCongr_apply,
            Sum.map_inr, τ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply] }
  obtain ⟨γ, ⟨_, hγ⟩, _⟩ := (α i).family.full m_r m' τ e_tot
  refine ⟨γ, fun z => ?_⟩
  rw [hlift_eq (e.hom z), hφ_eq z]
  have hact := hγ (ι_r.hom z)
  have hsimp : e_tot.hom (ι_r.hom z) = e_lift.hom (e.hom z) := by
    show e_lift.hom (e.hom (ι_r.hom.symm (ι_r.hom z))) = e_lift.hom (e.hom z)
    rw [ι_r.hom.symm_apply_apply]
  rw [hsimp] at hact
  exact hact.symm

private lemma exists_moved_point_of_ne_one
    {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (a : ThickenedMap J β α) (i : ι) {γ : (α i).Γ} (hγ : γ ≠ 1) :
    ∃ z : a.domain.curve.C, γ • a.φ i z ≠ a.φ i z := by
  by_contra h
  push_neg at h
  obtain ⟨e, m, σ, ι_a, hφ⟩ := a.identifies i
  have h1 : ∀ x : ((α i).family.obj m).val.curve.C,
      γ • ((α i).family.realise m x).val = ((α i).family.realise m x).val := by
    intro x
    obtain ⟨z, rfl⟩ := ι_a.hom.surjective x
    rw [← hφ z]
    exact h z
  have hm : γ • m = m := by
    haveI := ((α i).family.obj m).val.curve.connected
    obtain ⟨x⟩ := (inferInstance : Nonempty ((α i).family.obj m).val.curve.C)
    have hp := congrArg (α i).family.F.proj (h1 x)
    rw [(α i).family.equivariant γ, ((α i).family.realise m x).2] at hp
    exact hp
  let id_iso : AuxiliaryIso (n := n) ((α i).family.obj m) ((α i).family.obj m) 1 :=
    { lift := (MarkedCurve.Iso.refl ((α i).family.obj m).val).lift
      hom := (MarkedCurve.Iso.refl ((α i).family.obj m).val).hom
      hom_ν := fun _ => rfl
      hom_mark := fun k => by
        obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := (α i).r)).surjective k
        cases u with
        | inl j =>
          simp only [MarkedCurve.Iso.refl, reindex, Function.comp_apply, auxIndex_apply,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Homeomorph.refl_apply]
        | inr j =>
          simp only [MarkedCurve.Iso.refl, reindex, Function.comp_apply, auxIndex_apply,
            Equiv.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_def, Equiv.refl_symm,
            Equiv.refl_apply, Homeomorph.refl_apply] }
  obtain ⟨γ₀, _, huniq⟩ := (α i).family.full m m 1 id_iso
  have hγ_eq : γ = γ₀ := huniq γ ⟨hm, fun x => h1 x⟩
  have hone_eq : (1 : (α i).Γ) = γ₀ := huniq 1 ⟨one_smul _ _, fun x => one_smul _ _⟩
  exact hγ (hγ_eq.trans hone_eq.symm)

private lemma gwTuple_eq
    {EX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace X] [ChartedSpace EX X]
    {EM Mbar : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace Mbar] [ChartedSpace EM Mbar]
    {EC C : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace C] [ChartedSpace EC C]
    {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : AN.GWLocalInput 𝓘(ℝ, EX) X 𝓘(ℝ, EM) Mbar 𝓘(ℝ, EC) C n ℓ r E}
    {t₁ t₂ : AN.GWTuple I}
    (hb : t₁.base = t₂.base)
    (hm : ∀ c : I.family.fibre t₁.base, t₁.map c = t₂.map ⟨c.1, hb ▸ c.2⟩)
    (hp : ∀ j, (t₁.pts j).1 = (t₂.pts j).1)
    (hpar : t₁.param = t₂.param) : t₁ = t₂ := by
  cases t₁; cases t₂
  dsimp only at hb hm hp hpar
  subst hb hpar
  congr 1
  · funext c; exact hm c
  · funext j; exact Subtype.ext (hp j)

private lemma tuple_isModuliPoint
    {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (S : Slice a)
    (r : StableThickened J β α) (s : S.P.B)
    (e : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj s).val))
    (e_i : ∀ i : ι, ↥(r.val.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r)
    (hstab : ∀ k : Fin S.stab.ℓ,
      r.val.u (e.hom.symm ((S.P.obj s).val.mark (Fin.natAdd n k))) ∈ S.stab.D.interior)
    (t : AN.GWTuple S.input)
    (ht_base : t.base = s)
    (ht_map : ∀ z, t.map (S.P.realise t.base (ht_base ▸ e.hom z)) = r.val.u z)
    (ht_pts : ∀ j, t.pts j =
      S.P.realise t.base (ht_base ▸ e.hom ((e_i (S.index.symm j).1).symm (S.index.symm j).2).val))
    (ht_param : S.coeff t.param = r.val.param)
    (χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ)
    (hχeq : ∀ e' b' t' ht' z' x' v', S.lam.pullback e' b' t' ht' z' x' v' =
      χ (b', t') • S.sum t' e' b' z' x' v')
    (hχval : χ (t.base, fun j => (t.pts j).val) = 1)
    (hlift : ∀ i z, S.lifting (fun j => (t.pts j).val) i
      (S.P.realise t.base (ht_base ▸ e.hom z)).val = r.val.φ i z) :
    t.IsModuliPoint S.input := by
  subst ht_base
  let Φ : r.val.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.geom.norm t.base).surface.carrier :=
    e.lift.trans (S.P.norm t.base)
  have hnorm_eq : ∀ q : (S.P.geom.norm t.base).surface.carrier,
      (S.P.geom.norm t.base).ν q =
        S.P.realise t.base (e.hom (r.val.domain.curve.ν (Φ.symm q))) := by
    intro q
    have h1 : e.hom (r.val.domain.curve.ν (Φ.symm q)) =
        (S.P.obj t.base).val.curve.ν (e.lift (Φ.symm q)) := e.hom_ν (Φ.symm q)
    have h2 : S.P.norm t.base (e.lift (Φ.symm q)) = q := Φ.apply_symm_apply q
    rw [h1, S.P.descent t.base, h2]
  have hmap_comp : ∀ q, t.map ((S.P.geom.norm t.base).ν q) =
      r.val.u (r.val.domain.curve.ν (Φ.symm q)) := by
    intro q
    rw [hnorm_eq q, ht_map]
  have hpts_smooth : ∀ j, (t.pts j).1 ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
    intro j
    by_contra hns
    obtain ⟨q₁, q₂, hne, hlifts⟩ := (S.P.geom.norm t.base).two_lifts (t.pts j) hns
    have h1 : (S.P.geom.norm t.base).ν q₁ = t.pts j := (hlifts q₁).mpr (Or.inl rfl)
    have h2 : (S.P.geom.norm t.base).ν q₂ = t.pts j := (hlifts q₂).mpr (Or.inr rfl)
    rw [hnorm_eq q₁, ht_pts j] at h1
    rw [hnorm_eq q₂, ht_pts j] at h2
    let idx := S.index.symm j
    have hc1 : r.val.domain.curve.ν (Φ.symm q₁) = ((e_i idx.1).symm idx.2).val :=
      e.hom.injective ((S.P.realise t.base).injective h1)
    have hc2 : r.val.domain.curve.ν (Φ.symm q₂) = ((e_i idx.1).symm idx.2).val :=
      e.hom.injective ((S.P.realise t.base).injective h2)
    have hspec : ((e_i idx.1).symm idx.2).val ∉ specialPoints r.val.domain :=
      ((r.val.incident idx.1).2.2.1 _ ((e_i idx.1).symm idx.2).property).1
    exact hspec (Or.inl ⟨Φ.symm q₁, Φ.symm q₂, fun heq => hne (Φ.symm.injective heq), hc1, hc2⟩)
  refine ⟨hpts_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfun : t.map ∘ (S.P.geom.norm t.base).ν = (r.val.u ∘ r.val.domain.curve.ν) ∘ Φ.symm :=
      funext hmap_comp
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (t.map ∘ (S.P.geom.norm t.base).ν)
    rw [hfun]
    exact r.val.smooth.comp (contMDiff_real_of_complex Φ.symm.contMDiff)
  · obtain ⟨hf, c, hc, hβ⟩ := r.val.represents
    have hfun : (fun z => t.map ((S.P.geom.norm t.base).ν z)) =
        (r.val.u ∘ r.val.domain.curve.ν) ∘ Φ.symm := funext hmap_comp
    have hcont : Continuous (fun z => t.map ((S.P.geom.norm t.base).ν z)) := by
      rw [hfun]
      exact hf.comp Φ.symm.continuous
    let Φc : C(r.val.domain.curve.surface.carrier, (S.P.geom.norm t.base).surface.carrier) :=
      ⟨Φ, Φ.continuous⟩
    refine ⟨hcont, AN.SingHom.homologyMap Φc 2 c,
      ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic.proved
        r.val.domain.curve.surface (S.P.geom.norm t.base).surface Φ hc, ?_⟩
    let gmap : C((S.P.geom.norm t.base).surface.carrier, X) :=
      ⟨fun z => t.map ((S.P.geom.norm t.base).ν z), hcont⟩
    have hcomp : gmap.comp Φc = ⟨r.val.u ∘ r.val.domain.curve.ν, hf⟩ := by
      ext z
      show t.map ((S.P.geom.norm t.base).ν (Φ z)) = r.val.u (r.val.domain.curve.ν z)
      rw [hmap_comp (Φ z)]
      rw [Φ.symm_apply_apply]
    have hpush : ∀ ch : AN.SingHom.Simplex 2 r.val.domain.curve.surface.carrier →₀ ℤ,
        AN.SingHom.pushChain gmap 2 (AN.SingHom.pushChain Φc 2 ch) =
          AN.SingHom.pushChain (gmap.comp Φc) 2 ch := fun ch => by
      induction ch using Finsupp.induction_linear with
      | h0 => simp only [map_zero]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsingle σ m =>
        rw [AN.SingHom.pushChain_single, AN.SingHom.pushChain_single, AN.SingHom.pushChain_single,
          ContinuousMap.comp_assoc]
    have hmap_comp_hom :
        AN.SingHom.homologyMap gmap 2 (AN.SingHom.homologyMap Φc 2 c) =
          AN.SingHom.homologyMap (gmap.comp Φc) 2 c := by
      obtain ⟨⟨ch, hch⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (hpush ch))
    dsimp only [Slice.input]
    exact hmap_comp_hom.trans (by rw [hcomp, hβ])
  · intro k
    have hmk : (⟨S.P.F.mark (Fin.natAdd n k) t.base, S.P.F.mark_section _ _⟩ :
        S.P.F.fibre t.base) =
        S.P.realise t.base ((S.P.obj t.base).val.mark (Fin.natAdd n k)) :=
      Subtype.ext (S.P.mark t.base (Fin.natAdd n k)).symm
    change t.map ⟨S.P.F.mark (Fin.natAdd n k) t.base, S.P.F.mark_section _ _⟩ ∈ S.stab.D.interior
    rw [hmk]
    have hkey : (S.P.obj t.base).val.mark (Fin.natAdd n k) =
        e.hom (e.hom.symm ((S.P.obj t.base).val.mark (Fin.natAdd n k))) :=
      (e.hom.apply_symm_apply _).symm
    rw [hkey, ht_map]
    exact hstab k
  · intro j
    rw [ht_pts j, ht_map]
    let idx := S.index.symm j
    refine ⟨((e_i idx.1).symm idx.2).property, ?_⟩
    intro hbd
    have hempty : r.val.u ⁻¹' (α idx.1).D.bdry = ∅ := (r.val.incident idx.1).2.1
    have hmem : ((e_i idx.1).symm idx.2).val ∈ r.val.u ⁻¹' (α idx.1).D.bdry := hbd
    rw [hempty] at hmem
    exact hmem
  · intro j
    let idx := S.index.symm j
    let c : r.val.domain.curve.C := ((e_i idx.1).symm idx.2).val
    let q : (S.P.geom.norm t.base).surface.carrier := Φ (branchAt r.val.domain c)
    refine ⟨q, ?_, ?_⟩
    · dsimp only [Slice.input]
      rw [hnorm_eq q, ht_pts j]
      change S.P.realise t.base (e.hom (r.val.domain.curve.ν (Φ.symm (Φ (branchAt r.val.domain c))))) = _
      rw [Φ.symm_apply_apply, branchAt_spec]
    · unfold AN.IsTransverseAt
      have hmap_eq : (fun q' => t.map ((S.P.geom.norm t.base).ν q')) =
          (r.val.u ∘ r.val.domain.curve.ν) ∘ Φ.symm := funext hmap_comp
      have hval_q : t.map ((S.P.geom.norm t.base).ν q) = r.val.u c := by
        rw [hmap_comp q]
        change r.val.u (r.val.domain.curve.ν (Φ.symm (Φ (branchAt r.val.domain c)))) = r.val.u c
        rw [Φ.symm_apply_apply, branchAt_spec]
      have hsurj_norm : Function.Surjective (normalDerivative (α idx.1).D r.val.domain r.val.u c) :=
        ((r.val.incident idx.1).2.2.1 c ((e_i idx.1).symm idx.2).property).2
      have hrange_c : LinearMap.range (curveDerivative r.val.domain r.val.u c) ⊔
          (α idx.1).D.tangent (r.val.u c) = ⊤ :=
        (normalDerivative_surjective_iff (α idx.1).D r.val.domain r.val.u c).mp hsurj_norm
      have hΦsymm_q : Φ.symm q = branchAt r.val.domain c := Φ.symm_apply_apply _
      have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q :=
        (contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) q
      have hΦdiff' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt r.val.domain c) :=
        (contMDiff_real_of_complex Φ.contMDiff).mdifferentiable (by simp) _
      have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (Φ.symm q) :=
        r.val.smooth.mdifferentiable (by simp) _
      have hdΦ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q) := by
        intro w
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt r.val.domain c) w, ?_⟩
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (branchAt r.val.domain c) hΦdiff hΦdiff'
        have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
        rw [hid, mfderiv_id] at hc
        exact congrArg (fun f : TangentSpace 𝓘(ℝ, ℂ) (branchAt r.val.domain c) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) (branchAt r.val.domain c) => f w) hc.symm
      dsimp only [Slice.input]
      rw [hmap_eq, hval_q]
      apply top_unique
      rw [← hrange_c]
      refine sup_le ?_ le_sup_right
      rintro y ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := hdΦ_surj w
      refine Submodule.mem_sup_left ⟨v, ?_⟩
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) q hudiff hΦdiff
      have hcast : curveDerivative r.val.domain r.val.u c w =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (branchAt r.val.domain c) w := by
        simp [curveDerivative]; rfl
      rw [hcast, hcomp]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (Φ.symm q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q v) = _
      rw [hv]
      have hmf : ∀ {b₁ b₂ : r.val.domain.curve.surface.carrier} (_ : b₁ = b₂) (u : ℂ),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) b₁ u =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) b₂ u := by
        rintro b₁ _ rfl u; rfl
      exact hmf hΦsymm_q w
  · intro q v
    let z : r.val.domain.curve.surface.carrier := Φ.symm q
    let dΦ : TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q
    let v₀ : TangentSpace 𝓘(ℝ, ℂ) z := dΦ v
    have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q :=
      (contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) q
    have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) z :=
      r.val.smooth.mdifferentiable (by simp) z
    have hmap_eq : (fun q' => t.map ((S.P.geom.norm t.base).ν q')) =
        (r.val.u ∘ r.val.domain.curve.ν) ∘ Φ.symm := funext hmap_comp
    have hval_eq : t.map ((S.P.geom.norm t.base).ν q) = r.val.u (r.val.domain.curve.ν z) :=
      hmap_comp q
    have hdu : ∀ w : TangentSpace 𝓘(ℝ, ℂ) q,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => t.map ((S.P.geom.norm t.base).ν q')) q w =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) z (dΦ w) := by
      intro w
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) q hudiff hΦdiff
      have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => t.map ((S.P.geom.norm t.base).ν q')) q =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((r.val.u ∘ r.val.domain.curve.ν) ∘ Φ.symm) q := by rw [hmap_eq]
      rw [hcomp, hc]; rfl
    have hdbar : AN.antilinearPart ((S.P.geom.norm t.base).surface.j q)
        (⇑(J.ac.endo (t.map ((S.P.geom.norm t.base).ν q))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => t.map ((S.P.geom.norm t.base).ν q')) q)) v =
        normalizedDbar J r.val.domain.curve.surface r.val.domain.curve.ν r.val.u z v₀ := by
      unfold normalizedDbar curveDbar AN.antilinearPart
      rw [hdu v, hdu ((S.P.geom.norm t.base).surface.j q v), mfderiv_real_of_biholo Φ.symm q v]
      have hJ : (J.ac.endo (t.map ((S.P.geom.norm t.base).ν q))) =
          (J.ac.endo (r.val.u (r.val.domain.curve.ν z))) := by rw [hval_eq]
      rw [hJ]; rfl
    have hpert :
        S.lam.pullback t.param t.base (fun j => (t.pts j).1)
          (fun j => ⟨hpts_smooth j, (t.pts j).2⟩) q (t.map ((S.P.geom.norm t.base).ν q)) v =
        ∑ i, (α i).pulledForm r.val.domain r.val.u (r.val.φ i) (r.val.param i) z v₀ := by
      rw [hχeq, hχval, one_smul]
      unfold Slice.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Slice.term ThickeningDatum.pulledForm
      have hlift_eq : (fun q' => S.lifting (fun j => (t.pts j).val) i
          ((S.P.geom.norm t.base).ν q').val) =
          (fun z' : r.val.domain.curve.surface.carrier => r.val.φ i (r.val.domain.curve.ν z')) ∘ Φ.symm := by
        funext q'
        simp only [Function.comp_apply]
        rw [hnorm_eq q']
        exact hlift i (r.val.domain.curve.ν (Φ.symm q'))
      have hφdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
          (fun z' : r.val.domain.curve.surface.carrier => r.val.φ i (r.val.domain.curve.ν z')) z :=
        (r.val.identifies i).contMDiff_comp.mdifferentiable (by simp) z
      have hfc : S.lifting (fun j => (t.pts j).val) i ((S.P.geom.norm t.base).ν q).val =
          r.val.φ i (r.val.domain.curve.ν z) := congrFun hlift_eq q
      have hdw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
          (fun q' => S.lifting (fun j => (t.pts j).val) i ((S.P.geom.norm t.base).ν q').val) q v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
            (fun z' : r.val.domain.curve.surface.carrier => r.val.φ i (r.val.domain.curve.ν z')) z v₀ := by
        rw [hlift_eq, mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
          (I'' := 𝓘(ℝ, TotalModel g (n + (α i).r))) q hφdiff hΦdiff]
        rfl
      have hparam : S.coeff t.param i = r.val.param i := congrFun ht_param i
      classical
      have hcong : ∀ {y₁ y₂} (_ : y₁ = y₂)
          {w₁ : TangentSpace 𝓘(ℝ, TotalModel g (n + (α i).r)) y₁}
          {w₂ : TangentSpace 𝓘(ℝ, TotalModel g (n + (α i).r)) y₂}
          (_ : HEq w₁ w₂) {x₁ x₂ : X} (_ : x₁ = x₂),
          (if h : y₁ ∈ (α i).family.regular ∧ w₁ ∈ (α i).family.vertical y₁ then
            (α i).lam (r.val.param i) ((α i).family.atRegular y₁ h.1) x₁ ⟨w₁, h.2⟩
          else 0) =
          (if h : y₂ ∈ (α i).family.regular ∧ w₂ ∈ (α i).family.vertical y₂ then
            (α i).lam (r.val.param i) ((α i).family.atRegular y₂ h.1) x₂ ⟨w₂, h.2⟩
          else 0) := by
        rintro y₁ _ rfl w₁ _ hw x₁ _ rfl
        cases eq_of_heq hw; rfl
      rw [hparam]
      exact hcong hfc (heq_of_eq hdw) hval_eq
    change AN.antilinearPart ((S.P.geom.norm t.base).surface.j q)
        (⇑(J.ac.endo (t.map ((S.P.geom.norm t.base).ν q))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => t.map ((S.P.geom.norm t.base).ν q')) q)) v +
      S.lam.pullback t.param t.base (fun j => (t.pts j).1)
        (fun j => ⟨hpts_smooth j, (t.pts j).2⟩) q (t.map ((S.P.geom.norm t.base).ν q)) v = 0
    rw [hdbar, hpert]
    simpa [GW.residual, ThickeningDatum.pulled, Finset.sum_apply] using
      congrFun (congrFun r.val.equation z) v₀

end Helpers

private theorem proved_aux (hTrack : NonemptyTrack) (hRem : LocalRemarkSection) :
    SliceHomeoBwdNonempty := by
  classical
  intro hC1 E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data hCO c hc τ hτ hT2 A B hAB hs a hx hloc
    S hAssem hReg hne hcenter
  letI : TopologicalSpace (ThickenedMapSpace J β (FinFam data B)) := τ B
  let α := FinFam data B
  obtain ⟨gm, hτ_eq⟩ := (hτ B).1 hne
  have hS_hol : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + S.stab.ℓ)) ω
      (fun z => ((S.P.geom.norm b).ν z).val) := by
    obtain ⟨x_atlas, hx_atlas⟩ := S.fromAtlas
    rw [hx_atlas]
    exact hatlas g (n + S.stab.ℓ) S.stab.range_ok x_atlas
  obtain ⟨i₀, Q₀, hQ₀, V₀, hV₀_open, haV₀, c_trk, w_trk, x_trk, u₀, U₀,
      hc_cont, hw_cont, hx_cont, hU₀_open, hu₀_cont, htrack_all, htrack_center⟩ :=
    hTrack hC1 M atlas J β D g n hD hatlas Idx data hCO c hc τ hτ hT2 A B hAB hs a hx hloc S hAssem hReg hne
  obtain ⟨κ₀, hκ₀_u, hκ₀_w, hκ₀_x⟩ := htrack_center
  obtain ⟨h₀_leg, iso₀, hiso₀⟩ := remarkCurve_iso_of_addMarks κ₀ S.iso
  let q_fn : ThickenedMapSpace J β α → Q₀.B × (Fin S.stab.ℓ → Q₀.T) :=
    fun y => (c_trk y, w_trk y)
  have hq0_eq : q_fn a.classOf =
      (c_trk a.classOf, fun k => (Q₀.realise (c_trk a.classOf) (κ₀.hom (S.stab.y k))).val) :=
    Prod.ext rfl (funext hκ₀_w)
  obtain ⟨U_rem, hU_rem_open, hq0_mem, c_rem, f_rem, hc_rem_cont, hf_rem_cont,
      hc_rem_0, hf_rem_0, hrem_all⟩ :=
    hRem (markedRange_iff.mp (α i₀).range_ok) S.stab.range_ok Q₀ S.P hQ₀ hS_hol
      (c_trk a.classOf) S.s (fun k => κ₀.hom (S.stab.y k)) h₀_leg iso₀
  have hq_cont : ContinuousOn q_fn V₀ :=
    hc_cont.prod (continuousOn_pi.mpr hw_cont)
  let V₁ : Set (ThickenedMapSpace J β α) := V₀ ∩ q_fn ⁻¹' U_rem
  have hV₁_open : IsOpen V₁ := hq_cont.isOpen_inter_preimage hV₀_open hU_rem_open
  have haV₁ : a.classOf ∈ V₁ := ⟨haV₀, by change q_fn a.classOf ∈ U_rem; rwa [hq0_eq]⟩
  let s_fn : ThickenedMapSpace J β α → S.P.B := fun y => c_rem (q_fn y)
  have hs_cont : ContinuousOn s_fn V₁ :=
    hc_rem_cont.comp (hq_cont.mono inter_subset_left) (fun _ hy => hy.2)
  have hs_center : s_fn a.classOf = S.s := by
    change c_rem (q_fn a.classOf) = S.s
    rw [hq0_eq]
    exact hc_rem_0
  let pts_val : ThickenedMapSpace J β α → Fin (∑ i, (α i).r) → S.P.T :=
    fun y j => f_rem (q_fn y, x_trk y (S.index.symm j).1 (S.index.symm j).2)
  have hfibre_data : ∀ y ∈ V₁, ∀ r : StableThickened J β α, r.classOf = y →
      ∃ (e : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (s_fn y)).val))
        (e_i : ∀ i : ↥B, ↥(r.val.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r),
        (∀ z, r.val.φ i₀ z ∈ U₀) ∧
        (∀ z, f_rem (q_fn y, u₀ (r.val.φ i₀ z)) = (S.P.realise (s_fn y) (e.hom z)).val) ∧
        (∀ k : Fin S.stab.ℓ,
          r.val.u (e.hom.symm ((S.P.obj (s_fn y)).val.mark (Fin.natAdd n k))) ∈ S.stab.D.interior) ∧
        (∀ j, pts_val y j =
          (S.P.realise (s_fn y) (e.hom ((e_i (S.index.symm j).1).symm (S.index.symm j).2).val)).val) := by
    intro y hy r hr
    obtain ⟨hU₀_mem, κ, hκ_u, hκ_w, hκ_x⟩ := htrack_all y hy.1 r hr
    choose z_w hz_w_eq hz_w_int using hκ_w
    choose e_i he_i_eq using hκ_x
    let y_pts : Fin S.stab.ℓ → (Q₀.obj (c_trk y)).val.curve.C := fun k => κ.hom (z_w k)
    have hq_eq : q_fn y = (c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val) :=
      Prod.ext rfl (funext hz_w_eq)
    have hq_mem : (c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val) ∈ U_rem := by
      rw [← hq_eq]; exact hy.2
    obtain ⟨h_leg, e_rem, he_rem_eq⟩ := hrem_all (c_trk y) y_pts hq_mem
    have hs_eq : c_rem (c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val) = s_fn y := by
      change _ = c_rem (q_fn y); rw [hq_eq]
    generalize hb : c_rem (c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val) = b at e_rem he_rem_eq hs_eq
    subst hs_eq
    let e_drop := dropAux_iso_of_remark e_rem
    let e : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (s_fn y)).val) :=
      κ.trans e_drop
    refine ⟨e, e_i, hU₀_mem, ?_, ?_, ?_⟩
    · intro z
      have h1 : f_rem (q_fn y, u₀ (r.val.φ i₀ z)) =
          f_rem ((c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val),
            (Q₀.realise (c_trk y) (κ.hom z)).val) := by
        rw [hq_eq, hκ_u z]
      rw [h1, he_rem_eq (κ.hom z)]
      rfl
    · intro k
      have hmk : e_rem.hom (y_pts k) =
          (S.P.obj (s_fn y)).val.mark (Fin.natAdd n k) := by
        have hnew := remarkCurve_new (n := n) (ℓ := (α i₀).r) (Q₀.obj (c_trk y)).val y_pts h_leg k
        rw [finSumFinEquiv_apply_right] at hnew
        rw [← hnew]
        exact e_rem.hom_mark (Fin.natAdd n k)
      have he_eq : e.hom (z_w k) = (S.P.obj (s_fn y)).val.mark (Fin.natAdd n k) := hmk
      rw [← he_eq, e.hom.symm_apply_apply]
      exact hz_w_int k
    · intro j
      let idx := S.index.symm j
      have h1 : pts_val y j =
          f_rem ((c_trk y, fun k => (Q₀.realise (c_trk y) (y_pts k)).val),
            (Q₀.realise (c_trk y) (κ.hom ((e_i idx.1).symm idx.2).val)).val) := by
        change f_rem (q_fn y, x_trk y idx.1 idx.2) = _
        rw [hq_eq, he_i_eq idx.1 idx.2]
      rw [h1, he_rem_eq (κ.hom ((e_i idx.1).symm idx.2).val)]
      rfl
  have hpts_cont : ContinuousOn pts_val V₁ := by
    refine continuousOn_pi.mpr fun j => ?_
    let idx := S.index.symm j
    have hpair : ContinuousOn (fun y => (q_fn y, x_trk y idx.1 idx.2)) V₁ :=
      (hq_cont.mono inter_subset_left).prod ((hx_cont idx.1 idx.2).mono inter_subset_left)
    refine hf_rem_cont.comp hpair ?_
    intro y hy
    refine ⟨hy.2, ?_⟩
    obtain ⟨_, κ, _, _, hκ_x⟩ := htrack_all y hy.1 y.out (Quotient.out_eq y)
    obtain ⟨e_i, he_i⟩ := hκ_x idx.1
    change Q₀.F.proj (x_trk y idx.1 idx.2) = c_trk y
    rw [he_i idx.2]
    exact (Q₀.realise (c_trk y) _).2
  have hpts_center : pts_val a.classOf = fun j => (S.center.pts j).val := by
    funext j
    let idx := S.index.symm j
    change f_rem (q_fn a.classOf, x_trk a.classOf idx.1 idx.2) = (S.center.pts j).val
    rw [hq0_eq, hκ₀_x idx.1 idx.2, hf_rem_0, hiso₀]
    rfl
  obtain ⟨χ_assem, hχ_nhds, _, hχ_eq⟩ := hAssem
  have hpair_cont : ContinuousOn (fun y => (s_fn y, pts_val y)) V₁ :=
    hs_cont.prod hpts_cont
  have hpair_at : ContinuousAt (fun y => (s_fn y, pts_val y)) a.classOf :=
    hpair_cont.continuousAt (hV₁_open.mem_nhds haV₁)
  have hpair_0 : (s_fn a.classOf, pts_val a.classOf) =
      (S.s, fun j => (S.center.pts j).val) := Prod.ext hs_center hpts_center
  have hχ_pre : (fun y => (s_fn y, pts_val y)) ⁻¹' {q | χ_assem q = 1} ∈ 𝓝 a.classOf :=
    hpair_at (by
      change {q | χ_assem q = 1} ∈ 𝓝 (s_fn a.classOf, pts_val a.classOf)
      rw [hpair_0]
      exact hχ_nhds)
  obtain ⟨W_χ, hW_χ_sub, hW_χ_open, haW_χ⟩ := mem_nhds_iff.mp hχ_pre
  have hdom_open : ∀ i : ↥B, ∃ W_i : Set (ThickenedMapSpace J β α),
      IsOpen W_i ∧ a.classOf ∈ W_i ∧
      ∀ y ∈ W_i, (s_fn y, fun j => pts_val y (S.index ⟨i, j⟩)) ∈ (S.lift i).domain := by
    intro i
    have hcont_i : ContinuousOn (fun y => (s_fn y, fun j => pts_val y (S.index ⟨i, j⟩))) V₁ :=
      hs_cont.prod (continuousOn_pi.mpr fun j => (continuous_apply _).comp_continuousOn hpts_cont)
    have hmem_0 : (s_fn a.classOf, fun j => pts_val a.classOf (S.index ⟨i, j⟩)) ∈
        (S.lift i).domain := by
      rw [hs_center, hpts_center]
      have hpts_i : (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) =
          listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val) := by
        funext j
        exact congrArg
          (fun p : Labels α => (S.P.realise S.s (S.iso.hom ((S.enumerate p.1).symm p.2).val)).val)
          (S.index.symm_apply_apply ⟨i, j⟩)
      rw [hpts_i]
      exact (S.central i).1
    refine ⟨V₁ ∩ (fun y => (s_fn y, fun j => pts_val y (S.index ⟨i, j⟩))) ⁻¹' (S.lift i).domain,
      hcont_i.isOpen_inter_preimage hV₁_open (S.lift i).isOpen, ⟨haV₁, hmem_0⟩, fun _ hy => hy.2⟩
  choose W_dom hW_dom_open haW_dom hW_dom_mem using hdom_open
  let V₂ : Set (ThickenedMapSpace J β α) :=
    V₁ ∩ W_χ ∩ ⋂ i : ↥B, W_dom i
  have hV₂_open : IsOpen V₂ :=
    (hV₁_open.inter hW_χ_open).inter (isOpen_iInter_of_finite hW_dom_open)
  have haV₂ : a.classOf ∈ V₂ :=
    ⟨⟨haV₁, haW_χ⟩, mem_iInter.mpr haW_dom⟩
  let D_Ψ : Set (ThickenedMapSpace J β α × ((∀ i : ↥B, (α i).C) × X)) :=
    {z | z.1 ∈ V₂ ∧ z.2.1 i₀ ∈ U₀ ∧ Q₀.F.proj (u₀ (z.2.1 i₀)) = c_trk z.1 ∧
      S.P.F.proj (f_rem (q_fn z.1, u₀ (z.2.1 i₀))) = s_fn z.1}
  have hmem_D_Ψ : ∀ y ∈ V₂, ∀ p ∈ imageOf y, (y, p) ∈ D_Ψ := by
    intro y hy p hp
    have hp' : p ∈ y.out.1.image := by
      rw [← Quotient.out_eq y] at hp
      exact hp
    obtain ⟨z, rfl⟩ := hp'
    obtain ⟨hU₀_mem, κ, hκ_u, _, _⟩ := htrack_all y hy.1.1.1 y.out (Quotient.out_eq y)
    obtain ⟨e, _, _, hf_eq, _, _⟩ := hfibre_data y hy.1.1 y.out (Quotient.out_eq y)
    refine ⟨hy, hU₀_mem z, ?_, ?_⟩
    · rw [hκ_u z]; exact (Q₀.realise (c_trk y) (κ.hom z)).2
    · rw [hf_eq z]; exact (S.P.realise (s_fn y) (e.hom z)).2
  have hf_joint_cont : ContinuousOn
      (fun z : ThickenedMapSpace J β α × ((∀ i : ↥B, (α i).C) × X) =>
        f_rem (q_fn z.1, u₀ (z.2.1 i₀))) D_Ψ := by
    have hq_fst : ContinuousOn (fun z : ThickenedMapSpace J β α × ((∀ i : ↥B, (α i).C) × X) =>
        q_fn z.1) D_Ψ :=
      (hq_cont.mono inter_subset_left).comp continuous_fst.continuousOn (fun _ hz => hz.1.1.1)
    have hu_snd : ContinuousOn (fun z : ThickenedMapSpace J β α × ((∀ i : ↥B, (α i).C) × X) =>
        u₀ (z.2.1 i₀)) D_Ψ :=
      hu₀_cont.comp ((continuous_apply i₀).comp (continuous_fst.comp continuous_snd)).continuousOn
        (fun _ hz => hz.2.1)
    exact hf_rem_cont.comp (hq_fst.prod hu_snd) (fun _ hz => ⟨hz.1.1.1.2, hz.2.2.1⟩)
  have hsep_gamma : ∀ (i : ↥B) (γ : (α i).Γ), γ ≠ 1 →
      ∃ V_ig : Set (ThickenedMapSpace J β α), IsOpen V_ig ∧ a.classOf ∈ V_ig ∧
        ∀ y ∈ V_ig, y ∈ V₂ →
          ∃ p ∈ imageOf y,
            S.lifting (pts_val y) i (f_rem (q_fn y, u₀ (p.1 i₀))) ≠ γ • p.1 i := by
    intro i γ hγ
    obtain ⟨z₀, hz₀⟩ := exists_moved_point_of_ne_one a.val i hγ
    letI := (α i).family.geom.total_hausdorff
    obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hmemW₁, hmemW₂, hdisj⟩ := t2_separation hz₀.symm
    let p₀ : (∀ k : ↥B, (α k).C) × X := (fun k => a.val.φ k z₀, a.val.u z₀)
    have hp₀_mem : p₀ ∈ imageOf a.classOf := ⟨z₀, rfl⟩
    have hD_p₀ : (a.classOf, p₀) ∈ D_Ψ := hmem_D_Ψ a.classOf haV₂ p₀ hp₀_mem
    have hlift_cont : ContinuousOn
        (fun z : ThickenedMapSpace J β α × ((∀ k : ↥B, (α k).C) × X) =>
          S.lifting (pts_val z.1) i (f_rem (q_fn z.1, u₀ (z.2.1 i₀)))) D_Ψ := by
      have hpts_i_cont : ContinuousOn
          (fun z : ThickenedMapSpace J β α × ((∀ k : ↥B, (α k).C) × X) =>
            fun j => pts_val z.1 (S.index ⟨i, j⟩)) D_Ψ :=
        continuousOn_pi.mpr fun j =>
          ((continuous_apply _).comp_continuousOn hpts_cont).comp continuous_fst.continuousOn
            (fun _ hz => hz.1.1.1)
      refine (S.lift i).smooth.continuousOn.comp (hpts_i_cont.prod hf_joint_cont) ?_
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [hz.2.2.2]
        exact hW_dom_mem i z.1 (mem_iInter.mp hz.1.2 i)
      · intro j
        dsimp only
        rw [hz.2.2.2]
        obtain ⟨e, e_i, _, _, _, hpts_eq⟩ := hfibre_data z.1 hz.1.1.1 z.1.out (Quotient.out_eq z.1)
        rw [hpts_eq (S.index ⟨i, j⟩)]
        exact (S.P.realise (s_fn z.1) _).2
    have hval_p₀ : S.lifting (pts_val a.classOf) i (f_rem (q_fn a.classOf, u₀ (p₀.1 i₀))) =
        a.val.φ i z₀ := by
      change (S.lift i).lift (fun j => pts_val a.classOf (S.index ⟨i, j⟩))
        (f_rem (q_fn a.classOf, u₀ (a.val.φ i₀ z₀))) = a.val.φ i z₀
      rw [hpts_center, hq0_eq, hκ₀_u z₀, hf_rem_0, hiso₀]
      have hpts_i : (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) =
          listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val) := by
        funext j
        exact congrArg
          (fun p : Labels α => (S.P.realise S.s (S.iso.hom ((S.enumerate p.1).symm p.2).val)).val)
          (S.index.symm_apply_apply ⟨i, j⟩)
      rw [hpts_i]
      exact (S.central i).2 z₀
    have hcont_at := hlift_cont (a.classOf, p₀) hD_p₀
    have hpre : (fun z : ThickenedMapSpace J β α × ((∀ k : ↥B, (α k).C) × X) =>
        S.lifting (pts_val z.1) i (f_rem (q_fn z.1, u₀ (z.2.1 i₀)))) ⁻¹' W₁ ∈
        𝓝[D_Ψ] (a.classOf, p₀) :=
      hcont_at (hW₁_open.mem_nhds (by dsimp only; rw [hval_p₀]; exact hmemW₁))
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
    obtain ⟨O, hO, hOsub⟩ := hpre
    rw [mem_nhds_prod_iff] at hO
    obtain ⟨V_a, hV_a, N_a, hN_a, hVN⟩ := hO
    obtain ⟨V_a', hV_a'sub, hV_a'open, haV_a'⟩ := mem_nhds_iff.mp hV_a
    have hact_cont : Continuous (fun p : (∀ k : ↥B, (α k).C) × X => γ • p.1 i) :=
      ((α i).family.actC γ).continuous.comp ((continuous_apply i).comp continuous_fst)
    have hN₂_nhds : (fun p : (∀ k : ↥B, (α k).C) × X => γ • p.1 i) ⁻¹' W₂ ∈ 𝓝 p₀ :=
      hact_cont.continuousAt (hW₂_open.mem_nhds hmemW₂)
    have hN_inter : N_a ∩ (fun p : (∀ k : ↥B, (α k).C) × X => γ • p.1 i) ⁻¹' W₂ ∈ 𝓝 p₀ :=
      Filter.inter_mem hN_a hN₂_nhds
    have hN_em : N_a ∩ (fun p : (∀ k : ↥B, (α k).C) × X => γ • p.1 i) ⁻¹' W₂ ∈
        @nhds ((∀ k : ↥B, (α k).C) × X)
          (gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) p₀ := by
      rwa [gm.compatible]
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      (@EMetric.mem_nhds_iff _ gm.metric.toPseudoEMetricSpace p₀ _).mp hN_em
    let V_ball : Set (ThickenedMapSpace J β α) :=
      {y | gm.hausdorffEdist (imageOf y) (imageOf a.classOf) < ρ}
    have hV_ball_open : IsOpen V_ball := by
      have hopen_h : @IsOpen (Set ((∀ k : ↥B, (α k).C) × X)) gm.hausdorffTopology
          {K | gm.hausdorffEdist K (imageOf a.classOf) < ρ} :=
        @EMetric.isOpen_ball _ gm.setPseudoEMetric (imageOf a.classOf) ρ
      change @IsOpen _ (τ B) V_ball
      rw [hτ_eq]
      have h1 : thickenedTopology (J := J) (β := β) (α := α) gm ≤
          TopologicalSpace.induced imageOf gm.hausdorffTopology := inf_le_left
      exact h1 _ ⟨_, hopen_h, rfl⟩
    have haV_ball : a.classOf ∈ V_ball := by
      change gm.hausdorffEdist (imageOf a.classOf) (imageOf a.classOf) < ρ
      rw [show gm.hausdorffEdist (imageOf a.classOf) (imageOf a.classOf) = 0 from
        @EMetric.hausdorffEdist_self _ gm.metric.toPseudoEMetricSpace _]
      exact hρ_pos
    refine ⟨V_a' ∩ V_ball, hV_a'open.inter hV_ball_open, ⟨haV_a', haV_ball⟩, ?_⟩
    intro y hy hyV₂
    have hinf : (letI := gm.metric; EMetric.infEdist p₀ (imageOf y) < ρ) := by
      have hcomm : gm.hausdorffEdist (imageOf a.classOf) (imageOf y) < ρ := by
        rw [show gm.hausdorffEdist (imageOf a.classOf) (imageOf y) =
            gm.hausdorffEdist (imageOf y) (imageOf a.classOf) from
          @EMetric.hausdorffEdist_comm _ gm.metric.toPseudoEMetricSpace _ _]
        exact hy.2
      exact lt_of_le_of_lt
        (@EMetric.infEdist_le_hausdorffEdist_of_mem _ gm.metric.toPseudoEMetricSpace
          p₀ (imageOf a.classOf) (imageOf y) hp₀_mem) hcomm
    obtain ⟨p, hp_img, hpp₀⟩ : ∃ p ∈ imageOf y, (letI := gm.metric; edist p₀ p < ρ) := by
      letI := gm.metric
      unfold EMetric.infEdist at hinf
      simpa [iInf_lt_iff] using hinf
    have hpp₀' : (letI := gm.metric; edist p p₀ < ρ) := by
      letI := gm.metric; rwa [edist_comm]
    have hp_in := hρ_sub hpp₀'
    have hmem1 : S.lifting (pts_val y) i (f_rem (q_fn y, u₀ (p.1 i₀))) ∈ W₁ :=
      hOsub ⟨hVN ⟨hV_a'sub hy.1, hp_in.1⟩, hmem_D_Ψ y hyV₂ p hp_img⟩
    have hmem2 : γ • p.1 i ∈ W₂ := hp_in.2
    exact ⟨p, hp_img, fun heq => Set.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)⟩
  let V_gamma : Set (ThickenedMapSpace J β α) :=
    ⋂ (i : ↥B) (γ : {γ : (α i).Γ // γ ≠ 1}), (hsep_gamma i γ.1 γ.2).choose
  have hV_gamma_open : IsOpen V_gamma :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun γ =>
      (hsep_gamma i γ.1 γ.2).choose_spec.1
  have haV_gamma : a.classOf ∈ V_gamma :=
    mem_iInter.mpr fun i => mem_iInter.mpr fun γ => (hsep_gamma i γ.1 γ.2).choose_spec.2.1
  let V : Set (ThickenedMapSpace J β α) := V₂ ∩ V_gamma
  have hV_open : IsOpen V := hV₂_open.inter hV_gamma_open
  have haV : a.classOf ∈ V := ⟨haV₂, haV_gamma⟩
  have hfull_data : ∀ y ∈ V, ∃ (t : AN.GWTuple S.input) (ht : t.IsModuliPoint S.input),
      t.base = s_fn y ∧
      (∀ j, (t.pts j).val = pts_val y j) ∧
      t.param = S.coeff.symm (sAll y) ∧
      t.graph = (fun p : (∀ k : ↥B, (α k).C) × X => (f_rem (q_fn y, u₀ (p.1 i₀)), p.2)) ''
        imageOf y ∧
      S.Same ⟨t, ht⟩ y ∧
      (y = a.classOf → t = S.center) := by
    intro y hy
    let r : StableThickened J β α := y.out
    have hr : r.classOf = y := Quotient.out_eq y
    obtain ⟨e, e_i, hU₀_mem, hf_eq, hstab_int, hpts_eq⟩ := hfibre_data y hy.1.1.1 r hr
    have hpts_proj : ∀ j, S.P.F.proj (pts_val y j) = s_fn y := by
      intro j
      rw [hpts_eq j]
      exact (S.P.realise (s_fn y) _).2
    let t : AN.GWTuple S.input :=
      { base := s_fn y
        map := fun p => r.val.u (e.hom.symm ((S.P.realise (s_fn y)).symm p))
        pts := fun j => ⟨pts_val y j, hpts_proj j⟩
        param := S.coeff.symm (sAll y) }
    have ht_map : ∀ z, t.map (S.P.realise t.base (e.hom z)) = r.val.u z := by
      intro z
      dsimp only [t]
      rw [(S.P.realise (s_fn y)).symm_apply_apply, e.hom.symm_apply_apply]
    have ht_pts : ∀ j, t.pts j =
        S.P.realise t.base (e.hom ((e_i (S.index.symm j).1).symm (S.index.symm j).2).val) := by
      intro j
      apply Subtype.ext
      exact hpts_eq j
    have ht_param : S.coeff t.param = r.val.param := by
      change S.coeff (S.coeff.symm (sAll y)) = r.val.param
      rw [LinearEquiv.apply_symm_apply, ← hr]
      rfl
    have hlift_eq : ∀ i z, S.lifting (fun j => (t.pts j).val) i
        (S.P.realise t.base (e.hom z)).val = r.val.φ i z := by
      intro i z
      have hpts_i : (fun j => (t.pts (S.index ⟨i, j⟩)).val) =
          listPoints S.P (s_fn y) (fun j => e.hom ((e_i i).symm j).val) := by
        funext j
        change pts_val y (S.index ⟨i, j⟩) = _
        rw [hpts_eq (S.index ⟨i, j⟩)]
        exact congrArg
          (fun p : Labels α => (S.P.realise (s_fn y) (e.hom ((e_i p.1).symm p.2).val)).val)
          (S.index.symm_apply_apply ⟨i, j⟩)
      have hdom_i : (s_fn y, listPoints S.P (s_fn y) (fun j => e.hom ((e_i i).symm j).val)) ∈
          (S.lift i).domain := by
        rw [← hpts_i]
        exact hW_dom_mem i y (mem_iInter.mp hy.1.2 i)
      obtain ⟨γ, hγ⟩ := lifting_gamma_exists S r (s_fn y) e i (e_i i) hdom_i
      have hγ1 : γ = 1 := by
        by_contra hne1
        have hy_ig := mem_iInter.mp (mem_iInter.mp hy.2 i) ⟨γ, hne1⟩
        obtain ⟨p, hp_img, hneq⟩ := (hsep_gamma i γ hne1).choose_spec.2.2 y hy_ig hy.1
        have hp_r : p ∈ r.val.image := by
          change p ∈ imageOf r.classOf; rwa [hr]
        obtain ⟨z', rfl⟩ := hp_r
        apply hneq
        rw [hf_eq z']
        change (S.lift i).lift (fun j => (t.pts (S.index ⟨i, j⟩)).val)
          (S.P.realise (s_fn y) (e.hom z')).val = γ • r.val.φ i z'
        rw [hpts_i]
        exact hγ z'
      subst hγ1
      change (S.lift i).lift (fun j => (t.pts (S.index ⟨i, j⟩)).val)
        (S.P.realise (s_fn y) (e.hom z)).val = r.val.φ i z
      rw [hpts_i, hγ z, one_smul]
    have hχval : χ_assem (t.base, fun j => (t.pts j).val) = 1 :=
      hW_χ_sub hy.1.1.2
    refine ⟨t, ?_, rfl, fun _ => rfl, rfl, ?_, ?_, ?_⟩
    · exact tuple_isModuliPoint S r (s_fn y) e e_i hstab_int t rfl ht_map ht_pts ht_param
        χ_assem hχ_eq hχval hlift_eq
    · ext ⟨p, x⟩
      constructor
      · rintro ⟨c_fib, hc_eq⟩
        have hp_eq : c_fib.1 = p := congrArg Prod.fst hc_eq
        have hx_eq : t.map c_fib = x := congrArg Prod.snd hc_eq
        subst hp_eq; subst hx_eq
        let z := e.hom.symm ((S.P.realise (s_fn y)).symm c_fib)
        refine ⟨(fun k => r.val.φ k z, r.val.u z), ?_, ?_⟩
        · change (fun k => r.val.φ k z, r.val.u z) ∈ imageOf y
          rw [← hr]; exact ⟨z, rfl⟩
        · refine Prod.ext ?_ rfl
          dsimp only
          rw [hf_eq z]
          simp [z]
      · rintro ⟨q_img, hq_img, hEq⟩
        have hq_r : q_img ∈ r.val.image := by
          change q_img ∈ imageOf r.classOf; rwa [hr]
        obtain ⟨z, rfl⟩ := hq_r
        refine ⟨S.P.realise (s_fn y) (e.hom z), ?_⟩
        have hp : f_rem (q_fn y, u₀ (r.val.φ i₀ z)) = p := congrArg Prod.fst hEq
        have hx : r.val.u z = x := congrArg Prod.snd hEq
        refine Prod.ext ?_ ?_
        · rw [← hp, hf_eq z]
        · simpa [t] using hx
    · refine ⟨r, hr, e, ht_param, ht_map, ?_, hlift_eq⟩
      intro i
      exact hW_dom_mem i y (mem_iInter.mp hy.1.2 i)
    · intro hy_eq
      subst hy_eq
      obtain ⟨iso_ra⟩ := Quotient.exact (s := thickenedSetoid J β α) hr
      refine gwTuple_eq hs_center ?_ ?_ rfl
      · intro c_fib
        let z := e.hom.symm ((S.P.realise (s_fn a.classOf)).symm c_fib)
        have hc_val : c_fib.1 = (S.P.realise (s_fn a.classOf) (e.hom z)).val := by
          simp [z]
        have hf_val : (S.P.realise (s_fn a.classOf) (e.hom z)).val =
            (S.P.realise S.s (S.iso.hom (iso_ra.hom.hom z))).val := by
          rw [← hf_eq z, iso_ra.φ_eq i₀ z, hq0_eq, hκ₀_u (iso_ra.hom.hom z), hf_rem_0, hiso₀]
        have hfib_eq : (⟨c_fib.1, hs_center ▸ c_fib.2⟩ : S.P.F.fibre S.s) =
            S.P.realise S.s (S.iso.hom (iso_ra.hom.hom z)) :=
          Subtype.ext (hc_val.trans hf_val)
        rw [hfib_eq]
        change r.val.u z = a.val.u (S.iso.hom.symm ((S.P.realise S.s).symm
          (S.P.realise S.s (S.iso.hom (iso_ra.hom.hom z)))))
        rw [(S.P.realise S.s).symm_apply_apply, S.iso.hom.symm_apply_apply]
        exact iso_ra.u_eq z
      · intro j
        exact congrFun hpts_center j
  let bwd : ThickenedMapSpace J β α → S.Solutions := fun y =>
    if hy : y ∈ V then ⟨(hfull_data y hy).choose, (hfull_data y hy).choose_spec.1⟩
    else ⟨S.center, hcenter⟩
  refine ⟨V, hV_open, haV, bwd, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict, continuous_induced_rng]
    have hbase_c : Continuous (fun y : ↥V => (bwd y.1).1.base) := by
      have heq : (fun y : ↥V => (bwd y.1).1.base) = fun y : ↥V => s_fn y.1 := by
        funext y
        simp only [bwd, dif_pos y.2]
        exact (hfull_data y.1 y.2).choose_spec.2.1
      rw [heq]
      exact (hs_cont.mono (fun _ hy => hy.1.1.1)).restrict
    have hpts_c : Continuous (fun y : ↥V => fun j => ((bwd y.1).1.pts j).1) := by
      have heq : (fun y : ↥V => fun j => ((bwd y.1).1.pts j).1) = fun y : ↥V => pts_val y.1 := by
        funext y j
        dsimp only [bwd]
        rw [dif_pos y.2]
        exact (hfull_data y.1 y.2).choose_spec.2.2.1 j
      rw [heq]
      exact (hpts_cont.mono (fun _ hy => hy.1.1.1)).restrict
    have hparam_c : Continuous (fun y : ↥V => (bwd y.1).1.param) := by
      have heq : (fun y : ↥V => (bwd y.1).1.param) = fun y : ↥V => S.coeff.symm (sAll y.1) := by
        funext y
        simp only [bwd, dif_pos y.2]
        exact (hfull_data y.1 y.2).choose_spec.2.2.2.1
      rw [heq]
      letI : TopologicalSpace (Coeff α) := paramTopology α
      have hsAll_c : @Continuous (ThickenedMapSpace J β α) (Coeff α) (τ B) (paramTopology α) sAll := by
        rw [hτ_eq]
        have h2 : thickenedTopology (J := J) (β := β) (α := α) gm ≤
            TopologicalSpace.induced sAll (paramTopology α) := inf_le_right
        exact @Continuous.mk _ _ (thickenedTopology (J := J) (β := β) (α := α) gm)
          (paramTopology α) sAll (fun U hU => h2 _ ⟨U, hU, rfl⟩)
      exact ((continuous_coeff_symm S).comp hsAll_c).comp continuous_subtype_val
    have hgraph_c : @Continuous ↥V (Set (S.P.T × X)) _ S.metric.hausdorffTopology
        (fun y : ↥V => (bwd y.1).1.graph) := by
      let Ψ : ThickenedMapSpace J β α × ((∀ k : ↥B, (α k).C) × X) → S.P.T × X :=
        fun z => (f_rem (q_fn z.1, u₀ (z.2.1 i₀)), z.2.2)
      have hΨ_cont : ContinuousOn Ψ D_Ψ :=
        hf_joint_cont.prod (continuous_snd.comp continuous_snd).continuousOn
      have hK_cont : @ContinuousOn (ThickenedMapSpace J β α) (Set ((∀ k : ↥B, (α k).C) × X))
          (τ B) gm.hausdorffTopology imageOf V := by
        letI : TopologicalSpace (Set ((∀ k : ↥B, (α k).C) × X)) := gm.hausdorffTopology
        have hcont : @Continuous (ThickenedMapSpace J β α) (Set ((∀ k : ↥B, (α k).C) × X))
            (τ B) gm.hausdorffTopology imageOf := by
          rw [hτ_eq]
          have h1 : thickenedTopology (J := J) (β := β) (α := α) gm ≤
              TopologicalSpace.induced imageOf gm.hausdorffTopology := inf_le_left
          exact @Continuous.mk _ _ (thickenedTopology (J := J) (β := β) (α := α) gm)
            gm.hausdorffTopology imageOf (fun U hU => h1 _ ⟨U, hU, rfl⟩)
        exact hcont.continuousOn
      have himg_cont := hausdorff_image_continuousOn gm S.metric hV_open hΨ_cont hK_cont
        (fun y _ => ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic.isCompact_imageOf y)
        (fun y hy p hp => hmem_D_Ψ y hy.1 p hp)
      have heq : (fun y : ↥V => (bwd y.1).1.graph) =
          fun y : ↥V => (fun p => Ψ (y.1, p)) '' imageOf y.1 := by
        funext y
        simp only [bwd, dif_pos y.2]
        exact (hfull_data y.1 y.2).choose_spec.2.2.2.2.1
      rw [heq]
      exact @ContinuousOn.restrict _ _ _ S.metric.hausdorffTopology _ _ himg_cont
    have h_le : (inferInstance : TopologicalSpace ↥V) ≤
        TopologicalSpace.induced (Subtype.val ∘ V.restrict bwd)
          (AN.instTopologicalSpaceGWTuple S.input) := by
      unfold AN.instTopologicalSpaceGWTuple
      rw [induced_inf, induced_inf, induced_inf,
        induced_compose, induced_compose, induced_compose, induced_compose]
      refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
      · exact continuous_iff_le_induced.mp hbase_c
      · letI : TopologicalSpace (Set (S.P.T × X)) := S.metric.hausdorffTopology
        exact continuous_iff_le_induced.mp hgraph_c
      · exact continuous_iff_le_induced.mp hpts_c
      · exact continuous_iff_le_induced.mp hparam_c
    exact continuous_iff_le_induced.mpr h_le
  · apply Subtype.ext
    simpa only [bwd, dif_pos haV] using (hfull_data a.classOf haV).choose_spec.2.2.2.2.2.2 rfl
  · intro y hy
    simp only [bwd, dif_pos hy]
    exact (hfull_data y hy).choose_spec.2.2.2.2.2.1

theorem proved : SliceHomeoBwdNonempty :=
  proved_aux
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Remark.Basic.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Basic
end
