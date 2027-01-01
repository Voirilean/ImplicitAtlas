import ImplicitAtlas.Impl.Full.GW.ChartLaws.Foot
import ImplicitAtlas.Impl.Full.GW.ChartLaws.Germ

/-!
# Continuous local fibre-identification germ, lift assembly, and topology basis

Three helpers for proving openness of `chartPsi`:
1. `exists_family_germ_map`: upgrades `ChartLaws.Germ.exists_family_germ` to also return the
   continuous map `Ψ : PatchLabels Q d.r × Q.T → d.C` on `Label.domain U'` that matches the
   central fibre identification at `⟨q₀, y₀⟩` and every nearby fibre identification on the nose.
2. `incident_identified_of_family_map`: builds `d.incident` and `d.IsFibreIdentification` for
   a prescribed map `φ` agreeing with `Ψ`.
3. `lift_stable_of_identifications` and `thickenedTopology_nhds_decomp`: assembles a lift in
   `zeroLocus data β I K` and unpacks open neighborhoods in `thickenedTopology`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GermMap

section Germ

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M}

set_option maxHeartbeats 2000000 in
/-- Continuous local family germ: near `⟨q₀, y₀⟩`, produces an open set `U'` in `PatchLabels Q d.r`
and a continuous map `Ψ : PatchLabels Q d.r × Q.T → d.C` on `Label.domain U'` that reproduces the
central fibre identification at `⟨q₀, y₀⟩` and a valid fibre identification at every `z ∈ U'`. -/
theorem exists_family_germ_map
    (hol : atlas.Holomorphic) {ℓ : ℕ} (hℓ : stableRange g (n + ℓ))
    (d : ThickeningDatum g n atlas J)
    (Q : CurvePatch g (n + ℓ)) (hQ : CurvePatchHolomorphic Q) (q₀ : Q.B)
    (y₀ : Fin d.r → (Q.obj q₀).val.curve.C)
    (hleg₀ : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩) (m₀ : d.M)
    (hC₀ : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (d.family.obj m₀).val) :
    letI : TopologicalSpace (PatchLabels Q d.r) := Label.labelTop Q d.r
    ∃ (U' : Set (PatchLabels Q d.r)) (Ψ : PatchLabels Q d.r × Q.T → d.C),
      IsOpen U' ∧ (⟨q₀, y₀⟩ : PatchLabels Q d.r) ∈ U' ∧
      ContinuousOn Ψ (Label.domain (P := Q) U') ∧
      (∀ x, Ψ (⟨q₀, y₀⟩, (Q.realise q₀ x).val) = (d.family.realise m₀ (hC₀.hom x)).val) ∧
      ∀ z ∈ U', ∃ hleg : Label.valid (n := n) (ℓ := ℓ) (P := Q) z,
        ∃ (m : d.M) (τ : Equiv.Perm (Fin d.r))
          (i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) z hleg)
            (reindex (n := n) (d.family.obj m).val τ)),
          ∀ x, Ψ (z, (Q.realise z.1 x).val) = (d.family.realise m (i.hom x)).val := by
  classical
  letI : TopologicalSpace (PatchLabels Q d.r) := Label.labelTop Q d.r
  have hr : stableRange g (n + d.r) := markedRange_iff.mp d.range_ok
  let cls : StableClasses g (n + d.r) :=
    DM.DMcoarsePoint (markedRelation g (n + d.r)) (d.family.obj m₀)
  let Pc : CurvePatch g (n + d.r) := atlas.charts g (n + d.r) hr cls
  have hPc : CurvePatchHolomorphic Pc := hol g (n + d.r) hr cls
  obtain ⟨s₀, hs₀⟩ := atlas.covers g (n + d.r) hr cls
  obtain ⟨_, ⟨iso₀, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + d.r)) (d.family.obj m₀) (Pc.obj s₀)).mp hs₀.symm
  let aux₀ : AuxiliaryIso (n := n) (d.family.obj m₀) (Pc.obj s₀) 1 :=
    { lift := iso₀.lift
      hom := iso₀.hom
      hom_ν := iso₀.hom_ν
      hom_mark := fun k => (iso₀.hom_mark k).trans (by
        change (Pc.obj s₀).val.mark k = (Pc.obj s₀).val.mark (auxIndex n 1 k)
        congr 1
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        rcases x with j | j <;> simp [auxIndex]) }
  obtain ⟨f, ud, hm₀, hf_m₀, hud_src, hud_tgt, -, -, -, -, hud_center, hfib⟩ :=
    (d.presentation cls).1 m₀ s₀ 1 aux₀
  let hiso : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (Pc.obj s₀).val := hC₀.trans iso₀
  obtain ⟨U, c, F, hU_open, hU_mem, hc_cont, hF_cont, hc_center, hF_center, hU⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark.exists_local_remarking
      hℓ hr Q hQ Pc hPc q₀ y₀ hleg₀ s₀ hiso
  let U' : Set (PatchLabels Q d.r) := U ∩ c ⁻¹' f.target
  have hU'_open : IsOpen U' := hc_cont.isOpen_inter_preimage hU_open f.open_target
  have hU'_mem : (⟨q₀, y₀⟩ : PatchLabels Q d.r) ∈ U' := by
    refine ⟨hU_mem, ?_⟩
    change c ⟨q₀, y₀⟩ ∈ f.target
    rw [hc_center, ← hf_m₀]
    exact f.map_source hm₀
  let Ψ : PatchLabels Q d.r × Q.T → d.C := fun p => ud.symm (F p)
  have hF_maps : MapsTo F (Label.domain (P := Q) U') ud.target := by
    rintro ⟨z, pt⟩ ⟨hzU', hproj⟩
    obtain ⟨_, i, hi⟩ := hU z hzU'.1
    obtain ⟨x, hx⟩ := (Q.realise z.1).surjective ⟨pt, hproj⟩
    have hpt : (Q.realise z.1 x).val = pt := congrArg Subtype.val hx
    rw [← hpt, hi x, hud_tgt, mem_preimage]
    have hp : Pc.F.proj (Pc.realise (c z) (i.hom x)).val = c z := (Pc.realise _ _).property
    rw [hp]
    exact hzU'.2
  have hΨ_cont : ContinuousOn Ψ (Label.domain (P := Q) U') :=
    ud.continuousOn_symm.comp (hF_cont.mono fun _ hp => ⟨hp.1.1, hp.2⟩) hF_maps
  refine ⟨U', Ψ, hU'_open, hU'_mem, hΨ_cont, ?_, ?_⟩
  · intro x
    dsimp only [Ψ]
    rw [hF_center x]
    have hcent : ud (d.family.realise m₀ (hC₀.hom x)).val =
        (Pc.realise s₀ (hiso.hom x)).val := hud_center (hC₀.hom x)
    rw [← hcent]
    refine ud.left_inv ?_
    rw [hud_src, mem_preimage]
    have hp : d.family.F.proj (d.family.realise m₀ (hC₀.hom x)).val = m₀ :=
      (d.family.realise _ _).property
    rw [hp]
    exact hm₀
  · intro z hzU'
    obtain ⟨hz, i, hi⟩ := hU z hzU'.1
    let m := f.symm (c z)
    have hm : m ∈ f.source := f.map_target hzU'.2
    have hfm : f m = c z := f.right_inv hzU'.2
    obtain ⟨τ, e, he⟩ := hfib m hm
    have key : ∀ s : Pc.B, s = c z →
        ∀ (e : AuxiliaryIso (n := n) (d.family.obj m) (Pc.obj s) τ),
        (∀ x, ud (d.family.realise m x).val = (Pc.realise s (e.hom x)).val) →
        ∃ i' : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) z hz)
          (reindex (n := n) (d.family.obj m).val τ.symm),
          ∀ x, ud.symm (F (z, (Q.realise z.1 x).val)) = (d.family.realise m (i'.hom x)).val := by
      intro s hs e he
      subst hs
      refine ⟨{
        lift := i.lift.trans e.lift.symm
        hom := i.hom.trans e.hom.symm
        hom_ν := fun w => by
          apply e.hom.injective
          change e.hom (e.hom.symm (i.hom _)) =
            e.hom ((d.family.obj m).val.curve.ν (e.lift.symm (i.lift w)))
          rw [e.hom.apply_symm_apply, e.hom_ν, e.lift.apply_symm_apply]
          exact i.hom_ν w
        hom_mark := fun k => by
          apply e.hom.injective
          change e.hom (e.hom.symm (i.hom _)) =
            e.hom ((d.family.obj m).val.mark (auxIndex n τ.symm k))
          rw [e.hom.apply_symm_apply, i.hom_mark, e.hom_mark]
          change _ = (Pc.obj (c z)).val.mark (auxIndex n τ (auxIndex n τ.symm k))
          rw [ChartLaws.Foot.auxIndex_cancel] }, fun x => ?_⟩
      rw [hi x]
      have h1 : ud (d.family.realise m (e.hom.symm (i.hom x))).val =
          (Pc.realise (c z) (i.hom x)).val := by
        rw [he (e.hom.symm (i.hom x)), e.hom.apply_symm_apply]
      rw [← h1]
      refine ud.left_inv ?_
      rw [hud_src, mem_preimage]
      have hp : d.family.F.proj (d.family.realise m (e.hom.symm (i.hom x))).val = m :=
        (d.family.realise _ _).property
      rw [hp]
      exact hm
    obtain ⟨i', hi'⟩ := key (f m) hfm e he
    exact ⟨hz, m, τ.symm, i', hi'⟩

/-- Like `ChartLaws.Germ.incident_identified_of_family`, returning `IsFibreIdentification` for the
specific map `φ` agreeing with the isomorphism `ι`. -/
theorem incident_identified_of_family_map
    (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n) (u : A.curve.C → X)
    (hsm : A.curve.IsSmooth 𝓘(ℝ, E) u)
    (z : Fin d.r → A.curve.C) (hz_int : ∀ j, u (z j) ∈ d.D.interior)
    (hz_inj : Function.Injective z) (hz_all : ∀ w, u w ∈ d.D.carrier → ∃ j, z j = w)
    (hz_nspec : ∀ j, z j ∉ specialPoints A)
    (hz_surj : ∀ j, Function.Surjective (normalDerivative d.D A u (z j)))
    (m : d.M) (τ : Equiv.Perm (Fin d.r)) (φ : A.curve.C → d.C)
    (hiso : ∀ hz : legalMarks A.curve.ν (Fin.append A.mark z),
      ∃ ι : MarkedCurve.Iso
        (⟨A.curve, Fin.append A.mark z, hz, A.genus_eq⟩ : MarkedCurve g (n + d.r))
        (reindex (n := n) (d.family.obj m).val τ),
        ∀ w, φ w = (d.family.realise m (ι.hom w)).val) :
    ∃ h : d.incident A u, d.IsFibreIdentification A u h φ := by
  classical
  have hbij : Function.Bijective
      (fun j => (⟨z j, (hz_int j).1⟩ : ↥(u ⁻¹' d.D.carrier))) := by
    refine ⟨fun j k h => hz_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hz_all w hw
    exact ⟨j, Subtype.ext hj⟩
  let e' : ↥(u ⁻¹' d.D.carrier) ≃ Fin d.r := (Equiv.ofBijective _ hbij).symm
  have hextra : d.extra (A := A) (u := u) e' = z := funext fun j => rfl
  have hinc : d.incident A u := by
    refine (meetsExactly_iff _ _ _ _).mpr ⟨⟨hsm, ?_, ?_⟩, ⟨e'⟩⟩
    · refine eq_empty_of_forall_not_mem fun w hw => ?_
      have hw' : u w ∈ d.D.bdry := hw
      obtain ⟨j, rfl⟩ := hz_all w (d.D.bdry_subset hw')
      exact (hz_int j).2 hw'
    · intro w hw
      obtain ⟨j, rfl⟩ := hz_all w hw
      exact ⟨hz_nspec j, hz_surj j⟩
  have hleg : legalMarks A.curve.ν (Fin.append A.mark z) := by
    have h := d.extra_legal hinc e'
    rwa [hextra] at h
  obtain ⟨ι, hφ⟩ := hiso hleg
  exact ⟨hinc, e', m, τ, ι, hφ⟩

end Germ

section LiftAndBasis

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

/-- Assembles a `K`-thickened lift of `r : StableThickened J β (FinFam data I)` from fibre
identifications for each `k ∈ K \ I`, with zero parameters on `K \ I`. -/
def liftStableOfIdentifications {I K : Finset Idx} (hIK : I ⊆ K)
    (r : StableThickened J β (FinFam data I))
    (inc : ∀ k : ↥K, k.1 ∉ I → (data k.1).incident r.1.domain r.1.u)
    (φ : ∀ k : ↥K, k.1 ∉ I → r.1.domain.curve.C → (data k.1).C)
    (hid : ∀ k : ↥K, (hk : k.1 ∉ I) →
      (data k.1).IsFibreIdentification r.1.domain r.1.u (inc k hk) (φ k hk)) :
    StableThickened J β (FinFam data K) :=
  let incK : ∀ k : ↥K, (FinFam data K k).incident r.1.domain r.1.u := fun k =>
    if hk : k.1 ∈ I then r.1.incident ⟨k.1, hk⟩ else inc k hk
  let φK : ∀ k : ↥K, r.1.domain.curve.C → (FinFam data K k).C := fun k =>
    if hk : k.1 ∈ I then r.1.φ ⟨k.1, hk⟩ else φ k hk
  let idK : ∀ k : ↥K, (FinFam data K k).IsFibreIdentification r.1.domain r.1.u (incK k) (φK k) :=
    fun k => by
      dsimp only [incK, φK]
      split_ifs with hk
      · exact r.1.identifies ⟨k.1, hk⟩
      · exact hid k hk
  let paramK : ∀ k : ↥K, (FinFam data K k).E := fun k =>
    if hk : k.1 ∈ I then r.1.param ⟨k.1, hk⟩ else 0
  have hparam_zero : ∀ k : ↥K, k ∉ Set.range (inclEmb hIK) → paramK k = 0 := by
    intro k hk
    have hkI : k.1 ∉ I := fun hI => hk ⟨⟨k.1, hI⟩, Subtype.ext rfl⟩
    exact dif_neg hkI
  have hφK_incl : ∀ i : ↥I, φK (inclEmb hIK i) = r.1.φ i := fun i => dif_pos i.2
  have hparamK_incl : ∀ i : ↥I, paramK (inclEmb hIK i) = r.1.param i := fun i => dif_pos i.2
  let b : ThickenedMap J β (FinFam data K) :=
    { domain := r.1.domain
      u := r.1.u
      smooth := r.1.smooth
      incident := incK
      φ := φK
      identifies := idK
      param := paramK
      equation := by
        have hr := residual_restrict (inclEmb hIK)
          (normalizedDbar J r.1.domain.curve.surface r.1.domain.curve.ν r.1.u)
          (fun k => (FinFam data K k).pulled r.1.domain r.1.u (φK k))
          paramK hparam_zero
        rw [← hr]
        have hcongr : residual
            (normalizedDbar J r.1.domain.curve.surface r.1.domain.curve.ν r.1.u)
            (fun i : ↥I => (FinFam data K (inclEmb hIK i)).pulled r.1.domain r.1.u
              (φK (inclEmb hIK i)))
            (fun i : ↥I => paramK (inclEmb hIK i)) =
          residual
            (normalizedDbar J r.1.domain.curve.surface r.1.domain.curve.ν r.1.u)
            (fun i : ↥I => (FinFam data I i).pulled r.1.domain r.1.u (r.1.φ i))
            r.1.param :=
          residual_congr _ _ _ _ _ (fun i => by rw [hφK_incl i, hparamK_incl i]; rfl)
        exact hcongr.trans r.1.equation
      represents := r.1.represents }
  have hb_stable : b.IsStable := by
    refine Set.Finite.subset r.2 ?_
    rintro τ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun i z => ?_⟩
    have h := h4 (inclEmb hIK i) z
    simpa [b, hφK_incl i] using h
  ⟨b, hb_stable⟩

theorem liftStableOfIdentifications_mem_zeroLocus {I K : Finset Idx} (hIK : I ⊆ K)
    (r : StableThickened J β (FinFam data I))
    (inc : ∀ k : ↥K, k.1 ∉ I → (data k.1).incident r.1.domain r.1.u)
    (φ : ∀ k : ↥K, k.1 ∉ I → r.1.domain.curve.C → (data k.1).C)
    (hid : ∀ k : ↥K, (hk : k.1 ∉ I) →
      (data k.1).IsFibreIdentification r.1.domain r.1.u (inc k hk) (φ k hk)) :
    (liftStableOfIdentifications hIK r inc φ hid).classOf ∈ zeroLocus data β I K :=
  fun _ hk => dif_neg hk

theorem forget_liftStableOfIdentifications {I K : Finset Idx} (hIK : I ⊆ K)
    (hst : ForgetStable (data := data) β I K hIK)
    (r : StableThickened J β (FinFam data I))
    (inc : ∀ k : ↥K, k.1 ∉ I → (data k.1).incident r.1.domain r.1.u)
    (φ : ∀ k : ↥K, k.1 ∉ I → r.1.domain.curve.C → (data k.1).C)
    (hid : ∀ k : ↥K, (hk : k.1 ∉ I) →
      (data k.1).IsFibreIdentification r.1.domain r.1.u (inc k hk) (φ k hk)) :
    forget hst (liftStableOfIdentifications hIK r inc φ hid).classOf
        (liftStableOfIdentifications_mem_zeroLocus hIK r inc φ hid) =
      r.classOf := by
  have hy := liftStableOfIdentifications_mem_zeroLocus hIK r inc φ hid
  rw [forget_mk hst (liftStableOfIdentifications hIK r inc φ hid) hy hy]
  exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
    hom := MarkedCurve.Iso.refl _
    u_eq := fun _ => rfl
    φ_eq := fun i x => congrFun (dif_pos i.2) x
    param_eq := fun i => dif_pos i.2 }⟩

/-- Unpacks an open neighborhood in `thickenedTopology gm` into a positive Hausdorff radius and
coordinate-wise open neighborhoods of the parameters. -/
theorem thickenedTopology_nhds_decomp {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    {y : ThickenedMapSpace J β α} {U : Set (ThickenedMapSpace J β α)}
    (hU : @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) U) (hy : y ∈ U) :
    ∃ (δ : ℝ) (Wp : ∀ i : ι, Set (α i).E),
      0 < δ ∧
      (∀ i, @IsOpen _ (moduleTopology ℝ (α i).E) (Wp i) ∧ sParam i y ∈ Wp i) ∧
      ∀ y' : ThickenedMapSpace J β α,
        gm.hausdorffEdist (imageOf y') (imageOf y) < ENNReal.ofReal δ →
        (∀ i, sParam i y' ∈ Wp i) → y' ∈ U := by
  letI : TopologicalSpace (Set ((∀ i : ι, (α i).C) × X)) := gm.hausdorffTopology
  letI : ∀ i : ι, TopologicalSpace (α i).E := fun i => moduleTopology ℝ (α i).E
  have hnhds : U ∈ @nhds _ (thickenedTopology (J := J) (β := β) (α := α) gm) y := by
    letI : TopologicalSpace (ThickenedMapSpace J β α) :=
      thickenedTopology (J := J) (β := β) (α := α) gm
    exact hU.mem_nhds hy
  rw [thickenedTopology, nhds_inf, Filter.mem_inf_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_eq⟩ := hnhds
  rw [nhds_induced, Filter.mem_comap] at hU₁ hU₂
  obtain ⟨H₁, hH₁, hH₁_sub⟩ := hU₁
  obtain ⟨H₂, hH₂, hH₂_sub⟩ := hU₂
  -- Unpack Hausdorff ball from `H₁ ∈ @nhds _ gm.hausdorffTopology (imageOf y)`
  have hball : ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set ((∀ i : ι, (α i).C) × X),
        gm.hausdorffEdist S (imageOf y) < ENNReal.ofReal δ → S ∈ H₁ := by
    letI := gm.setPseudoEMetric
    obtain ⟨r, hr_pos, hr_sub⟩ := EMetric.mem_nhds_iff.mp hH₁
    obtain ⟨δ, -, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr_pos
    refine ⟨δ, ENNReal.ofReal_pos.mp hδ_pos, fun S hS => hr_sub ?_⟩
    exact lt_trans (by simpa [edist_comm] using hS) hδ_lt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hball
  -- Unpack product neighborhood from `H₂ ∈ @nhds _ (paramTopology α) (sAll y)`
  have hprod : ∃ Wp : ∀ i : ι, Set (α i).E,
      (∀ i, @IsOpen _ (moduleTopology ℝ (α i).E) (Wp i) ∧ sParam i y ∈ Wp i) ∧
      ∀ p : ∀ i : ι, (α i).E, (∀ i, p i ∈ Wp i) → p ∈ H₂ := by
    obtain ⟨S, hS_sub, hS_open, hy_S⟩ := mem_nhds_iff.mp hH₂
    obtain ⟨Wp, hWp, hWp_sub⟩ := isOpen_pi_iff'.mp hS_open (sAll y) hy_S
    exact ⟨Wp, hWp, fun p hp => hS_sub (hWp_sub fun i _ => hp i)⟩
  obtain ⟨Wp, hWp, hWp_sub⟩ := hprod
  refine ⟨δ, Wp, hδ_pos, hWp, fun y' hhd hp => ?_⟩
  rw [hU_eq]
  exact ⟨hH₁_sub (hδ_sub (imageOf y') hhd), hH₂_sub (hWp_sub (sAll y') hp)⟩

end LiftAndBasis

end ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GermMap
end
