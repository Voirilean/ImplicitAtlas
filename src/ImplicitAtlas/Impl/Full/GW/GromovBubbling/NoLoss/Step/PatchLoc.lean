import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Rigid Patch Localization and Exact Disc Energy for Bubbling

For a rigid marked sequence `S : Bubbling.Marked D a` and a concentration point `q₀`, this module:
1. Extracts a diagonal subsequence stabilizing `S.concentration q₀` across all further subsequences.
2. Lifts `S` (on a subsequence) to a `CurvePatch P` with `b k → b0`, `y0 ∈ P.F.fibre b0` unique
   with `P.total y0 = q₀`, trivial stabilizer on all `b k`, and `P.total` preimage localization
   into any open neighbourhood `W` of `y0`.
3. Proves exact equality between `localEnergy` on an injective holomorphic disc in the smooth
   locus of a rigid fibre and `surfaceEnergy` on the corresponding `intoUniversal` preimage.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget

open private stableRange_of_rigid from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
open private stableRange_of_isStable from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X} {J : TameJ M}
  {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}

/-! ### Section 1: Diagonal subsequence stabilizing concentration at a point -/

/-- Extract a subsequence along which `ballEnergy q (1 / (j + 1))` converges for every `j : ℕ`,
so that `concentration q` is invariant under all further subsequences. -/
theorem exists_concentration_stable_subseq
    (hE : EnergyFacts J) (S : Bubbling.Marked D a)
    (q : PointedClasses g (n + S.ℓ)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
        ((S.sub φ hφ).sub ψ hψ).concentration q = (S.sub φ hφ).concentration q := by
  classical
  obtain ⟨C, hC⟩ := hE.bound β g n
  have hle : ∀ (j k : ℕ), S.ballEnergy q (1 / (j + 1 : ℝ)) k ≤ (C : ℝ≥0∞) := fun j k =>
    (Maximizer.surfaceEnergy_mono _ _ (Set.subset_univ _)).trans (hC (a (S.idx k)))
  let x : ℕ → (ℕ → Set.Icc (0 : ℝ) (C : ℝ)) := fun k j =>
    ⟨(S.ballEnergy q (1 / (j + 1 : ℝ)) k).toReal,
      ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using hle j k)⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := ℕ → Set.Icc (0 : ℝ) (C : ℝ))).tendsto_subseq
      (x := x) (fun _ => Set.mem_univ _)
  have hlim_j : ∀ j : ℕ,
      Tendsto (fun k => S.ballEnergy q (1 / (j + 1 : ℝ)) (φ k)) atTop
        (𝓝 (ENNReal.ofReal (L j).val)) := by
    intro j
    have hj_real : Tendsto (fun k => (S.ballEnergy q (1 / (j + 1 : ℝ)) (φ k)).toReal)
        atTop (𝓝 (L j).val) := by
      have h1 : Tendsto (fun k => x (φ k) j) atTop (𝓝 (L j)) :=
        (continuous_apply j).continuousAt.tendsto.comp hlim
      exact continuous_subtype_val.continuousAt.tendsto.comp h1
    have hj_enn : Tendsto (fun k => ENNReal.ofReal (S.ballEnergy q (1 / (j + 1 : ℝ)) (φ k)).toReal)
        atTop (𝓝 (ENNReal.ofReal (L j).val)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hj_real
    refine hj_enn.congr fun k => ?_
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt (hle j (φ k)) ENNReal.coe_lt_top).ne
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  apply le_antisymm
  · -- `((S.sub φ).sub ψ).concentration q ≤ (S.sub φ).concentration q`
    refine le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    have hdj : (1 / (j + 1 : ℝ)) ≤ δ := hj.le
    have hdj_pos : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
    have h1 : ((S.sub φ hφ).sub ψ hψ).concentration q ≤
        liminf (((S.sub φ hφ).sub ψ hψ).ballEnergy q (1 / (j + 1 : ℝ))) atTop :=
      iInf_le_of_le (1 / (j + 1 : ℝ)) (iInf_le_of_le hdj_pos le_rfl)
    have hconv_sub : Tendsto (((S.sub φ hφ).sub ψ hψ).ballEnergy q (1 / (j + 1 : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (L j).val)) := (hlim_j j).comp hψ.tendsto_atTop
    have hconv : Tendsto ((S.sub φ hφ).ballEnergy q (1 / (j + 1 : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (L j).val)) := hlim_j j
    rw [hconv_sub.liminf_eq, ← hconv.liminf_eq] at h1
    refine h1.trans (liminf_le_liminf (Eventually.of_forall fun k => ?_)
      (by isBoundedDefault) (by isBoundedDefault))
    exact Maximizer.surfaceEnergy_mono _ _ fun w hw => lt_of_lt_of_le hw hdj
  · exact concentration_mono_sub (S.sub φ hφ) ψ hψ q

/-! ### Section 2: Coarse projection of a concentration point and rigid patch localization -/

/-- Any point with positive concentrating energy lies in the fibre over the limit curve `S.C`. -/
theorem coarseProj_eq_of_concentration_pos (hD : D.DMCompatible)
    (S : Bubbling.Marked D a) {q : PointedClasses g (n + S.ℓ)}
    (hq : 0 < S.concentration q) :
    UniversalCurve.coarseProjQuot (markedRelation g (n + S.ℓ)) q =
      DMcoarsePoint (markedRelation g (n + S.ℓ)) S.C := by
  classical
  letI := D.curves.points g (n + S.ℓ)
  letI := D.curves.curves g (n + S.ℓ)
  have hsr : stableRange g (n + S.ℓ) :=
    stableRange_of_isStable S.C.val S.C.property
  obtain ⟨⟨A, hA⟩, -⟩ := hD
  obtain ⟨-, hatlas, -, -⟩ := hA g (n + S.ℓ) hsr
  obtain ⟨-, hT2S, -, -, hcoarse, -, -, -⟩ := hatlas
  have hpts : ∀ m : ℕ, ∃ᶠ k in atTop,
      ∃ w : (a (S.idx k)).domain.curve.N,
        dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) q <
          1 / (m + 1 : ℝ) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hli : 0 < liminf (S.ballEnergy q (1 / (m + 1 : ℝ))) atTop :=
      lt_of_lt_of_le hq (iInf_le_of_le _ (iInf_le_of_le hm_pos le_rfl))
    rw [Filter.frequently_iff]
    intro U hU
    by_contra hno
    push_neg at hno
    have hzero : ∀ᶠ k in atTop, S.ballEnergy q (1 / (m + 1 : ℝ)) k = 0 := by
      filter_upwards [hU] with k hk
      have hemp : {w : (a (S.idx k)).domain.curve.N |
          dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) q <
            1 / (m + 1 : ℝ)} = ∅ := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hno k hk w
      unfold Bubbling.Marked.ballEnergy
      rw [hemp]
      unfold surfaceEnergy
      refine le_antisymm (iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun _ => ?_)
        (zero_le _)
      refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
      have hVe : V z = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
        exact (h1 z hz).2.2 ⟨u, hu, rfl⟩
      simp [localEnergy, hVe]
    have hli0 : liminf (S.ballEnergy q (1 / (m + 1 : ℝ))) atTop = 0 := by
      rw [liminf_congr hzero]
      exact tendsto_const_nhds.liminf_eq
    exact hli.ne' hli0
  obtain ⟨k, hk, hw⟩ := extraction_forall_of_frequently hpts
  choose w hwd using hw
  have htend : Tendsto (fun m => intoUniversal (S.L (k m)).curve
      ((a (S.idx (k m))).domain.curve.ν (w m))) atTop (𝓝 q) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hwd m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hcoarse.tendsto q).comp htend
  have h2 := S.conv.comp hk.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

/-- In a rigid patch, any open neighbourhood `W` of the unique preimage `y0` of `q₀` contains
all points over a small base neighbourhood `U_B ∋ b0` whose image under `P.total` is within `δ`
of `q₀`. -/
theorem total_preimage_subset_of_rigid {m : ℕ}
    (P : CurvePatch g m) [MetricSpace (StableClasses g m)] [MetricSpace (PointedClasses g m)]
    (htc : Continuous P.total)
    (htg : ∀ z w, P.total z = P.total w ↔ ∃ γ : P.G, γ • z = w)
    {b0 : P.B} {y0 : P.T} (hy0_fib : P.F.proj y0 = b0)
    (hstab : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    {W : Set P.T} (hWo : IsOpen W) (hy0W : y0 ∈ W) :
    ∃ (δ : ℝ) (U_B : Set P.B), 0 < δ ∧ IsOpen U_B ∧ b0 ∈ U_B ∧
      ∀ z : P.T, P.F.proj z ∈ U_B → dist (P.total z) (P.total y0) < δ → z ∈ W := by
  classical
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  -- Pick a compact neighbourhood K of b0 disjoint from {γ • b0 | γ ≠ 1}
  set χB := chartAt (BaseModel g m) b0 with hχB
  have hb0s : b0 ∈ χB.source := mem_chart_source _ b0
  have hb0t : χB b0 ∈ χB.target := mem_chart_target _ b0
  have hopen_avoid : IsOpen {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0} := by
    have hfin : ({b : P.B | ∃ γ : P.G, γ ≠ 1 ∧ b = γ • b0} : Set P.B).Finite :=
      (Set.finite_univ.image (fun γ : P.G => γ • b0)).subset fun b ⟨γ, _, h⟩ =>
        ⟨γ, Set.mem_univ _, h.symm⟩
    convert hfin.isClosed.isOpen_compl using 1
    ext b
    simp
  have hb0_avoid : b0 ∈ {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0} := fun γ hγ h =>
    hγ (hstab γ h.symm)
  have hV_open : IsOpen (χB.source ∩ {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0}) :=
    χB.open_source.inter hopen_avoid
  have himg_open : IsOpen (χB.target ∩
      χB.symm ⁻¹' (χB.source ∩ {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0})) :=
    χB.continuousOn_symm.isOpen_inter_preimage χB.open_target hV_open
  have hmem_img : χB b0 ∈ χB.target ∩
      χB.symm ⁻¹' (χB.source ∩ {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0}) := by
    refine ⟨hb0t, ?_⟩
    simp only [Set.mem_preimage, χB.left_inv hb0s]
    exact ⟨hb0s, hb0_avoid⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp himg_open (χB b0) hmem_img
  set K : Set P.B := χB.symm '' Metric.closedBall (χB b0) (r / 2) with hK
  have hcb_sub : Metric.closedBall (χB b0) (r / 2) ⊆
      χB.target ∩ χB.symm ⁻¹' (χB.source ∩ {b : P.B | ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0}) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (χB b0) (r / 2)).image_of_continuousOn
      (χB.continuousOn_symm.mono (hcb_sub.trans Set.inter_subset_left))
  have hK_avoid : ∀ b ∈ K, ∀ γ : P.G, γ ≠ 1 → b ≠ γ • b0 := by
    rintro b ⟨v, hv, rfl⟩ γ hγ
    exact (hcb_sub hv).2.2 γ hγ
  set U_B : Set P.B := χB.source ∩ χB ⁻¹' Metric.ball (χB b0) (r / 2) with hUB
  have hUB_open : IsOpen U_B :=
    χB.continuousOn.isOpen_inter_preimage χB.open_source Metric.isOpen_ball
  have hb0_UB : b0 ∈ U_B := ⟨hb0s, Metric.mem_ball_self (half_pos hr_pos)⟩
  have hUB_K : U_B ⊆ K := by
    intro b hb
    refine ⟨χB b, Metric.ball_subset_closedBall hb.2, χB.left_inv hb.1⟩
  -- F := (P.F.proj ⁻¹' K) \ W is compact and P.total '' F does not contain P.total y0
  set F : Set P.T := (P.F.proj ⁻¹' K) \ W with hF
  have hF_comp : IsCompact F := (P.proper K hK_comp).diff hWo
  have hq0_not_mem : P.total y0 ∉ P.total '' F := by
    rintro ⟨z, ⟨hzK, hznW⟩, hzeq⟩
    obtain ⟨γ, hγz⟩ := (htg z y0).mp hzeq
    have hγb : γ • P.F.proj z = b0 := by
      rw [← P.equivariant γ z, hγz, hy0_fib]
    have hbz : P.F.proj z = γ⁻¹ • b0 := by
      rw [← hγb, inv_smul_smul]
    have hγinv : γ⁻¹ = 1 := by
      by_contra hne
      exact hK_avoid (P.F.proj z) hzK γ⁻¹ hne hbz
    have hγ1 : γ = 1 := inv_eq_one.mp hγinv
    rw [hγ1, one_smul] at hγz
    exact hznW (hγz ▸ hy0W)
  have hclosed : IsClosed (P.total '' F) := (hF_comp.image htc).isClosed
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (P.total y0) hq0_not_mem
  refine ⟨δ, U_B, hδ_pos, hUB_open, hb0_UB, fun z hzUB hzdist => ?_⟩
  by_contra hznW
  have hzF : z ∈ F := ⟨hUB_K hzUB, hznW⟩
  exact hδ_sub (Metric.mem_ball.mpr hzdist) ⟨z, hzF, rfl⟩

/-- Lift a rigid marked sequence `S` (on a subsequence) into a `CurvePatch P` with `b k → b0`,
unique `y0 ∈ P.F.fibre b0` over `q₀`, trivial stabilizer on `b0` and all `b k`, and curve
isomorphisms `e k : MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).curve.val`. -/
theorem exists_rigid_patch_lift (hD : D.DMCompatible)
    (S : Bubbling.Marked D a) (hR : S.Rigid)
    {q₀ : PointedClasses g (n + S.ℓ)} (hq₀ : 0 < S.concentration q₀) :
    letI := D.curves.curves g (n + S.ℓ)
    letI := D.curves.points g (n + S.ℓ)
    ∃ (P : CurvePatch g (n + S.ℓ)) (_ : CurvePatchHolomorphic P)
      (_ : patchTopology D.curves P) (b0 : P.B) (y0 : P.T)
      (φ : ℕ → ℕ) (_ : StrictMono φ) (b : ℕ → P.B),
      P.base b0 = DMcoarsePoint (markedRelation g (n + S.ℓ)) S.C ∧
      P.F.proj y0 = b0 ∧
      P.total y0 = q₀ ∧
      (∀ γ : P.G, γ • b0 = b0 → γ = 1) ∧
      Tendsto b atTop (𝓝 b0) ∧
      (∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1) ∧
      Nonempty (∀ k, MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).curve.val) := by
  classical
  letI := D.curves.curves g (n + S.ℓ)
  letI := D.curves.points g (n + S.ℓ)
  have hsr : stableRange g (n + S.ℓ) := stableRange_of_rigid S.C.val hR
  set x0 : StableClasses g (n + S.ℓ) :=
    DMcoarsePoint (markedRelation g (n + S.ℓ)) S.C with hx0
  have hcp : UniversalCurve.coarseProjQuot (markedRelation g (n + S.ℓ)) q₀ = x0 :=
    coarseProj_eq_of_concentration_pos hD S hq₀
  obtain ⟨⟨A, hA⟩, -⟩ := hD
  set P := A g (n + S.ℓ) hsr x0 with hPdef
  obtain ⟨hPhol, hatlas, -, -⟩ := hA g (n + S.ℓ) hsr
  have hPh : CurvePatchHolomorphic P := hPhol x0
  obtain ⟨-, -, -, -, -, hpatch, -, -⟩ := hatlas
  obtain ⟨⟨b0, hb0⟩, hptop⟩ := hpatch x0
  obtain ⟨hbc, hbo, htc, hto, hbg, htg⟩ := hptop
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : FirstCountableTopology P.B := firstCountable_of_charts (BaseModel g (n + S.ℓ))
  obtain ⟨y0, hy0_fib, hy0_tot⟩ : ∃ y0 : P.T, P.F.proj y0 = b0 ∧ P.total y0 = q₀ := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep q₀
    have h1 : DMcoarsePoint (markedRelation g (n + S.ℓ)) (P.obj b0) =
        DMcoarsePoint (markedRelation g (n + S.ℓ)) A' := by
      have h2 : DMcoarsePoint (markedRelation g (n + S.ℓ)) A' = x0 := by
        rw [← hcp, ← hA']
        rfl
      rw [h2]
      exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, (P.realise b0 (f.symm x')).property, ?_⟩
    rw [total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + S.ℓ)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  have hrig : Subsingleton (automorphismGroup (markedRelation g (n + S.ℓ)) (P.obj b0).val) := by
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 hb0
    haveI : Subsingleton (automorphismGroup (markedRelation g (n + S.ℓ)) S.C.val) := hR
    exact (conjugateWith_injective (markedRelation g (n + S.ℓ)) f hf hfm).subsingleton
  have hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1 := stabilizer_trivial P b0 hrig
  have hconv' : Tendsto (fun k => DMcoarsePoint (markedRelation g (n + S.ℓ)) (S.L k).curve)
      atTop (𝓝 (P.base b0)) := hb0.symm ▸ S.conv
  obtain ⟨φ₁, hφ₁, b₁, hb₁, hb₁_eq⟩ := exists_lift_seq hbo hconv'
  have hstab_ev : ∀ᶠ k in atTop, ∀ γ : P.G, γ • b₁ k = b₁ k → γ = 1 := by
    rw [eventually_all]
    intro γ
    by_cases h1 : γ = 1
    · exact Eventually.of_forall fun _ _ => h1
    have h2 : γ • b0 ≠ b0 := fun h => h1 (hstab0 γ h)
    have h3 : Tendsto (fun k => γ • b₁ k) atTop (𝓝 (γ • b0)) :=
      ((P.actB γ).continuous.tendsto _).comp hb₁
    obtain ⟨U, V, hU, hV, hUm, hVm, hUV⟩ := t2_separation h2
    filter_upwards [h3 (hU.mem_nhds hUm), hb₁ (hV.mem_nhds hVm)] with k hk hk' h
    have hk2 : γ • b₁ k ∈ U := hk
    rw [h] at hk2
    exact absurd hk' (Set.disjoint_left.1 hUV hk2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstab_ev
  set φ : ℕ → ℕ := fun k => φ₁ (k + N) with hφ_def
  have hφ : StrictMono φ := hφ₁.comp (strictMono_id.add_const N)
  set b : ℕ → P.B := fun k => b₁ (k + N) with hb_def
  have hb : Tendsto b atTop (𝓝 b0) := hb₁.comp (tendsto_add_atTop_nat N)
  have hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1 := fun k => hN (k + N) (Nat.le_add_left N k)
  have he_ex : ∀ k, Nonempty (MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).curve.val) := by
    intro k
    have h1 : DMcoarsePoint (markedRelation g (n + S.ℓ)) (P.obj (b k)) =
        DMcoarsePoint (markedRelation g (n + S.ℓ)) (S.L (φ k)).curve := hb₁_eq (k + N)
    obtain ⟨f, ⟨e, he⟩, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    exact ⟨e⟩
  exact ⟨P, hPh, ⟨hbc, hbo, htc, hto, hbg, htg⟩, b0, y0, φ, hφ, b, hb0, hy0_fib, hy0_tot,
    hstab0, hb, hstab_b, ⟨fun k => Classical.choice (he_ex k)⟩⟩

/-! ### Section 3: Exact equality between localEnergy and surfaceEnergy on a rigid smooth disc -/

/-- On a fibre with trivial stabilizer in `P.G`, `intoUniversal` is injective on `L.curve.val.curve.C`. -/
theorem intoUniversal_injective_of_trivial_stab {ℓ : ℕ}
    {a₀ : StableMap J β g n} (L : ExtraMarks a₀ ℓ) (P : CurvePatch g (n + ℓ)) (b : P.B)
    (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val) :
    Function.Injective (intoUniversal L.curve) := by
  intro x y hxy
  obtain ⟨f, ⟨ef, hef⟩, hfm, hfxy⟩ := Quotient.exact hxy
  -- Conjugate `ef` by `e` to get an automorphism of `(P.obj b).val`
  let e_aut : MarkedCurve.Iso (P.obj b).val (P.obj b).val :=
    (e.trans ef).trans e.symm
  have hid := automorphism_trivial P b hstab e_aut (e.symm.hom x)
  have h1 : e.hom (e_aut.hom (e.symm.hom x)) = e.hom (e.symm.hom x) := congrArg e.hom hid
  have h2 : ef.hom x = x := by
    simpa [e_aut, MarkedCurve.Iso.trans, MarkedCurve.Iso.symm] using h1
  have h3 : f x = x := by
    have := congrArg (fun (g : Equiv.Perm _) => g x) hef
    simpa [h2] using this.symm
  exact h3.symm.trans hfxy

/-- Exact equality between `localEnergy` of an injective holomorphic disc in the smooth locus of a
rigid fibre and `surfaceEnergy` on the corresponding `intoUniversal` preimage. -/
theorem disc_energy_eq {ℓ : ℕ} {a₀ : StableMap J β g n} (L : ExtraMarks a₀ ℓ)
    (P : CurvePatch g (n + ℓ)) (hP : CurvePatchHolomorphic P) (b : P.B)
    (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val) (Φ : ℂ → P.T) (D : Set ℂ) (hD : IsOpen D)
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω Φ D) (hinj : Set.InjOn Φ D)
    (hb : ∀ t ∈ D, P.F.proj (Φ t) = b ∧ Φ t ∈ NodalSmooth P) (v : ℂ → X)
    (hv : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
      v t = a₀.u (e.hom ((P.realise b).symm ⟨Φ t, h⟩))) :
    HolomorphicOn J v D ∧ localEnergy J v D =
      surfaceEnergy J a₀.domain.curve.surface (a₀.u ∘ a₀.domain.curve.ν)
        {w | ∃ t ∈ D, intoUniversal L.curve (a₀.domain.curve.ν w) = P.total (Φ t)} := by
  have hdata := disc_data J L P hP b e Φ D hD hΦ hinj hb v hv
  refine ⟨hdata.1, le_antisymm hdata.2 ?_⟩
  obtain ⟨σ, hσ, hσi, hσν⟩ := exists_lift P hP b Φ D hD hΦ hinj hb
  set σ' : ℂ → a₀.domain.curve.N := fun t => e.lift ((P.norm b).symm (σ t)) with hσ'
  have hσ'h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ' D :=
    (e.lift.contMDiff.comp (P.norm b).symm.contMDiff).comp_contMDiffOn hσ
  have hσ'i : Set.InjOn σ' D := fun s hs t ht h =>
    hσi hs ht ((P.norm b).symm.injective (e.lift.injective h))
  have hpt : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
      a₀.domain.curve.ν (σ' t) = e.hom ((P.realise b).symm ⟨Φ t, h⟩) := by
    intro t ht h
    have h1 : P.realise b ((P.obj b).val.curve.ν ((P.norm b).symm (σ t))) = ⟨Φ t, h⟩ := by
      rw [P.descent, (P.norm b).apply_symm_apply]
      exact Subtype.ext (hσν t ht)
    have h2 : (P.obj b).val.curve.ν ((P.norm b).symm (σ t)) = (P.realise b).symm ⟨Φ t, h⟩ := by
      rw [← h1, (P.realise b).symm_apply_apply]
    rw [← h2]
    exact (e.hom_ν _).symm
  have hcover : {w : a₀.domain.curve.N |
      ∃ t ∈ D, intoUniversal L.curve (a₀.domain.curve.ν w) = P.total (Φ t)} ⊆
      (⋃ _ : Unit, σ' '' D) ∪ ∅ := by
    rintro w ⟨t, ht, hwt⟩
    left
    refine Set.mem_iUnion.mpr ⟨(), t, ht, ?_⟩
    have hproj := (hb t ht).1
    have htot_eq : P.total (Φ t) = intoUniversal L.curve (a₀.domain.curve.ν (σ' t)) := by
      rw [total_eq P (Φ t) b hproj]
      exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ)))
        (a := ⟨P.obj b, (P.realise b).symm ⟨Φ t, hproj⟩⟩)
        (b := ⟨L.curve, a₀.domain.curve.ν (σ' t)⟩)
        ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, (hpt t ht hproj).symm⟩
    have hC_eq : a₀.domain.curve.ν w = a₀.domain.curve.ν (σ' t) :=
      intoUniversal_injective_of_trivial_stab L P b hstab e (hwt.trans htot_eq)
    -- Both `w` and `σ' t` lie over the smooth point `Φ t`, so they are equal
    have h1 : (P.geom.norm b).ν (P.norm b (e.lift.symm w)) =
        (P.geom.norm b).ν (σ t) := by
      rw [← P.descent, Subtype.ext_iff]
      have h2 : (P.obj b).val.curve.ν (e.lift.symm w) = (P.realise b).symm ⟨Φ t, hproj⟩ := by
        apply e.hom.injective
        rw [e.hom_ν, Diffeomorph.apply_symm_apply]
        change a₀.domain.curve.ν w = e.hom ((P.realise b).symm ⟨Φ t, hproj⟩)
        rw [hC_eq, hpt t ht hproj]
      rw [h2, Homeomorph.apply_symm_apply]
      exact (hσν t ht).symm
    have h3 : P.norm b (e.lift.symm w) = σ t :=
      (P.geom.norm b).unique_lift _ (σ t)
        (show ((P.geom.norm b).ν (P.norm b (e.lift.symm w))).val ∈ NodalSmooth P by
          rw [h1, hσν t ht]; exact (hb t ht).2)
        h1
    have h4 : e.lift.symm w = (P.norm b).symm (σ t) := by
      rw [← h3, (P.norm b).symm_apply_apply]
    show e.lift ((P.norm b).symm (σ t)) = w
    rw [← h4, Diffeomorph.apply_symm_apply]
  have hcr := cr_of_normalization J a₀.domain.curve.surface a₀.domain.curve.ν a₀.u a₀.hol
  have hle := surfaceEnergy_le_sum J a₀.domain.curve.surface a₀.hol.1 hcr
    (fun _ : Unit => σ') (fun _ : Unit => D) (fun _ => hD) (fun _ => hσ'h) (fun _ => hσ'i)
    Set.finite_empty hcover
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hle
  have heq : Set.EqOn v ((a₀.u ∘ a₀.domain.curve.ν) ∘ σ') D := fun t ht => by
    rw [hv t ht (hb t ht).1]
    exact congrArg a₀.u (hpt t ht (hb t ht).1).symm
  rw [localEnergy_congr J hD heq]
  exact hle

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
end
