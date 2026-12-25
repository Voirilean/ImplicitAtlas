import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Diff
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
Pardon, arXiv:1309.2370, C.4 and C.13.2: the operator data topology is Hausdorff, and one fixed
smooth tube per end with arbitrarily late tests defines the same stage topology as all tubes.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_unique)
open scoped ENNReal ContDiff Topology Manifold

namespace Topo

open Tube (pt pt_zero pt_one add_pt_zero add_pt_one cont0 cont1 box isOpen_box box_relCompact band
  band_meas wsq sq_le_wsq wsq_le_sq box_le_band tsum_thick jetPow_eq enorm_le_jet jet_le_enorm
  sq_finite memL2_of_sq refl1 refl1_refl1 coord_sobolev logAt_small outward_cont
  outward_periodic logAt_periodic word_restrict word_congr_left word_translate weak_sign)

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

/-! ### Open sets of the generated topologies -/

def PairOpen (k : ℕ) (δ : ℝ) (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ)
    (O : Set (FloerPair T p q)) : Prop :=
  @IsOpen _ (TopologicalSpace.generateFrom {s | FloerBasic k δ tubes cut s}) O

theorem pairOpen_basic {tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))} {cut : ℝ}
    {s : Set (FloerPair T p q)} (h : FloerBasic k δ tubes cut s) : PairOpen k δ tubes cut s :=
  TopologicalSpace.GenerateOpen.basic s h

theorem stage_open (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ)
    (P : Set (FloerStage T p q k δ R))
    (h : ∀ a ∈ P, ∃ O, PairOpen k δ tubes cut O ∧ a.view ∈ O ∧
      ∀ c : FloerStage T p q k δ R, c.view ∈ O → c ∈ P) :
    @IsOpen _ (FloerStage.topology T p q k δ R tubes cut) P := by
  letI := FloerStage.topology T p q k δ R tubes cut
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨O, hO, haO, hsub⟩ := h a ha
  exact ⟨FloerStage.view ⁻¹' O, fun c hc => hsub c hc, ⟨O, hO, rfl⟩, haO⟩

/-! ### Words of weak derivatives -/

theorem word_zero (U : Set PlaneCoord) : ∀ w : List PlaneCoord,
    chartWeakDerivWord U w (fun _ => 0) (fun _ => 0)
  | [] => show (fun _ : PlaneCoord => (0 : ℝ)) =ᵐ[volume.restrict U] fun _ => 0 from
      EventuallyEq.rfl
  | v :: w => ⟨fun _ => 0, word_zero U w, weak_zero U v⟩

theorem word_add {U : Set PlaneCoord} (hU : IsOpen U) : ∀ (w : List PlaneCoord)
    (f₁ g₁ f₂ g₂ : PlaneCoord → ℝ), chartWeakDerivWord U w f₁ g₁ →
      chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y)
  | [], _, _, _, _, h₁, h₂ => h₁.add h₂
  | _ :: w, f₁, _, f₂, _, ⟨k₁, hk₁, d₁⟩, ⟨k₂, hk₂, d₂⟩ =>
    ⟨fun y => k₁ y + k₂ y, word_add hU w f₁ k₁ f₂ k₂ hk₁ hk₂, weak_add hU d₁ d₂⟩

theorem word_neg {U : Set PlaneCoord} : ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
    chartWeakDerivWord U w f g → chartWeakDerivWord U w (fun y => -f y) (fun y => -g y)
  | [], _, _, h => h.neg
  | v :: w, f, _, ⟨k, hk, hd⟩ => by
    refine ⟨fun y => -k y, word_neg w f k hk, ?_⟩
    have := weak_sign 1 (-1) hd
    simpa only [one_smul, one_mul, neg_mul] using this

theorem word_sub {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    (f₁ g₁ f₂ g₂ : PlaneCoord → ℝ) (h₁ : chartWeakDerivWord U w f₁ g₁)
    (h₂ : chartWeakDerivWord U w f₂ g₂) :
    chartWeakDerivWord U w (fun y => f₁ y - f₂ y) (fun y => g₁ y - g₂ y) := by
  simp only [sub_eq_add_neg]
  exact word_add hU w _ _ _ _ h₁ (word_neg w _ _ h₂)

/-! ### Chart norms -/

theorem enorm_zero (U : Set PlaneCoord) :
    chartSobolevENorm U k 2 (fun _ => 0) = 0 := by
  have h : HasChartWeakJet U k 2 (fun _ => 0) (fun _ _ => 0) := fun ab _ =>
    ⟨word_zero U _, zero_memℒp⟩
  refine nonpos_iff_eq_zero.1 ((enorm_le_jet h).trans ?_)
  rw [jetPow_eq]
  simp

theorem enorm_congr {U : Set PlaneCoord} {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  unfold chartSobolevENorm chartSobolevNormPow
  congr 1
  refine le_antisymm (le_iInf₂ fun G hG => ?_) (le_iInf₂ fun G hG => ?_)
  · exact iInf₂_le G fun ab hab => ⟨word_congr_left h.symm _ _ (hG ab hab).1, (hG ab hab).2⟩
  · exact iInf₂_le G fun ab hab => ⟨word_congr_left h _ _ (hG ab hab).1, (hG ab hab).2⟩

theorem exists_jet {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (h : chartSobolevENorm U k 2 f ≠ ⊤) : IsChartSobolev U k 2 f := by
  by_contra hn
  apply h
  have : chartSobolevNormPow U k 2 f = ⊤ :=
    iInf_eq_top.2 fun G => iInf_eq_top.2 fun hG => absurd ⟨G, hG⟩ hn
  unfold chartSobolevENorm
  rw [this, ENNReal.top_rpow_of_pos (by norm_num)]

theorem enorm_refl_le {U : Set PlaneCoord} (hU : IsOpen U) (f : PlaneCoord → ℝ) :
    chartSobolevENorm (refl1 ⁻¹' U) k 2 (fun y => f (refl1 y)) ≤
      chartSobolevENorm U k 2 f := by
  unfold chartSobolevENorm
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by norm_num)
  have key : ∀ ab : ℕ × ℕ, ∃ τ : ℝ, ab ∈ chartMultiIndices k → τ ^ 2 = 1 ∧
      chartWeakDerivMulti (refl1 ⁻¹' U) ab (fun y => f (refl1 y))
        (fun y => τ * G ab (refl1 y)) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices k
    · obtain ⟨τ, hτ, hw⟩ := Tube.word_sign (T := refl1) _ (Tube.refl1_dir ab) _ (hG ab hab).1
      have hp := Tube.word_affine hU refl1 0 (chartDirectionWord ab) f _ hw
      simp only [add_zero] at hp
      exact ⟨τ, fun _ => ⟨hτ, hp⟩⟩
    · exact ⟨0, fun h' => absurd h' hab⟩
  choose τ hτ using key
  have hjet : HasChartWeakJet (refl1 ⁻¹' U) k 2 (fun y => f (refl1 y))
      (fun ab y => τ ab * G ab (refl1 y)) := fun ab hab =>
    ⟨(hτ ab hab).2, ((hG ab hab).2.const_mul (τ ab)).comp_measurePreserving
      (refl1.measurePreserving.restrict_preimage hU.measurableSet)⟩
  refine (iInf₂_le _ hjet).trans (le_of_eq ?_)
  rw [jetPow_eq, jetPow_eq]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have e : ∀ y, ENNReal.ofReal ((τ ab * G ab (refl1 y)) ^ 2) =
      ENNReal.ofReal ((G ab (refl1 y)) ^ 2) := fun y => by
    rw [mul_pow, (hτ ab hab).1, one_mul]
  simp only [e]
  have hemb : MeasurableEmbedding (refl1 : PlaneCoord → PlaneCoord) :=
    refl1.toHomeomorph.measurableEmbedding
  exact refl1.measurePreserving.setLIntegral_comp_preimage_emb hemb
    (fun y => ENNReal.ofReal ((G ab y) ^ 2)) U

theorem embed {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, ContinuousOn f U → ∀ ε : ℝ, 0 ≤ ε →
      chartSobolevENorm U k 2 f ≤ ENNReal.ofReal ε → ∀ x ∈ V, |f x| ≤ C * ε := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hk0 : ChartSobolevPointwiseCondition k 0 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  obtain ⟨C, hC, hint⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
      U hU k 0 2 hp hk0 V hV hVU
  refine ⟨C, hC, fun f hf ε hε hn x hx => ?_⟩
  have hsob := exists_jet (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)
  have h1 := (hint f hsob (by exact_mod_cast contDiffOn_zero.2 hf) x (subset_closure hx)).1
  have h2 : chartSobolevNorm U k 2 f ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rwa [ENNReal.toReal_ofReal hε] at this
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)

/-! ### Core sets in target charts -/

def flipB (b : Bool) : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  if b then LinearIsometryEquiv.refl ℝ PlaneCoord else refl1

theorem flipB_flipB (b : Bool) (y : PlaneCoord) : flipB b (flipB b y) = y := by
  cases b
  · exact refl1_refl1 y
  · rfl

theorem outward_flipB (u : FloerCylinderMap T p q) (b : Bool) (y : PlaneCoord) :
    u.outward true (flipB b y) = u.outward b y := by
  cases b <;> rfl

def coordB (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (u : FloerCylinderMap T p q)
    (b : Bool) (y : PlaneCoord) : Fin n → ℝ := e (extChartAt T.I x (u.outward b y))

theorem coordB_cont (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (u : FloerCylinderMap T p q)
    (b : Bool) {s : Set PlaneCoord}
    (h : ∀ y ∈ s, u.outward b y ∈ (extChartAt T.I x).source) : ContinuousOn (coordB x e u b) s :=
  e.continuous.comp_continuousOn
    ((continuousOn_extChartAt (I := T.I) x).comp (outward_cont u b).continuousOn h)

theorem core_near (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ)
    (a : FloerCylinderMap T p q) (ha : a.weighted k δ) (b : Bool) (x : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ)) (y0 : PlaneCoord) {r : ℝ} (hr : 0 < r)
    (hsrc : ∀ y ∈ closedBall y0 r, a.outward b y ∈ (extChartAt T.I x).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (FloerPair T p q), FloerBasic k δ tubes cut S ∧ (∀ P, (P, a) ∈ S) ∧
      ∀ z ∈ S, (∀ y ∈ closedBall y0 r, z.2.outward b y ∈ (extChartAt T.I x).source) ∧
        ∀ i, chartSobolevENorm (ball y0 r) k 2
          (fun y => coordB x e z.2 b y i - coordB x e a b y i) ≤ ENNReal.ofReal ε := by
  set V : Set PlaneCoord := ball (flipB b y0) r with hV
  have hcl : closure V = closedBall (flipB b y0) r := closure_ball _ hr.ne'
  have hmem : ∀ y ∈ closure V, flipB b y ∈ closedBall y0 r := by
    intro y hy
    rw [hcl, mem_closedBall] at hy
    rw [mem_closedBall, ← (flipB b).dist_map, flipB_flipB]
    exact hy
  have htrans : ∀ u : FloerCylinderMap T p q,
      (∀ y ∈ closedBall y0 r, u.outward b y ∈ (extChartAt T.I x).source) → u.inPatch x V := by
    intro u hu y hy
    have h1 := hu _ (hmem y hy)
    rwa [← outward_flipB u b, flipB_flipB] at h1
  have hpatch : a.inPatch x V := htrans a hsrc
  have hc : IsCompact (closure V) := by rw [hcl]; exact isCompact_closedBall _ _
  refine ⟨_, FloerBasic.core a ha x V isOpen_ball hc hpatch n e ε hε, fun P => ⟨hpatch, fun i => ?_⟩,
    fun z hz => ?_⟩
  · simp only [sub_self]
    rw [enorm_zero]
    exact ENNReal.ofReal_pos.2 hε
  obtain ⟨hzp, hzn⟩ := hz
  have hzsrc : ∀ y ∈ closedBall y0 r, z.2.outward b y ∈ (extChartAt T.I x).source := by
    intro y hy
    have h1 : flipB b y ∈ closure V := by
      rw [hcl, mem_closedBall, (flipB b).dist_map]
      exact hy
    have := hzp h1
    rwa [outward_flipB] at this
  refine ⟨hzsrc, fun i => ?_⟩
  cases b with
  | true => exact (hzn i).le
  | false =>
    have h1 := enorm_refl_le (k := k) (U := V) isOpen_ball
      (fun y => z.2.coord x e y i - a.coord x e y i)
    have eU : refl1 ⁻¹' V = ball y0 r := by
      ext y
      show refl1 y ∈ ball (refl1 y0) r ↔ y ∈ ball y0 r
      simp only [mem_ball, refl1.dist_map]
    rw [eU] at h1
    exact h1.trans (hzn i).le

/-! ### Stability of the logarithm under core tests -/

theorem core_log (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ)
    (P0 : FloerCylinderPath T p q) (hs : P0.admissible k δ)
    (a : FloerCylinderMap T p q) (ha : a.weighted k δ) (b : Bool)
    (B : FloerTube (floerOrbitAt p q b)) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (y0 : PlaneCoord)
    (h0 : a.outward b y0 ∈ B.image (y0 0 : FloerTime)) :
    ∃ r > 0, (∀ y ∈ closedBall y0 r, a.outward b y ∈ B.image (y 0 : FloerTime)) ∧
      ∀ ε' > 0, ∃ S : Set (FloerPair T p q), FloerBasic k δ tubes cut S ∧ (∀ P, (P, a) ∈ S) ∧
        ∀ z ∈ S, (∀ y ∈ ball y0 r, z.2.outward b y ∈ B.image (y 0 : FloerTime)) ∧
          ∀ l, chartSobolevENorm (ball y0 r) k 2
            (fun y => z.2.logAt b B y l - a.logAt b B y l) ≤ ENNReal.ofReal ε' := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hk : 4 ≤ k := by
    have h6 : 6 ≤ k := hs.1
    omega
  set x : T.M := a.outward b y0 with hx
  set c := extChartAt T.I x with hc
  set D : Set (ℝ × (Fin n → ℝ)) := {w | e.symm w.2 ∈ c.target} with hD
  have hDo : IsOpen D :=
    (isOpen_extChartAt_target (I := T.I) x).preimage (e.symm.continuous.comp continuous_snd)
  set F : ℝ × (Fin n → ℝ) → ℝ × T.M := fun w => (w.1, c.symm (e.symm w.2)) with hF
  have hFc : ContinuousOn F D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := T.I) x).comp
        (e.symm.continuous.comp continuous_snd).continuousOn fun w hw => hw)
  set W : Set (ℝ × (Fin n → ℝ)) := D ∩ F ⁻¹' {v | v.2 ∈ B.image (v.1 : FloerTime)} with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo B.openImage
  set Ψ : ℝ × (Fin n → ℝ) → Fin B.n → ℝ := fun w =>
    B.log (w.1 : FloerTime) (c.symm (e.symm w.2)) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I ∞
        (fun w : ℝ × (Fin n → ℝ) => c.symm (e.symm w.2)) W := by
      have hsymm := contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) x
      have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun w : ℝ × (Fin n → ℝ) => e.symm w.2) W :=
        ((e.symm : (Fin n → ℝ) →L[ℝ] T.E).contMDiff.comp contMDiff_snd).contMDiffOn
      exact hsymm.comp hlin fun w hw => hw.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun w => (w.1, c.symm (e.symm w.2))) W := contMDiffOn_fst.prod_mk h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞ Ψ W :=
      B.smoothLog.comp h2 fun w hw => hw.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffOn
  have hback : ∀ (u : FloerCylinderMap T p q) (y : PlaneCoord), u.outward b y ∈ c.source →
      c.symm (e.symm (coordB x e u b y)) = u.outward b y := by
    intro u y hy
    simp only [coordB, e.symm_apply_apply]
    exact c.left_inv hy
  have huc := outward_cont a b
  -- a good closed ball about y0
  set good : Set PlaneCoord := {y | a.outward b y ∈ c.source} ∩
    {y | a.outward b y ∈ B.image (y 0 : FloerTime)} with hgood
  have hgo : IsOpen good :=
    ((isOpen_extChartAt_source (I := T.I) x).preimage huc).inter
      (B.openImage.preimage (cont0.prod_mk huc))
  have hy0 : y0 ∈ good := ⟨mem_extChartAt_source _, h0⟩
  obtain ⟨r0, hr0, hsub⟩ := Metric.isOpen_iff.1 hgo y0 hy0
  set ro : ℝ := r0 / 2 with hro
  have hro0 : 0 < ro := by positivity
  have hcl : closedBall y0 ro ⊆ good :=
    (closedBall_subset_ball (by rw [hro]; linarith)).trans hsub
  have hVcl : closedBall y0 (ro / 2) ⊆ closedBall y0 ro := closedBall_subset_closedBall
    (by linarith)
  have hVU : ball y0 (ro / 2) ⊆ ball y0 ro := ball_subset_ball (by linarith)
  have hrel : IsChartRelCompact (ball y0 (ro / 2)) (ball y0 ro) := by
    have h1 : closure (ball y0 (ro / 2)) ⊆ closedBall y0 (ro / 2) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  set f0 : PlaneCoord → Fin n → ℝ := coordB x e a b with hf0
  have hf0c : ContinuousOn f0 (closedBall y0 ro) :=
    coordB_cont x e a b fun y hy => (hcl hy).1
  set K : Set (ℝ × (Fin n → ℝ)) := (fun y => (y 0, f0 y)) '' closedBall y0 ro with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall y0 ro).image_of_continuousOn (cont0.continuousOn.prod hf0c)
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hys := (hcl hy).1
    refine ⟨?_, ?_⟩
    · show e.symm (f0 y) ∈ c.target
      simp only [hf0, coordB, e.symm_apply_apply]
      exact c.map_source hys
    · show c.symm (e.symm (f0 y)) ∈ B.image (y 0 : FloerTime)
      rw [hf0, hback a y hys]
      exact (hcl hy).2
  set X : FloerCylinderInput := ⟨T, p, q, P0, a, k, δ, hs⟩ with hX
  have hf0S : ∀ i, IsChartSobolev (ball y0 ro) k 2 (fun y => f0 y i) :=
    coord_sobolev X ha.1 b x e y0 fun y hy => (hcl hy).1
  set R0 : ℝ≥0∞ := ∑ i, chartSobolevENorm (ball y0 ro) k 2 (fun y => f0 y i) with hR0
  have hR0t : R0 ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    obtain ⟨G, hG⟩ := hf0S i
    refine lt_of_le_of_lt (enorm_le_jet hG) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
    rw [jetPow_eq]
    exact (ENNReal.sum_lt_top.2 fun ab hab => sq_finite (hG ab hab).2).ne
  obtain ⟨η, hη, C, hC, hdiff⟩ := compositionDiffBound n B.n k hk (ball y0 ro)
    (ball y0 (ro / 2)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Ψ hΨs R0 hR0t
  obtain ⟨Ce, hCe, hemb⟩ := embed (k := k) isOpen_ball isOpen_ball hrel hk
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_cthickening_subset_open hWo hKW
  refine ⟨ro / 2, by positivity, fun y hy => (hcl (hVcl hy)).2, fun ε' hε' => ?_⟩
  set εc : ℝ := min (η / (n + 1)) (min (ρ / (Ce + 1)) (ε' / ((C.toReal + 1) * (n + 1)))) with hεc
  have hεc0 : 0 < εc := by
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    have := ENNReal.toReal_nonneg (a := C)
    positivity
  obtain ⟨S, hSb, hSa, hSz⟩ := core_near tubes cut a ha b x e y0 hro0
    (fun y hy => (hcl hy).1) hεc0
  refine ⟨S, hSb, hSa, fun z hz => ?_⟩
  obtain ⟨hzsrc, hzn⟩ := hSz z hz
  set f : PlaneCoord → Fin n → ℝ := coordB x e z.2 b with hf
  have hfc : ContinuousOn f (ball y0 ro) :=
    coordB_cont x e z.2 b fun y hy => hzsrc y (ball_subset_closedBall hy)
  have hf0c' : ContinuousOn f0 (ball y0 ro) := hf0c.mono ball_subset_closedBall
  have hclose : ∀ y ∈ ball y0 (ro / 2), z.2.outward b y ∈ B.image (y 0 : FloerTime) := by
    intro y hy
    have hyU := hVU hy
    have hyK : (y 0, f0 y) ∈ K := ⟨y, ball_subset_closedBall hyU, rfl⟩
    have hdist : (y 0, f y) ∈ cthickening ρ K := by
      refine mem_cthickening_of_dist_le (y 0, f y) (y 0, f0 y) ρ K hyK ?_
      rw [Prod.dist_eq, dist_self]
      refine max_le hρ.le ?_
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_
      have h1 := hemb (fun y => f y i - f0 y i)
        (((continuous_apply i).comp_continuousOn hfc).sub
          ((continuous_apply i).comp_continuousOn hf0c')) εc hεc0.le (hzn i) y hy
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine h1.trans ?_
      have h2 : εc ≤ ρ / (Ce + 1) := (min_le_right _ _).trans (min_le_left _ _)
      calc Ce * εc ≤ (Ce + 1) * (ρ / (Ce + 1)) :=
            mul_le_mul (by linarith) h2 hεc0.le (by linarith)
        _ = ρ := by field_simp
    have h2 := (hthick hdist).2
    have h3 := hzsrc y (ball_subset_closedBall hyU)
    change c.symm (e.symm (f y)) ∈ B.image (y 0 : FloerTime) at h2
    rwa [hf, hback z.2 y h3] at h2
  refine ⟨hclose, fun l => ?_⟩
  have hsum : (∑ i, chartSobolevENorm (ball y0 ro) k 2 (fun y => f y i - f0 y i)) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal εc := by
    refine (Finset.sum_le_sum fun i _ => hzn i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnεc : (n : ℝ) * εc ≤ η := by
    have h1 : εc ≤ η / (n + 1) := min_le_left _ _
    calc (n : ℝ) * εc ≤ (n + 1) * (η / (n + 1)) :=
          mul_le_mul (by linarith) h1 hεc0.le (by positivity)
      _ = η := by field_simp
  have hsumη : (∑ i, chartSobolevENorm (ball y0 ro) k 2 (fun y => f y i - f0 y i)) ≤
      ENNReal.ofReal η := by
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hnεc
  have hres := hdiff f0 f hf0c' hfc (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hsumη
  have heq : (fun y => Ψ (y 0, f y) l - Ψ (y 0, f0 y) l) =ᵐ[volume.restrict (ball y0 (ro / 2))]
      fun y => z.2.logAt b B y l - a.logAt b B y l := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have h1 := hzsrc y (ball_subset_closedBall (hVU hy))
    have h2 := (hcl (ball_subset_closedBall (hVU hy))).1
    show B.log (y 0 : FloerTime) (c.symm (e.symm (f y))) l -
      B.log (y 0 : FloerTime) (c.symm (e.symm (f0 y))) l = _
    rw [hf, hf0, hback z.2 y h1, hback a y h2]
    rfl
  rw [← enorm_congr heq]
  refine le_trans (Finset.single_le_sum
    (f := fun l => chartSobolevENorm (ball y0 (ro / 2)) k 2
      (fun y => Ψ (y 0, f y) l - Ψ (y 0, f0 y) l))
    (fun _ _ => zero_le _) (Finset.mem_univ l)) (hres.trans ?_)
  refine (mul_le_mul_left' hsum C).trans ?_
  have h1 : εc ≤ ε' / ((C.toReal + 1) * (n + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : C.toReal * ((n : ℝ) * εc) ≤ ε' := by
    have hC0 := ENNReal.toReal_nonneg (a := C)
    calc C.toReal * ((n : ℝ) * εc) ≤ (C.toReal + 1) * ((n + 1) * εc) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hεc0.le
      _ ≤ (C.toReal + 1) * ((n + 1) * (ε' / ((C.toReal + 1) * (n + 1)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
            (by positivity)
      _ = ε' := by field_simp; ring
  calc C * ((n : ℝ≥0∞) * ENNReal.ofReal εc)
      = ENNReal.ofReal (C.toReal * ((n : ℝ) * εc)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal h2

/-! ### The weighted sum -/

def Qs (δ N : ℝ) (k : ℕ) {n : ℕ} (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N, wsq δ (G i ab) y

theorem wsq_meas {δ N : ℝ} {g : PlaneCoord → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (endStrip N))) :
    AEMeasurable (wsq δ g) (volume.restrict (endPeriod N)) := by
  have m := (hg.mono_measure (period_le N)).aemeasurable
  refine ENNReal.measurable_ofReal.comp_aemeasurable ((m.pow_const 2).mul ?_)
  exact (Real.continuous_exp.comp (continuous_const.mul cont1)).aemeasurable

theorem Qs_add {δ N τ : ℝ} (hτ : 0 < τ) {n : ℕ} (G D : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices k,
      AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N))) :
    Qs δ N k (fun i ab y => G i ab y + D i ab y) ≤
      ENNReal.ofReal (1 + τ) * Qs δ N k G + ENNReal.ofReal (1 + τ⁻¹) * Qs δ N k D := by
  unfold Qs
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ab hab => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' ((wsq_meas (hG i ab hab)).const_mul _)]
  refine lintegral_mono fun y => ?_
  have h1 : (0 : ℝ) ≤ 1 + τ := by linarith
  have h2 : (0 : ℝ) ≤ 1 + τ⁻¹ := by
    have := inv_nonneg.2 hτ.le
    linarith
  simp only [wsq]
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (by positivity)) (mul_nonneg h2 (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  set g := G i ab y
  set d := D i ab y
  have key : 2 * g * d ≤ τ * g ^ 2 + τ⁻¹ * d ^ 2 := by
    have h := mul_nonneg (inv_nonneg.2 hτ.le) (sq_nonneg (τ * g - d))
    have e : τ⁻¹ * (τ * g - d) ^ 2 = τ * g ^ 2 - 2 * g * d + τ⁻¹ * d ^ 2 := by
      field_simp
      ring
    linarith
  have h3 : (g + d) ^ 2 ≤ (1 + τ) * g ^ 2 + (1 + τ⁻¹) * d ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * δ * y 1)).le
  linarith [h4]

theorem small_sq {M : ℝ≥0∞} (hM : M ≠ ⊤) {β : ℝ} (hβ : 0 < β) :
    ∃ s : ℝ, 0 < s ∧ M * ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal β := by
  have h0 := ENNReal.toReal_nonneg (a := M)
  refine ⟨Real.sqrt (β / (M.toReal + 1)), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  nth_rewrite 1 [← ENNReal.ofReal_toReal hM]
  rw [← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Periodicity -/

theorem fract_outward (u : FloerCylinderMap T p q) (b : Bool) (y : PlaneCoord) :
    u.outward b (pt (Int.fract (y 0)) (y 1)) = u.outward b y := by
  have ey : y = pt (Int.fract (y 0)) (y 1) + (⌊y 0⌋ : ℤ) • planeDir 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    ext i
    fin_cases i
    · show y 0 = pt (Int.fract (y 0)) (y 1) 0 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 0
      simp [planeDir, Int.fract_add_floor]
    · show y 1 = pt (Int.fract (y 0)) (y 1) 1 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 1
      simp [planeDir]
  conv_rhs => rw [ey]
  exact ((outward_periodic u b).zsmul _ _).symm

theorem fract_time (y : PlaneCoord) :
    ((pt (Int.fract (y 0)) (y 1) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
  rw [pt_zero]
  conv_rhs => rw [← Int.fract_add_floor (y 0)]
  have : ((⌊y 0⌋ : ℝ) : FloerTime) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊y 0⌋, by simp⟩
  rw [AddCircle.coe_add, this, add_zero]

theorem fract_log (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (y : PlaneCoord) :
    u.logAt b A (pt (Int.fract (y 0)) (y 1)) = u.logAt b A y := by
  simp only [FloerCylinderMap.logAt, fract_outward, fract_time]

/-! ### Membership -/

theorem onEnd_of_weighted (P0 : FloerCylinderPath T p q) (hs : P0.admissible k δ)
    (u : FloerCylinderMap T p q) (hu : u.weighted k δ) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (N : ℝ) (hN : 0 ≤ N) (h : u.inTube b A N) :
    u.onEnd b A k δ N := by
  obtain ⟨B, M, hM, hB⟩ := hu.2 b
  exact (floerTubeAnalysis.2 ⟨T, p, q, P0, u, k, δ, hs⟩ hu.1 b B A M N hM hN hB.1 h).mp hB

theorem tail_zero (k : ℕ) (δ N : ℝ) (n : ℕ) {bound : ℝ≥0∞} (h : 0 < bound) :
    FloerTailBound k δ N (fun _ (_ : Fin n) => (0 : ℝ)) bound := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => ⟨word_zero _ _, fun _ => rfl, aestronglyMeasurable_const⟩,
    ?_⟩
  simpa using h

/-! ### The tail sets of another tube are open -/

set_option maxHeartbeats 2000000 in
theorem tail_nbhd (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ)
    (a : FloerCylinderMap T p q) (b : Bool) (B : FloerTube (floerOrbitAt p q b)) (N : ℝ)
    (hN : 0 ≤ N) (ε : ℝ) (c0 : FloerStage T p q k δ R) (h0in : c0.map.inTube b B N)
    (h0tail : FloerTailBound k δ N (fun y => c0.map.logAt b B y - a.logAt b B y)
      (ENNReal.ofReal (ε ^ 2))) :
    ∃ O, PairOpen k δ (fun b => {A b}) cut O ∧ c0.view ∈ O ∧
      ∀ c : FloerStage T p q k δ R, c.view ∈ O → c.map.inTube b B N ∧
        FloerTailBound k δ N (fun y => c.map.logAt b B y - a.logAt b B y)
          (ENNReal.ofReal (ε ^ 2)) := by
  have hk6 : 6 ≤ k := c0.small.1
  have hk : 4 ≤ k := by omega
  have hδ : 0 ≤ δ := c0.small.2.1.le
  set z0 := c0.map with hz0
  set A' := A b with hA'
  have h0w : z0.weighted k δ := c0.weighted
  obtain ⟨Gt, hGt, hqt⟩ := h0tail
  change Qs δ N k Gt < ENNReal.ofReal (ε ^ 2) at hqt
  -- transition between the fixed tube and the tested tube
  set D0 : Set (ℝ × (Fin A'.n → ℝ)) := {z | z.2 ∈ A'.dom (z.1 : FloerTime)} with hD0
  set F : ℝ × (Fin A'.n → ℝ) → ℝ × T.M :=
    fun z => (z.1, A'.exp (z.1 : FloerTime) z.2) with hF
  set W : Set (ℝ × (Fin A'.n → ℝ)) := D0 ∩ F ⁻¹' {w | w.2 ∈ B.image (w.1 : FloerTime)} with hW
  have hWo : IsOpen W :=
    (continuous_fst.continuousOn.prod A'.smoothExp.continuousOn).isOpen_inter_preimage A'.openDom
      B.openImage
  set Φ : ℝ × (Fin A'.n → ℝ) → Fin B.n → ℝ :=
    fun z => B.log (z.1 : FloerTime) (A'.exp (z.1 : FloerTime) z.2) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A'.n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × (Fin A'.n → ℝ) => (z.1, A'.exp (z.1 : FloerTime) z.2)) W :=
      contMDiffOn_fst.prod_mk (A'.smoothExp.mono inter_subset_left)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A'.n → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞ Φ W :=
      B.smoothLog.comp h1 fun z hz => hz.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin A'.n → ℝ)} ⊆ W := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine ⟨A'.zero _, ?_⟩
    show A'.exp (t : FloerTime) 0 ∈ B.image (t : FloerTime)
    rw [A'.center]
    have h := (B.log_exp t 0 (B.zero t)).1
    rwa [B.center] at h
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hWo hW0
  have hball : ∀ (t : ℝ) (v : Fin A'.n → ℝ), t ∈ Icc (-1 : ℝ) 2 → ‖v‖ ≤ ρ → (t, v) ∈ W := by
    intro t v ht hv
    refine hthick (mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using hv)
  set K : Set (ℝ × (Fin A'.n → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ closedBall 0 (ρ / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact hball t v ht (le_trans (mem_closedBall_zero_iff.1 hv) (by linarith))
  have hbΦ : ∀ (u : FloerCylinderMap T p q) (y : PlaneCoord), u.outward b y ∈ A'.image (y 0 : FloerTime) →
      u.logAt b B y = Φ (y 0, u.logAt b A' y) := by
    intro u y hy
    have h3 := (A'.exp_log _ _ hy).2
    show B.log (y 0 : FloerTime) (u.outward b y) =
      B.log (y 0 : FloerTime) (A'.exp (y 0 : FloerTime) (u.logAt b A' y))
    exact congrArg _ h3.symm
  -- the late cutoff
  set X0 : FloerCylinderInput := ⟨T, p, q, c0.path, z0, k, δ, c0.small⟩ with hX0
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    ((logAt_small X0 b A' (half_pos hρ)).and (eventually_inTube z0 b A'))
  set N1 : ℝ := max (max cut N) (max M1 0) with hN1
  have hN1cut : cut ≤ N1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN1N : N ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN10 : 0 ≤ N1 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN1M : M1 ≤ N1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsmall0 : ∀ y : PlaneCoord, N1 ≤ y 1 → ‖z0.logAt b A' y‖ < ρ / 2 := (hM1 N1 hN1M).1
  have hin0 : z0.inTube b A' N1 := (hM1 N1 hN1M).2
  have hon : z0.onEnd b A' k δ N1 :=
    onEnd_of_weighted c0.path c0.small z0 h0w b A' N1 hN10 hin0
  obtain ⟨GA, hGA, hqA⟩ := hon.2
  change Qs δ N1 k GA < ⊤ at hqA
  set U0 : Set PlaneCoord := box (-1) 2 0 3 with hU0
  set V0 : Set PlaneCoord := box (-(1 / 2)) (3 / 2) (1 / 2) (5 / 2) with hV0
  have hrel : IsChartRelCompact V0 U0 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hU0o : IsOpen U0 := isOpen_box _ _ _ _
  have hV0o : IsOpen V0 := isOpen_box _ _ _ _
  have hVU : V0 ⊆ U0 := subset_closure.trans hrel.2
  have htc0 : ∀ (j : ℕ) (y : PlaneCoord), (y + pt 0 (N1 + j)) 0 = y 0 := fun j y => by
    rw [add_pt_zero, add_zero]
  have htc1 : ∀ (j : ℕ) (y : PlaneCoord), (y + pt 0 (N1 + j)) 1 = y 1 + (N1 + j) := fun j y => by
    rw [add_pt_one]
  have hlate : ∀ (j : ℕ) (y : PlaneCoord), y ∈ U0 → N1 < (y + pt 0 (N1 + j)) 1 := by
    intro j y hy
    rw [htc1]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith [hy.2.1]
  have hNo : ∀ N' : ℝ, IsOpen (endStrip N') := fun N' => isOpen_endStrip N'
  have hshiftU : ∀ (j : ℕ) (φ : PlaneCoord → ℝ≥0∞), ∫⁻ y in U0, φ (y + pt 0 (N1 + j)) =
      ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), φ y := by
    intro j φ
    have e : U0 = (fun y => y + pt 0 (N1 + j)) ⁻¹' box (-1) 2 (N1 + j) (N1 + j + 3) := by
      ext y
      simp only [hU0, box, mem_preimage, mem_setOf_eq, htc0, htc1, mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [e]
    exact (measurePreserving_add_right volume _).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding φ _
  have hshiftV : ∀ (j : ℕ) (φ : PlaneCoord → ℝ≥0∞), ∫⁻ y in V0, φ (y + pt 0 (N1 + j)) =
      ∫⁻ y in box (-(1 / 2)) (3 / 2) (1 / 2 + (N1 + j)) (5 / 2 + (N1 + j)), φ y := by
    intro j φ
    have e : V0 = (fun y => y + pt 0 (N1 + j)) ⁻¹'
        box (-(1 / 2)) (3 / 2) (1 / 2 + (N1 + j)) (5 / 2 + (N1 + j)) := by
      ext y
      simp only [hV0, box, mem_preimage, mem_setOf_eq, htc0, htc1, mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [e]
    exact (measurePreserving_add_right volume _).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding φ _
  -- jets on translated boxes
  have hjetU : ∀ (j : ℕ) (n : ℕ) (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      (∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti (endStrip N1) ab f (G ab) ∧
        AEStronglyMeasurable (G ab) (volume.restrict (endStrip N1))) →
      (∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G ab y) ^ 2) < ⊤) →
      HasChartWeakJet U0 k 2 (fun y => f (y + pt 0 (N1 + j)))
        (fun ab y => G ab (y + pt 0 (N1 + j))) := by
    intro j _ f G hG hfin ab hab
    have hUN : U0 ⊆ (fun y => y + pt 0 (N1 + j)) ⁻¹' endStrip N1 := fun y hy => hlate j y hy
    have hw := word_translate (hNo N1) (pt 0 (N1 + j)) _ _ _ (hG ab hab).1
    refine ⟨word_restrict hU0o ((hNo N1).preimage (continuous_id.add continuous_const)) hUN
      _ _ _ hw, memL2_of_sq ?_ ?_⟩
    · exact ((hG ab hab).2.comp_measurePreserving
        ((measurePreserving_add_right volume _).restrict_preimage
          (hNo N1).measurableSet)).mono_measure (Measure.restrict_mono hUN le_rfl)
    · rw [hshiftU j (fun y => ENNReal.ofReal ((G ab y) ^ 2))]
      exact hfin ab hab
  -- squared norms on boxes are controlled by the weighted integrals
  have hXle : ∀ (j : ℕ) (n : ℕ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ i, ∀ ab ∈ chartMultiIndices k, Function.Periodic (G i ab) (planeDir 0)) →
      (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G i ab y) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-(2 * δ * (N1 + j)))) * (3 * ∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in band (N1 + j) (N1 + j + 3), wsq δ (G i ab) y) := by
    intro j n G hper
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
    refine (sq_le_wsq hδ (isOpen_box _ _ _ _).measurableSet (fun y hy => hy.2.1.le)
      (G i ab)).trans (mul_le_mul_left' ?_ _)
    exact box_le_band (hper i ab hab) _ _
  have hbandQ : ∀ (j : ℕ) (n : ℕ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ),
      (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in band (N1 + j) (N1 + j + 3), wsq δ (G i ab) y) ≤ Qs δ N1 k G := by
    intro j n G
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
    refine lintegral_mono_set fun y hy => ⟨hy.1, hy.2.1, le_trans ?_ hy.2.2.1⟩
    exact le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hXQ : ∀ (j : ℕ) (n : ℕ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ i, ∀ ab ∈ chartMultiIndices k, Function.Periodic (G i ab) (planeDir 0)) →
      (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G i ab y) ^ 2)) ≤
      3 * Qs δ N1 k G := by
    intro j n G hper
    refine (hXle j n G hper).trans ?_
    have h1 : ENNReal.ofReal (Real.exp (-(2 * δ * (N1 + j)))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
      have : (0 : ℝ) ≤ N1 + j := add_nonneg hN10 (Nat.cast_nonneg j)
      nlinarith
    calc _ ≤ 1 * (3 * ∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in band (N1 + j) (N1 + j + 3), wsq δ (G i ab) y) := mul_le_mul_right' h1 _
      _ ≤ 3 * Qs δ N1 k G := by
          rw [one_mul]
          exact mul_le_mul_left' (hbandQ j n G) _
  have hcomp : ∀ (j n : ℕ) (f : PlaneCoord → Fin n → ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (X : ℝ≥0∞),
      (∀ i, ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti (endStrip N1) ab (fun y => f y i) (G i ab) ∧
          AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N1))) →
      (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G i ab y) ^ 2)) ≤ X →
      X ≠ ⊤ → ∀ i, chartSobolevENorm U0 k 2 (fun y => f (y + pt 0 (N1 + j)) i) ≤
        X ^ (1 / 2 : ℝ) := by
    intro j n f G X hG hX hXt i
    have hrow : (∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G i ab y) ^ 2)) ≤ X :=
      le_trans (Finset.single_le_sum
        (f := fun i => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((G i ab y) ^ 2))
        (fun _ _ => zero_le _) (Finset.mem_univ i)) hX
    have hjet := hjetU j n (fun y => f y i) (G i) (hG i) (fun ab hab =>
      lt_of_le_of_lt ((Finset.single_le_sum
        (f := fun ab => ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3),
          ENNReal.ofReal ((G i ab y) ^ 2)) (fun _ _ => zero_le _) hab).trans hrow) hXt.lt_top)
    refine (enorm_le_jet hjet).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    rw [jetPow_eq]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ab _ =>
      hshiftU j (fun y => ENNReal.ofReal ((G i ab y) ^ 2)))) hrow
  -- the uniform input bound
  set Rbd : ℝ≥0∞ := ∑ _i : Fin A'.n, (3 * Qs δ N1 k GA) ^ (1 / 2 : ℝ) with hRbd
  have h3A : 3 * Qs δ N1 k GA ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hqA.ne
  have hRbdt : Rbd ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun _ _ => ?_).ne
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h3A
  have hf0norm : ∀ j : ℕ, (∑ i, chartSobolevENorm U0 k 2
      (fun y => z0.logAt b A' (y + pt 0 (N1 + j)) i)) ≤ Rbd := by
    intro j
    refine Finset.sum_le_sum fun i _ => ?_
    exact hcomp j A'.n (z0.logAt b A') GA _
      (fun i ab hab => ⟨(hGA i ab hab).1, (hGA i ab hab).2.2⟩)
      (hXQ j A'.n GA fun i ab hab => (hGA i ab hab).2.1) h3A i
  obtain ⟨ηd, hηd, Cd, hCd, hdiff⟩ := compositionDiffBound A'.n B.n k hk U0 V0 hU0o hV0o hrel
    W K hWo hKc hKW Φ hΦ Rbd hRbdt
  obtain ⟨Ce, hCe, hemb⟩ := embed (k := k) hU0o hV0o hrel hk
  -- finitely many core patches for the compact band
  set Qc : Set PlaneCoord := (fun z : ℝ × ℝ => pt z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc N (N1 + 1))
    with hQc
  have hQcc : IsCompact Qc :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  set e : T.E ≃L[ℝ] (Fin A'.n → ℝ) := (A'.frame 0).symm with he
  have hpatch : ∀ y0 ∈ Qc, ∃ r > 0, (∀ y ∈ closedBall y0 r, z0.outward b y ∈ B.image (y 0 : FloerTime)) ∧
      ∀ ε' > 0, ∃ S : Set (FloerPair T p q), FloerBasic k δ (fun b => {A b}) cut S ∧
        (∀ P, (P, z0) ∈ S) ∧
        ∀ z ∈ S, (∀ y ∈ ball y0 r, z.2.outward b y ∈ B.image (y 0 : FloerTime)) ∧
          ∀ l, chartSobolevENorm (ball y0 r) k 2
            (fun y => z.2.logAt b B y l - z0.logAt b B y l) ≤ ENNReal.ofReal ε' := by
    intro y0 hy0
    refine core_log _ cut c0.path c0.small z0 h0w b B e y0 (h0in y0 ?_)
    obtain ⟨w, hw, rfl⟩ := hy0
    show N ≤ (pt w.1 w.2) 1
    rw [pt_one]
    exact hw.2.1
  choose rad hrad hin0r hS using hpatch
  obtain ⟨t, ht⟩ := hQcc.elim_finite_subcover (fun y : Qc => ball y.1 (rad y.1 y.2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩)
  -- constants
  set q0 : ℝ := (Qs δ N k Gt).toReal with hq0
  have hq00 : 0 ≤ q0 := ENNReal.toReal_nonneg
  have hq0ε : q0 < ε ^ 2 := by
    have := (ENNReal.toReal_lt_toReal hqt.ne_top ENNReal.ofReal_ne_top).2 hqt
    rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at this
  set τ : ℝ := (ε ^ 2 - q0) / (2 * (q0 + 1)) with hτ
  have hτ0 : 0 < τ := div_pos (by linarith) (by linarith)
  set β : ℝ := (ε ^ 2 - q0) / (4 * (1 + τ⁻¹)) with hβ
  have hβ0 : 0 < β := by
    have := inv_pos.2 hτ0
    exact div_pos (by linarith) (by linarith)
  set Mc : ℝ≥0∞ := ((B.n * (chartMultiIndices k).card : ℕ) : ℝ≥0∞) with hMc
  set Mfar : ℝ≥0∞ := ENNReal.ofReal (Real.exp (4 * δ)) * ((Cd * (A'.n : ℝ≥0∞)) ^ 2 * 9)
    with hMfar
  set Mband : ℝ≥0∞ := ∑ y ∈ t, ENNReal.ofReal (Real.exp (2 * δ * (y.1 1 + rad y.1 y.2)))
    with hMband
  have hMct : Mc ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMfart : Mfar ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top hCd (ENNReal.natCast_ne_top _))) (by norm_num))
  have hMbandt : Mband ≠ ⊤ := (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne
  obtain ⟨η1, hη1, hs1⟩ := small_sq (ENNReal.mul_ne_top hMct hMfart) (half_pos hβ0)
  obtain ⟨ε', hε', hs2⟩ := small_sq (ENNReal.mul_ne_top hMct hMbandt) (half_pos hβ0)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set η : ℝ := min η1 (min (ηd / (Real.sqrt 3 * A'.n + 1)) (ρ / (2 * (Ce * Real.sqrt 3 + 1))))
    with hη
  have hη0 : 0 < η := by
    refine lt_min hη1 (lt_min (div_pos hηd (by positivity)) (div_pos hρ (by positivity)))
  have hsqrtX : (3 * ENNReal.ofReal (η ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 3 * η) := by
    have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [e3, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hη0.le]
  choose SS hSB hSa hSz using fun y : {y // y ∈ t} => hS y.1.1 y.1.2 ε' hε'
  set TA : Set (FloerPair T p q) := {z | z.2.inTube b A' N1 ∧ FloerTailBound k δ N1
    (fun y => z.2.logAt b A' y - z0.logAt b A' y) (ENNReal.ofReal (η ^ 2))} with hTA
  have hTAb : FloerBasic k δ (fun b => {A b}) cut TA :=
    FloerBasic.tail z0 h0w b A' (mem_singleton _) N1 hN1cut hon η hη0
  refine ⟨TA ∩ ⋂ y ∈ t.attach, SS y, ?_, ?_, ?_⟩
  · unfold PairOpen
    letI := TopologicalSpace.generateFrom
      {s : Set (FloerPair T p q) | FloerBasic k δ (fun b => {A b}) cut s}
    exact (pairOpen_basic hTAb).inter
      (isOpen_biInter_finset fun y _ => pairOpen_basic (hSB y))
  · refine ⟨⟨hin0, ?_⟩, mem_iInter₂.2 fun y _ => hSa y c0.path⟩
    have e0 : (fun y => z0.logAt b A' y - z0.logAt b A' y) =
        fun _ (_ : Fin A'.n) => (0 : ℝ) := by
      funext y i
      simp
    show FloerTailBound k δ N1 (fun y => z0.logAt b A' y - z0.logAt b A' y)
      (ENNReal.ofReal (η ^ 2))
    rw [e0]
    exact tail_zero k δ N1 _ (ENNReal.ofReal_pos.2 (pow_pos hη0 2))
  intro c hc
  obtain ⟨hcT, hcS⟩ := hc
  rw [mem_iInter₂] at hcS
  set z := c.map with hz
  obtain ⟨hzA, E, hE, hqE⟩ := hcT
  change z.inTube b A' N1 at hzA
  change Qs δ N1 k E < ENNReal.ofReal (η ^ 2) at hqE
  have hEper : ∀ i, ∀ ab ∈ chartMultiIndices k, Function.Periodic (E i ab) (planeDir 0) :=
    fun i ab hab => (hE i ab hab).2.1
  set X_ : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in box (-1) 2 (N1 + j) (N1 + j + 3), ENNReal.ofReal ((E i ab y) ^ 2) with hX_
  have hX3 : ∀ j, X_ j ≤ 3 * ENNReal.ofReal (η ^ 2) := fun j =>
    (hXQ j A'.n E hEper).trans (mul_le_mul_left' hqE.le _)
  have hXt : ∀ j, X_ j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (hX3 j)
  have hdn : ∀ (j : ℕ) (i : Fin A'.n), chartSobolevENorm U0 k 2
      (fun y => z.logAt b A' (y + pt 0 (N1 + j)) i - z0.logAt b A' (y + pt 0 (N1 + j)) i) ≤
      X_ j ^ (1 / 2 : ℝ) := by
    intro j i
    exact hcomp j A'.n (fun y => z.logAt b A' y - z0.logAt b A' y) E (X_ j)
      (fun i ab hab => ⟨(hE i ab hab).1, (hE i ab hab).2.2⟩) le_rfl (hXt j) i
  have hdnη : ∀ (j : ℕ) (i : Fin A'.n), chartSobolevENorm U0 k 2
      (fun y => z.logAt b A' (y + pt 0 (N1 + j)) i - z0.logAt b A' (y + pt 0 (N1 + j)) i) ≤
      ENNReal.ofReal (Real.sqrt 3 * η) := fun j i =>
    (hdn j i).trans ((ENNReal.rpow_le_rpow (hX3 j) (by norm_num)).trans_eq hsqrtX)
  have hlogc : ∀ (u : FloerCylinderMap T p q), u.inTube b A' N1 → ∀ j : ℕ,
      ContinuousOn (fun y => u.logAt b A' (y + pt 0 (N1 + j))) U0 := by
    intro u hu j
    have h1 : ContinuousOn (u.logAt b A') {y | N1 ≤ y 1} :=
      A'.smoothLog.continuousOn.comp (cont0.prod_mk (outward_cont u b)).continuousOn
        fun y hy => hu y hy
    exact h1.comp (continuous_id.add continuous_const).continuousOn
      fun y hy => le_of_lt (hlate j y hy)
  -- the far part stays in the tube
  have hfarIn : ∀ y : PlaneCoord, N1 + 1 ≤ y 1 → z.outward b y ∈ B.image (y 0 : FloerTime) := by
    intro y hy
    set j : ℕ := ⌊y 1 - (N1 + 1)⌋₊ with hj
    have h0 : 0 ≤ y 1 - (N1 + 1) := by linarith
    have hj1 := Nat.floor_le h0
    have hj2 := Nat.lt_floor_add_one (y 1 - (N1 + 1))
    rw [← hj] at hj1 hj2
    set y' : PlaneCoord := pt (Int.fract (y 0)) (y 1 - (N1 + j)) with hy'
    have hy'V : y' ∈ V0 := by
      have hf1 := Int.fract_nonneg (y 0)
      have hf2 := Int.fract_lt_one (y 0)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hy', pt_zero, pt_one] <;> linarith
    have hsum : y' + pt 0 (N1 + j) = pt (Int.fract (y 0)) (y 1) := by
      rw [hy']
      simp only [pt, zero_smul, zero_add, sub_smul]
      abel
    have hclose : ‖z.logAt b A' (y' + pt 0 (N1 + j)) -
        z0.logAt b A' (y' + pt 0 (N1 + j))‖ ≤ ρ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hρ).le).2 fun i => ?_
      have h1 := hemb (fun y => z.logAt b A' (y + pt 0 (N1 + j)) i -
          z0.logAt b A' (y + pt 0 (N1 + j)) i)
        (((continuous_apply i).comp_continuousOn (hlogc z hzA j)).sub
          ((continuous_apply i).comp_continuousOn (hlogc z0 hin0 j)))
        (Real.sqrt 3 * η) (by positivity) (hdnη j i) y' hy'V
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine h1.trans ?_
      have h2 : η ≤ ρ / (2 * (Ce * Real.sqrt 3 + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc Ce * (Real.sqrt 3 * η) = (Ce * Real.sqrt 3) * η := by ring
        _ ≤ (Ce * Real.sqrt 3 + 1) * (ρ / (2 * (Ce * Real.sqrt 3 + 1))) :=
            mul_le_mul (by linarith) h2 hη0.le (by positivity)
        _ = ρ / 2 := by field_simp; ring
    have h0small := hsmall0 (y' + pt 0 (N1 + j)) (le_of_lt (hlate j y' (hVU hy'V)))
    have hzsmall : ‖z.logAt b A' (pt (Int.fract (y 0)) (y 1))‖ ≤ ρ := by
      rw [← hsum]
      have := norm_le_norm_add_norm_sub' (z.logAt b A' (y' + pt 0 (N1 + j)))
        (z0.logAt b A' (y' + pt 0 (N1 + j)))
      linarith
    set w : PlaneCoord := pt (Int.fract (y 0)) (y 1) with hw
    have hwA : z.outward b w ∈ A'.image (w 0 : FloerTime) := by
      refine hzA w ?_
      rw [hw, pt_one]
      linarith
    have hwW : (w 0, z.logAt b A' w) ∈ W := by
      refine hball _ _ ⟨?_, ?_⟩ hzsmall
      · rw [hw, pt_zero]
        linarith [Int.fract_nonneg (y 0)]
      · rw [hw, pt_zero]
        linarith [Int.fract_lt_one (y 0)]
    have h4 := hwW.2
    change A'.exp (w 0 : FloerTime) (z.logAt b A' w) ∈ B.image (w 0 : FloerTime) at h4
    have h5 : A'.exp (w 0 : FloerTime) (z.logAt b A' w) = z.outward b w :=
      (A'.exp_log _ _ hwA).2
    rw [h5, hw, fract_outward, fract_time] at h4
    exact h4
  have hbandmem : ∀ y : PlaneCoord, N ≤ y 1 → y 1 ≤ N1 + 1 →
      ∃ i ∈ t, pt (Int.fract (y 0)) (y 1) ∈ ball i.1 (rad i.1 i.2) := by
    intro y h1 h2
    have hm : pt (Int.fract (y 0)) (y 1) ∈ Qc :=
      ⟨(Int.fract (y 0), y 1), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨h1, h2⟩⟩, rfl⟩
    simpa only [mem_iUnion, exists_prop] using ht hm
  have hzB : z.inTube b B N := by
    intro y hy
    rcases le_or_lt (N1 + 1) (y 1) with h1 | h1
    · exact hfarIn y h1
    obtain ⟨i, hi, hmem⟩ := hbandmem y hy h1.le
    have h2 := (hSz ⟨i, hi⟩ c.view (hcS ⟨i, hi⟩ (Finset.mem_attach _ _))).1 _ hmem
    change z.outward b (pt (Int.fract (y 0)) (y 1)) ∈ _ at h2
    rwa [fract_outward, fract_time] at h2
  refine ⟨hzB, ?_⟩
  obtain ⟨Gz, hGz, _⟩ :=
    (onEnd_of_weighted c.path c.small z c.weighted b B N hN hzB).2
  obtain ⟨G0, hG0, _⟩ :=
    (onEnd_of_weighted c0.path c0.small z0 h0w b B N hN h0in).2
  set Dd : Fin B.n → ℕ × ℕ → PlaneCoord → ℝ := fun l ab y => Gz l ab y - G0 l ab y with hDd
  have hDw : ∀ l, ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti (endStrip N) ab
      (fun y => z.logAt b B y l - z0.logAt b B y l) (Dd l ab) := fun l ab hab =>
    word_sub (hNo N) _ _ _ _ _ (hGz l ab hab).1 (hG0 l ab hab).1
  -- the far part of the difference
  have hfar : ∀ l, ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod (N1 + 1), wsq δ (Dd l ab) y ≤ Mfar * ENNReal.ofReal (η ^ 2) := by
    intro l ab hab
    set S : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in band (N1 + j) (N1 + j + 3), wsq δ (E i ab) y with hSdef
    have hSsum : (∑' j, S j) ≤ 3 * ENNReal.ofReal (η ^ 2) := by
      have h1 : (∑' j, S j) ≤ 3 * Qs δ N1 k E := by
        rw [hSdef]
        unfold Qs
        rw [Finset.mul_sum, tsum_sum fun _ _ => ENNReal.summable]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, tsum_sum fun _ _ => ENNReal.summable]
        exact Finset.sum_le_sum fun ab _ => tsum_thick N1 _
      exact h1.trans (mul_le_mul_left' hqE.le _)
    have hcover : endPeriod (N1 + 1) ⊆ ⋃ j : ℕ, band (N1 + 1 + j) (N1 + 1 + j + 1) := by
      rintro y ⟨h1, h2, h3'⟩
      have h0 : 0 ≤ y 1 - (N1 + 1) := by linarith
      refine mem_iUnion.2 ⟨⌊y 1 - (N1 + 1)⌋₊, h1, h2, ?_, ?_⟩
      · have := Nat.floor_le h0; linarith
      · have := Nat.lt_floor_add_one (y 1 - (N1 + 1)); linarith
    have hpiece : ∀ j : ℕ, ∫⁻ y in band (N1 + 1 + j) (N1 + 1 + j + 1), wsq δ (Dd l ab) y ≤
        ENNReal.ofReal (Real.exp (4 * δ)) * ((Cd * (A'.n : ℝ≥0∞)) ^ 2 * 3) * S j := by
      intro j
      set f : PlaneCoord → Fin A'.n → ℝ := fun y => z.logAt b A' (y + pt 0 (N1 + j)) with hf
      set f0 : PlaneCoord → Fin A'.n → ℝ := fun y => z0.logAt b A' (y + pt 0 (N1 + j)) with hf0
      have hinK : ∀ y ∈ U0, (y 0, f0 y) ∈ K := by
        intro y hy
        refine ⟨⟨hy.1.1.le, hy.1.2.le⟩, mem_closedBall_zero_iff.2 (le_of_lt ?_)⟩
        exact hsmall0 _ (le_of_lt (hlate j y hy))
      have hsumd : (∑ i, chartSobolevENorm U0 k 2 (fun y => f y i - f0 y i)) ≤
          (A'.n : ℝ≥0∞) * X_ j ^ (1 / 2 : ℝ) := by
        refine (Finset.sum_le_sum fun i _ => hdn j i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsumη : (∑ i, chartSobolevENorm U0 k 2 (fun y => f y i - f0 y i)) ≤
          ENNReal.ofReal ηd := by
        refine (Finset.sum_le_sum fun i _ => hdnη j i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : η ≤ ηd / (Real.sqrt 3 * A'.n + 1) := (min_le_right _ _).trans (min_le_left _ _)
        calc (A'.n : ℝ) * (Real.sqrt 3 * η) = (Real.sqrt 3 * A'.n) * η := by ring
          _ ≤ (Real.sqrt 3 * A'.n + 1) * (ηd / (Real.sqrt 3 * A'.n + 1)) :=
              mul_le_mul (by linarith) h2 hη0.le (by positivity)
          _ = ηd := by field_simp
      have hres := hdiff f0 f (hlogc z0 hin0 j) (hlogc z hzA j) hinK (hf0norm j) hsumη
      have hVN : V0 ⊆ (fun y => y + pt 0 (N1 + j)) ⁻¹' endStrip N := fun y hy =>
        lt_of_le_of_lt hN1N (hlate j y (hVU hy))
      have hw := word_translate (hNo N) (pt 0 (N1 + j)) _ _ _ (hDw l ab hab)
      have hw' := word_restrict hV0o ((hNo N).preimage (continuous_id.add continuous_const)) hVN
        _ _ _ hw
      have heq : (fun y => z.logAt b B (y + pt 0 (N1 + j)) l -
            z0.logAt b B (y + pt 0 (N1 + j)) l) =ᵐ[volume.restrict V0]
          fun y => Φ (y 0, f y) l - Φ (y 0, f0 y) l := by
        filter_upwards [ae_restrict_mem hV0o.measurableSet] with y hy
        have h1 := le_of_lt (hlate j y (hVU hy))
        rw [hbΦ z _ (hzA _ h1), hbΦ z0 _ (hin0 _ h1), htc0]
      have hHj : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti V0 ab
          (fun y => Φ (y 0, f y) l - Φ (y 0, f0 y) l) (fun y => Dd l ab (y + pt 0 (N1 + j))) := by
        intro ab' hab'
        have hw := word_translate (hNo N) (pt 0 (N1 + j)) _ _ _ (hDw l ab' hab')
        exact word_congr_left heq _ _ (word_restrict hV0o
          ((hNo N).preimage (continuous_id.add continuous_const)) hVN _ _ _ hw)
      have hl1 : chartSobolevENorm V0 k 2 (fun y => Φ (y 0, f y) l - Φ (y 0, f0 y) l) ≤
          Cd * (A'.n : ℝ≥0∞) * X_ j ^ (1 / 2 : ℝ) := by
        refine le_trans (Finset.single_le_sum
          (f := fun l => chartSobolevENorm V0 k 2 (fun y => Φ (y 0, f y) l - Φ (y 0, f0 y) l))
          (fun _ _ => zero_le _) (Finset.mem_univ l)) (hres.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_left' hsumd _
      have hsq := (jet_le_enorm hV0o hHj).trans (pow_le_pow_left' hl1 2)
      rw [jetPow_eq] at hsq
      have hpow : (Cd * (A'.n : ℝ≥0∞) * X_ j ^ (1 / 2 : ℝ)) ^ 2 =
          (Cd * (A'.n : ℝ≥0∞)) ^ 2 * X_ j := by
        rw [mul_pow, ← ENNReal.rpow_natCast (X_ j ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
        norm_num
      rw [hpow] at hsq
      have hVj : ∫⁻ y in box (-(1 / 2)) (3 / 2) (1 / 2 + (N1 + j)) (5 / 2 + (N1 + j)),
          ENNReal.ofReal ((Dd l ab y) ^ 2) ≤ (Cd * (A'.n : ℝ≥0∞)) ^ 2 * X_ j := by
        rw [← hshiftV j (fun y => ENNReal.ofReal ((Dd l ab y) ^ 2))]
        exact le_trans (Finset.single_le_sum
          (f := fun ab => ∫⁻ y in V0, ENNReal.ofReal ((Dd l ab (y + pt 0 (N1 + j))) ^ 2))
          (fun _ _ => zero_le _) hab) hsq
      have hsubV : band (N1 + 1 + j) (N1 + 1 + j + 1) ⊆
          box (-(1 / 2)) (3 / 2) (1 / 2 + (N1 + j)) (5 / 2 + (N1 + j)) := by
        rintro y ⟨h1, h2, h3', h4⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hXS := hXle j A'.n E hEper
      refine (wsq_le_sq hδ (band_meas _ _) (s := N1 + j + 2)
        (fun y hy => by linarith [hy.2.2.2]) (Dd l ab)).trans ?_
      refine (mul_le_mul_left' ((lintegral_mono_set hsubV).trans (hVj.trans
        (mul_le_mul_left' hXS _))) _).trans_eq ?_
      have hexp : ENNReal.ofReal (Real.exp (2 * δ * (N1 + j + 2))) *
          ENNReal.ofReal (Real.exp (-(2 * δ * (N1 + j)))) = ENNReal.ofReal (Real.exp (4 * δ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      rw [← hexp, hSdef]
      ring
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans
      ((ENNReal.tsum_le_tsum hpiece).trans ?_))
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_left' hSsum _).trans_eq ?_
    rw [hMfar]
    ring
  -- the compact part of the difference
  have hnear : ∀ l, ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in band N (N1 + 1), wsq δ (Dd l ab) y ≤ Mband * ENNReal.ofReal (ε' ^ 2) := by
    intro l ab hab
    have hpt : ∀ y : PlaneCoord, y ∈ band N (N1 + 1) → y 1 ≠ N →
        y ∈ ⋃ i : {i // i ∈ t}, (ball i.1.1 (rad i.1.1 i.1.2) ∩ endStrip N) := by
      rintro y ⟨h1, h2, h3', h4⟩ hne
      have hfr : Int.fract (y 0) = y 0 := Int.fract_eq_self.2 ⟨h1, h2⟩
      have hy : pt (Int.fract (y 0)) (y 1) = y := by
        rw [hfr]
        ext i
        fin_cases i <;> simp
      obtain ⟨i, hi, hmem⟩ := hbandmem y h3' h4.le
      rw [hy] at hmem
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hmem, lt_of_le_of_ne h3' (Ne.symm hne)⟩
    have hae : band N (N1 + 1) ≤ᵐ[volume]
        (⋃ i : {i // i ∈ t}, (ball i.1.1 (rad i.1.1 i.1.2) ∩ endStrip N) : Set PlaneCoord) := by
      have : ∀ᵐ y : PlaneCoord, y 1 ≠ N := by
        rw [ae_iff]
        simpa using level_null N
      filter_upwards [this] with y hy hm
      exact hpt y hm hy
    refine (lintegral_mono' (Measure.restrict_mono_ae hae) le_rfl).trans ?_
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype, hMband, Finset.sum_mul, ← Finset.sum_coe_sort t]
    refine Finset.sum_le_sum fun i _ => ?_
    set Vi : Set PlaneCoord := ball i.1.1 (rad i.1.1 i.1.2) with hVi
    have hVio : IsOpen (Vi ∩ endStrip N) := isOpen_ball.inter (hNo N)
    have hdist : ∀ y ∈ Vi ∩ endStrip N, y 1 ≤ i.1.1 1 + rad i.1.1 i.1.2 := by
      intro y hy
      have h1 : ‖y - i.1.1‖ < rad i.1.1 i.1.2 := by
        rw [← dist_eq_norm]
        exact hy.1
      have h2 : |y 1 - i.1.1 1| ≤ ‖y - i.1.1‖ := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have := Finset.single_le_sum (f := fun j => ‖(y - i.1.1) j‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ (1 : Fin 2))
        simpa [sq_abs] using this
      linarith [le_abs_self (y 1 - i.1.1 1)]
    refine (wsq_le_sq hδ hVio.measurableSet hdist (Dd l ab)).trans (mul_le_mul_left' ?_ _)
    have hn := (hSz i c.view (hcS i (Finset.mem_attach _ _))).2 l
    change chartSobolevENorm Vi k 2 (fun y => z.logAt b B y l - z0.logAt b B y l) ≤
      ENNReal.ofReal ε' at hn
    obtain ⟨J, hJ⟩ := exists_jet (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)
    have hJD : Dd l ab =ᵐ[volume.restrict (Vi ∩ endStrip N)] J ab :=
      word_unique hVio _ _ _ _
        (word_restrict hVio (hNo N) inter_subset_right _ _ _ (hDw l ab hab))
        (word_restrict hVio isOpen_ball inter_subset_left _ _ _ (hJ ab hab).1)
    have hJn : ∫⁻ y in Vi, ENNReal.ofReal ((J ab y) ^ 2) ≤ ENNReal.ofReal (ε' ^ 2) := by
      have h1 := (jet_le_enorm isOpen_ball (fun ab hab => (hJ ab hab).1)).trans
        (pow_le_pow_left' hn 2)
      rw [jetPow_eq, ← ENNReal.ofReal_pow hε'.le] at h1
      exact le_trans (Finset.single_le_sum
        (f := fun ab => ∫⁻ y in Vi, ENNReal.ofReal ((J ab y) ^ 2))
        (fun _ _ => zero_le _) hab) h1
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      ((lintegral_mono_set inter_subset_left).trans hJn)
    filter_upwards [hJD] with y hy
    rw [hy]
  have hQD : Qs δ N k Dd ≤ ENNReal.ofReal β := by
    have heach : ∀ l, ∀ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N, wsq δ (Dd l ab) y ≤
        Mfar * ENNReal.ofReal (η1 ^ 2) + Mband * ENNReal.ofReal (ε' ^ 2) := by
      intro l ab hab
      have hsplit : endPeriod N ⊆ band N (N1 + 1) ∪ endPeriod (N1 + 1) := by
        rintro y ⟨h1, h2, h3'⟩
        rcases lt_or_le (y 1) (N1 + 1) with h4 | h4
        · exact Or.inl ⟨h1, h2, h3', h4⟩
        · exact Or.inr ⟨h1, h2, h4⟩
      refine ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans ?_
      rw [add_comm (Mfar * _)]
      refine add_le_add (hnear l ab hab) ((hfar l ab hab).trans (mul_le_mul_left' ?_ _))
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη0.le (min_le_left _ _) 2)
    have h1 : Qs δ N k Dd ≤ Mc * (Mfar * ENNReal.ofReal (η1 ^ 2) +
        Mband * ENNReal.ofReal (ε' ^ 2)) := by
      unfold Qs
      refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun ab hab => heach l ab hab).trans_eq ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul,
        nsmul_eq_mul, hMc]
    have e1 : Mc * (Mfar * ENNReal.ofReal (η1 ^ 2) + Mband * ENNReal.ofReal (ε' ^ 2)) =
        Mc * Mfar * ENNReal.ofReal (η1 ^ 2) + Mc * Mband * ENNReal.ofReal (ε' ^ 2) := by ring
    refine h1.trans (e1.le.trans ((add_le_add hs1 hs2).trans_eq ?_))
    rw [← ENNReal.ofReal_add (half_pos hβ0).le (half_pos hβ0).le, add_halves]
  -- assemble
  refine ⟨fun l ab y => Gt l ab y + Dd l ab y, fun l ab hab => ⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 := word_add (hNo N) _ _ _ _ _ (hGt l ab hab).1 (hDw l ab hab)
    have e1 : (fun y => (z0.logAt b B y - a.logAt b B y) l +
        (z.logAt b B y l - z0.logAt b B y l)) =
        fun y => (z.logAt b B y - a.logAt b B y) l := by
      funext y
      simp only [Pi.sub_apply]
      ring
    rwa [e1] at h1
  · exact (hGt l ab hab).2.1.add (((hGz l ab hab).2.1).sub (hG0 l ab hab).2.1)
  · exact (hGt l ab hab).2.2.add ((hGz l ab hab).2.2.sub (hG0 l ab hab).2.2)
  · change Qs δ N k (fun l ab y => Gt l ab y + Dd l ab y) < ENNReal.ofReal (ε ^ 2)
    refine lt_of_le_of_lt (Qs_add hτ0 Gt Dd (fun l ab hab => (hGt l ab hab).2.2)) ?_
    have hGtq : Qs δ N k Gt = ENNReal.ofReal q0 := (ENNReal.ofReal_toReal hqt.ne_top).symm
    have h1τ : (0 : ℝ) ≤ 1 + τ := by linarith
    have h1τ' : (0 : ℝ) ≤ 1 + τ⁻¹ := by
      have := inv_nonneg.2 hτ0.le
      linarith
    refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_left' hQD _)) ?_
    rw [hGtq, ← ENNReal.ofReal_mul h1τ, ← ENNReal.ofReal_mul h1τ',
      ← ENNReal.ofReal_add (mul_nonneg h1τ hq00) (mul_nonneg h1τ' hβ0.le)]
    have hε2 : 0 < ε ^ 2 := lt_of_le_of_lt hq00 hq0ε
    refine (ENNReal.ofReal_lt_ofReal_iff hε2).2 ?_
    have hb : (1 + τ⁻¹) * β = (ε ^ 2 - q0) / 4 := by
      have : (1 + τ⁻¹) ≠ 0 := by
        have := inv_pos.2 hτ0
        positivity
      rw [hβ]
      field_simp
      ring
    have ha : τ * q0 ≤ (ε ^ 2 - q0) / 2 := by
      have h1 : τ * q0 ≤ τ * (q0 + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ0.le
      have h2 : τ * (q0 + 1) = (ε ^ 2 - q0) / 2 := by
        rw [hτ]
        have : q0 + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    rw [hb]
    nlinarith

/-! ### Fixed tubes give the standard stage topology -/

theorem stage_topology_eq (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (hcut : 0 ≤ cut) :
    FloerStage.topology T p q k δ R (fun b => {A b}) cut = FloerStage.standard T p q k δ R := by
  refine le_antisymm ?_ ?_
  · unfold FloerStage.standard
    conv_rhs => unfold FloerStage.topology
    rw [induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨s, hs, rfl⟩
    have hbasic : ∀ {s : Set (FloerPair T p q)}, FloerBasic k δ (fun b => {A b}) cut s →
        @IsOpen _ (FloerStage.topology T p q k δ R (fun b => {A b}) cut)
          (FloerStage.view ⁻¹' s) := fun h => ⟨_, pairOpen_basic h, rfl⟩
    cases hs with
    | h a x j K hc hv ε he => exact hbasic (FloerBasic.h a x j K hc hv ε he)
    | j a x v j K hc hv ε he => exact hbasic (FloerBasic.j a x v j K hc hv ε he)
    | core a ha x V ho hc h n e ε he => exact hbasic (FloerBasic.core a ha x V ho hc h n e ε he)
    | tail a ha b B hB N hn h ε he =>
      refine stage_open _ cut _ fun c0 hc0 => ?_
      exact tail_nbhd A cut a b B N hn ε c0 hc0.1 hc0.2
  · unfold FloerStage.standard FloerStage.topology
    refine induced_mono (TopologicalSpace.generateFrom_anti fun s hs => ?_)
    cases hs with
    | h a x j K hc hv ε he => exact FloerBasic.h a x j K hc hv ε he
    | j a x v j K hc hv ε he => exact FloerBasic.j a x v j K hc hv ε he
    | core a ha x V ho hc h n e ε he => exact FloerBasic.core a ha x V ho hc h n e ε he
    | tail a ha b B hB N hn h ε he =>
      exact FloerBasic.tail a ha b B (mem_univ _) N (le_trans hcut hn) h ε he

/-! ### Separation of operator data -/

theorem view_eq {R1 R2 : ℕ} (a1 : FloerStage T p q k δ R1) (a2 : FloerStage T p q k δ R2)
    (h : a1.includeData = a2.includeData) : a1.view = a2.view := by
  have h1 := congrArg (fun z : FloerParameterFiber T p q k δ => z.1.raw) h
  simp only [FloerStage.includeData, FloerCylinderInput.mk.injEq, heq_eq_eq, true_and,
    and_true] at h1
  exact Prod.ext h1.1 h1.2

theorem fiber_open (P : Set (FloerParameterFiber T p q k δ))
    (h : ∀ (R : ℕ) (a : FloerStage T p q k δ R), a.includeData ∈ P →
      ∃ O, PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧
        ∀ c : FloerStage T p q k δ R, c.view ∈ O → c.includeData ∈ P) :
    @IsOpen _ (FloerOperatorTopology T p q k δ) P := by
  unfold FloerOperatorTopology
  rw [isOpen_iSup_iff]
  intro R
  rw [isOpen_coinduced]
  exact stage_open _ 0 _ fun a ha => h R a ha

theorem separate {R1 R2 : ℕ} (a1 : FloerStage T p q k δ R1) (a2 : FloerStage T p q k δ R2)
    (Φ1 Φ2 : FloerPair T p q → Prop)
    (o1 : ∀ (R : ℕ) (a : FloerStage T p q k δ R), Φ1 a.view → ∃ O,
      PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧ ∀ z ∈ O, Φ1 z)
    (o2 : ∀ (R : ℕ) (a : FloerStage T p q k δ R), Φ2 a.view → ∃ O,
      PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧ ∀ z ∈ O, Φ2 z)
    (m1 : Φ1 a1.view) (m2 : Φ2 a2.view) (hd : ∀ z, Φ1 z → Φ2 z → False) :
    ∃ U V : Set (FloerParameterFiber T p q k δ),
      @IsOpen _ (FloerOperatorTopology T p q k δ) U ∧
      @IsOpen _ (FloerOperatorTopology T p q k δ) V ∧
      a1.includeData ∈ U ∧ a2.includeData ∈ V ∧ Disjoint U V := by
  have key : ∀ (Φ : FloerPair T p q → Prop),
      (∀ (R : ℕ) (a : FloerStage T p q k δ R), Φ a.view → ∃ O,
        PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧ ∀ z ∈ O, Φ z) →
      ∀ (R' : ℕ) (a' : FloerStage T p q k δ R'), Φ a'.view →
        a'.includeData ∈ {z : FloerParameterFiber T p q k δ |
          ∀ (R : ℕ) (a : FloerStage T p q k δ R), a.includeData = z → Φ a.view} ∧
        @IsOpen _ (FloerOperatorTopology T p q k δ)
          {z : FloerParameterFiber T p q k δ |
            ∀ (R : ℕ) (a : FloerStage T p q k δ R), a.includeData = z → Φ a.view} := by
    intro Φ o R' a' hm
    refine ⟨fun R a ha => by rwa [view_eq a a' ha], fiber_open _ fun R a ha => ?_⟩
    obtain ⟨O, hO, haO, hsub⟩ := o R a (ha R a rfl)
    refine ⟨O, hO, haO, fun c hc R'' a'' ha'' => ?_⟩
    rw [view_eq a'' c ha'']
    exact hsub _ hc
  obtain ⟨m1', h1⟩ := key Φ1 o1 R1 a1 m1
  obtain ⟨m2', h2⟩ := key Φ2 o2 R2 a2 m2
  refine ⟨_, _, h1, h2, m1', m2', Set.disjoint_left.2 fun z hz1 hz2 => ?_⟩
  obtain ⟨R, a, rfl⟩ := FloerStage.covers z
  exact hd _ (hz1 R a rfl) (hz2 R a rfl)

theorem value_le_iter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (y : E) :
    ‖f y - g y‖ ≤ ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 g y‖ := by
  have h := (iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 g y).le_opNorm
    (fun i : Fin 0 => i.elim0)
  simpa using h

theorem separate_H {R1 R2 : ℕ} (a1 : FloerStage T p q k δ R1) (a2 : FloerStage T p q k δ R2)
    (s : ℝ) (v : T.M) (t : ℝ) (h : a1.path.H s v t ≠ a2.path.H s v t) :
    ∃ U V : Set (FloerParameterFiber T p q k δ),
      @IsOpen _ (FloerOperatorTopology T p q k δ) U ∧
      @IsOpen _ (FloerOperatorTopology T p q k δ) V ∧
      a1.includeData ∈ U ∧ a2.includeData ∈ V ∧ Disjoint U V := by
  set d : ℝ := ‖a1.path.H s v t - a2.path.H s v t‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h)
  have key : ∀ c0 : ℝ, ∀ (R : ℕ) (a : FloerStage T p q k δ R),
      ‖a.view.1.H s v t - c0‖ < d / 2 → ∃ O,
      PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧
        ∀ z ∈ O, ‖z.1.H s v (t : FloerTime) - c0‖ < d / 2 := by
    intro c0 R a ha
    set y : (ℝ × ℝ) × T.E := ((t, s), extChartAt T.I v v) with hy
    have hval : ∀ P : FloerCylinderPath T p q, P.hCoord v y = P.H s v (t : FloerTime) := by
      intro P
      show P.H s ((extChartAt T.I v).symm (extChartAt T.I v v)) (t : FloerTime) = _
      rw [(extChartAt T.I v).left_inv (mem_extChartAt_source v)]
    have hv : ∀ z ∈ ({y} : Set ((ℝ × ℝ) × T.E)), z.2 ∈ (extChartAt T.I v).target := by
      rintro z rfl
      exact mem_extChartAt_target v
    set ε : ℝ := d / 2 - ‖a.view.1.H s v t - c0‖ with hε
    have hε0 : 0 < ε := sub_pos.2 ha
    refine ⟨_, pairOpen_basic (FloerBasic.h a.view.1 v 0 {y} isCompact_singleton hv ε hε0),
      ?_, fun z hz => ?_⟩
    · intro z hz
      simpa using hε0
    · have h1 := lt_of_le_of_lt (value_le_iter _ _ _) (hz y rfl)
      rw [hval, hval] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (z.1.H s v (t : FloerTime))
        (a.view.1.H s v t) c0
      have h3 : ε + ‖a.view.1.H s v t - c0‖ = d / 2 := by rw [hε]; exact sub_add_cancel _ _
      exact (h2.trans_lt (add_lt_add_of_lt_of_le h1 le_rfl)).trans_eq h3
  refine separate a1 a2 (fun z => ‖z.1.H s v t - a1.path.H s v t‖ < d / 2)
    (fun z => ‖z.1.H s v t - a2.path.H s v t‖ < d / 2) (key _) (key _) ?_ ?_ fun z h1 h2 => ?_
  · show ‖a1.path.H s v t - a1.path.H s v t‖ < d / 2
    simpa using half_pos hd0
  · show ‖a2.path.H s v t - a2.path.H s v t‖ < d / 2
    simpa using half_pos hd0
  · have h3 := norm_sub_le_norm_sub_add_norm_sub (a1.path.H s v t) (z.1.H s v (t : FloerTime))
      (a2.path.H s v t)
    rw [norm_sub_rev (a1.path.H s v t) (z.1.H s v (t : FloerTime))] at h3
    linarith

theorem separate_J {R1 R2 : ℕ} (a1 : FloerStage T p q k δ R1) (a2 : FloerStage T p q k δ R2)
    (s : ℝ) (x : T.M) (w0 : TangentSpace T.I x)
    (h : (a1.path.J s).endo x w0 ≠ (a2.path.J s).endo x w0) :
    ∃ U V : Set (FloerParameterFiber T p q k δ),
      @IsOpen _ (FloerOperatorTopology T p q k δ) U ∧
      @IsOpen _ (FloerOperatorTopology T p q k δ) V ∧
      a1.includeData ∈ U ∧ a2.includeData ∈ V ∧ Disjoint U V := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set c := extChartAt T.I x with hc
  have hleft : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hcx : c x ∈ c.target := mem_extChartAt_target x
  have hd1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) c x :=
    mdifferentiableAt_extChartAt (mem_chart_source _ x)
  have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I c.symm (c x) := by
    have h1 := contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) x
    exact (h1.contMDiffAt ((isOpen_extChartAt_target (I := T.I) x).mem_nhds hcx)).mdifferentiableAt
      (by simp)
  set Dc : T.E →L[ℝ] T.E := mfderiv T.I 𝓘(ℝ, T.E) c x with hDc
  set Di : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I c.symm (c x) with hDi
  have hinv : ∀ w : T.E, Di (Dc w) = w := by
    intro w
    have hcomp : mfderiv T.I T.I (c.symm ∘ c) x =
        (mfderiv 𝓘(ℝ, T.E) T.I c.symm (c x)).comp (mfderiv T.I 𝓘(ℝ, T.E) c x) :=
      mfderiv_comp x hd2 hd1
    have hid : (c.symm ∘ c) =ᶠ[𝓝 x] id := by
      filter_upwards [extChartAt_source_mem_nhds (I := T.I) x] with y hy
      exact c.left_inv hy
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    have := DFunLike.congr_fun hcomp w
    exact this.symm
  set v : T.E := Dc w0 with hv
  have key : ∀ y : T.M, y = x → ∀ (J : AlmostComplexStructure T.I T.M) (w : T.E),
      (mfderiv T.I 𝓘(ℝ, T.E) c y (J.endo y w) : T.E) = Dc (J.endo x w) := by
    intro y hy J w
    subst hy
    rfl
  have hval : ∀ P : FloerCylinderPath T p q,
      P.jCoord x v (s, c x) = Dc ((P.J s).endo x w0) := by
    intro P
    have h1 := key (c.symm (c x)) hleft (P.J s) (Di v)
    rw [hv, hinv] at h1
    exact h1.trans rfl |>.symm ▸ by
      show _ = _
      exact (by
        show (mfderiv T.I 𝓘(ℝ, T.E) c (c.symm (c x))
          ((P.J s).endo (c.symm (c x)) (Di (Dc w0))) : T.E) = _
        rw [hinv])
  have hne : a1.path.jCoord x v (s, c x) ≠ a2.path.jCoord x v (s, c x) := by
    rw [hval, hval]
    intro he
    apply h
    have := congrArg Di he
    rwa [hinv, hinv] at this
  set d : ℝ := ‖a1.path.jCoord x v (s, c x) - a2.path.jCoord x v (s, c x)‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have open1 : ∀ c0 : T.E, ∀ (R : ℕ) (a : FloerStage T p q k δ R),
      ‖a.view.1.jCoord x v (s, c x) - c0‖ < d / 2 → ∃ O,
      PairOpen k δ (fun _ => Set.univ) 0 O ∧ a.view ∈ O ∧
        ∀ z ∈ O, ‖z.1.jCoord x v (s, c x) - c0‖ < d / 2 := by
    intro c0 R a ha
    set y : ℝ × T.E := (s, c x) with hy
    have hvt : ∀ z ∈ ({y} : Set (ℝ × T.E)), z.2 ∈ (extChartAt T.I x).target := by
      rintro z rfl
      exact hcx
    set ε : ℝ := d / 2 - ‖a.view.1.jCoord x v y - c0‖ with hε
    have hε0 : 0 < ε := sub_pos.2 ha
    refine ⟨_, pairOpen_basic (FloerBasic.j a.view.1 x v 0 {y} isCompact_singleton hvt ε hε0),
      ?_, fun z hz => ?_⟩
    · intro z hz
      simpa using hε0
    · have h1 := lt_of_le_of_lt (value_le_iter _ _ _) (hz y rfl)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (z.1.jCoord x v y) (a.view.1.jCoord x v y) c0
      have h3 : ε + ‖a.view.1.jCoord x v y - c0‖ = d / 2 := by rw [hε]; exact sub_add_cancel _ _
      exact (h2.trans_lt (add_lt_add_of_lt_of_le h1 le_rfl)).trans_eq h3
  refine separate a1 a2
    (fun z => ‖z.1.jCoord x v (s, c x) - a1.path.jCoord x v (s, c x)‖ < d / 2)
    (fun z => ‖z.1.jCoord x v (s, c x) - a2.path.jCoord x v (s, c x)‖ < d / 2)
    (open1 _) (open1 _) ?_ ?_ fun z h1 h2 => ?_
  · show ‖a1.path.jCoord x v (s, c x) - a1.path.jCoord x v (s, c x)‖ < d / 2
    simpa using half_pos hd0
  · show ‖a2.path.jCoord x v (s, c x) - a2.path.jCoord x v (s, c x)‖ < d / 2
    simpa using half_pos hd0
  · have h3 := norm_sub_le_norm_sub_add_norm_sub (a1.path.jCoord x v (s, c x))
      (z.1.jCoord x v (s, c x)) (a2.path.jCoord x v (s, c x))
    rw [norm_sub_rev (a1.path.jCoord x v (s, c x)) (z.1.jCoord x v (s, c x))] at h3
    linarith

theorem separate_u {R1 R2 : ℕ} (a1 : FloerStage T p q k δ R1) (a2 : FloerStage T p q k δ R2)
    (t s : ℝ) (h : a1.map.u ((t : FloerTime), s) ≠ a2.map.u ((t : FloerTime), s)) :
    ∃ U V : Set (FloerParameterFiber T p q k δ),
      @IsOpen _ (FloerOperatorTopology T p q k δ) U ∧
      @IsOpen _ (FloerOperatorTopology T p q k δ) V ∧
      a1.includeData ∈ U ∧ a2.includeData ∈ V ∧ Disjoint U V := by
  obtain ⟨O1, O2, hO1, hO2, h1, h2, hdis⟩ := t2_separation h
  set y0 : PlaneCoord := pt t s with hy0
  have hout : ∀ u : FloerCylinderMap T p q, u.outward true y0 = u.u ((t : FloerTime), s) := by
    intro u
    show u.u ((y0 0 : FloerTime), y0 1) = _
    rw [hy0, pt_zero, pt_one]
  have key : ∀ O : Set T.M, IsOpen O → ∀ (R : ℕ) (a : FloerStage T p q k δ R),
      a.view.2.u ((t : FloerTime), s) ∈ O → ∃ S,
      PairOpen k δ (fun _ => Set.univ) 0 S ∧ a.view ∈ S ∧
        ∀ z ∈ S, z.2.u ((t : FloerTime), s) ∈ O := by
    intro O hO R a ha
    haveI := T.σ.manifold
    haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
    have hk : 4 ≤ k := by
      have h6 : 6 ≤ k := a.small.1
      omega
    haveI : FiniteDimensional ℝ T.E := (a.path.J 0).finite
    set n := Module.finrank ℝ T.E with hn
    set e : T.E ≃L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
    set x : T.M := a.map.outward true y0 with hx
    set c := extChartAt T.I x with hc
    have huc := outward_cont a.map true
    have hgo : IsOpen {y : PlaneCoord | a.map.outward true y ∈ c.source} :=
      (isOpen_extChartAt_source (I := T.I) x).preimage huc
    obtain ⟨r0, hr0, hsub⟩ := Metric.isOpen_iff.1 hgo y0 (mem_extChartAt_source x)
    set r : ℝ := r0 / 2 with hr
    have hr' : 0 < r := by positivity
    have hcl : ∀ y ∈ closedBall y0 r, a.map.outward true y ∈ c.source := fun y hy =>
      hsub (closedBall_subset_ball (by rw [hr]; linarith) hy)
    have hrel : IsChartRelCompact (ball y0 (r / 2)) (ball y0 r) := by
      have h1 : closure (ball y0 (r / 2)) ⊆ closedBall y0 (r / 2) := closure_ball_subset_closedBall
      exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
        h1.trans (closedBall_subset_ball (by linarith))⟩
    obtain ⟨Ce, hCe, hemb⟩ := embed (k := k) isOpen_ball isOpen_ball hrel hk
    set G : Set (Fin n → ℝ) := {w | e.symm w ∈ c.target} ∩ (fun w => c.symm (e.symm w)) ⁻¹' O
      with hG
    have hGo : IsOpen G :=
      ((continuousOn_extChartAt_symm (I := T.I) x).comp e.symm.continuous.continuousOn
        fun w hw => hw).isOpen_inter_preimage
          ((isOpen_extChartAt_target (I := T.I) x).preimage e.symm.continuous) hO
    have hxsrc : x ∈ c.source := mem_extChartAt_source x
    have hf0G : coordB x e a.map true y0 ∈ G := by
      refine ⟨?_, ?_⟩
      · show e.symm (e (c x)) ∈ c.target
        rw [e.symm_apply_apply]
        exact c.map_source hxsrc
      · show c.symm (e.symm (e (c x))) ∈ O
        rw [e.symm_apply_apply, c.left_inv hxsrc, hx, hout]
        exact ha
    obtain ⟨ρ, hρ, hρG⟩ := Metric.isOpen_iff.1 hGo _ hf0G
    set εc : ℝ := ρ / (2 * Ce) with hεc
    have hεc0 : 0 < εc := by positivity
    obtain ⟨S, hSb, hSa, hSz⟩ := core_near (fun _ => Set.univ) 0 a.map a.weighted true x e y0
      hr' hcl hεc0
    refine ⟨S, pairOpen_basic hSb, hSa a.path, fun z hz => ?_⟩
    obtain ⟨hzsrc, hzn⟩ := hSz z hz
    have hy0V : y0 ∈ ball y0 (r / 2) := mem_ball_self (by positivity)
    have hdist : coordB x e z.2 true y0 ∈ ball (coordB x e a.map true y0) ρ := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hρ).le).2 fun i => ?_)
        (half_lt_self hρ)
      have h1 := hemb (fun y => coordB x e z.2 true y i - coordB x e a.map true y i)
        (((continuous_apply i).comp_continuousOn (coordB_cont x e z.2 true fun y hy =>
          hzsrc y (ball_subset_closedBall hy))).sub
          ((continuous_apply i).comp_continuousOn (coordB_cont x e a.map true fun y hy =>
            hcl y (ball_subset_closedBall hy)))) εc hεc0.le (hzn i) y0 hy0V
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine h1.trans_eq ?_
      rw [hεc]
      field_simp
      ring
    have h2 := (hρG hdist).2
    have h3 := hzsrc y0 (mem_closedBall_self hr'.le)
    change c.symm (e.symm (e (c (z.2.outward true y0)))) ∈ O at h2
    rwa [e.symm_apply_apply, c.left_inv h3, hout] at h2
  refine separate a1 a2 (fun z => z.2.u ((t : FloerTime), s) ∈ O1)
    (fun z => z.2.u ((t : FloerTime), s) ∈ O2) (key O1 hO1) (key O2 hO2) h1 h2
    fun z hz1 hz2 => ?_
  exact Set.disjoint_left.1 hdis hz1 hz2

theorem operator_t2 : @T2Space _ (FloerOperatorTopology T p q k δ) := by
  letI := FloerOperatorTopology T p q k δ
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨R1, a1, rfl⟩ := FloerStage.covers x
  obtain ⟨R2, a2, rfl⟩ := FloerStage.covers y
  by_cases hH : ∃ (s : ℝ) (v : T.M) (t : ℝ), a1.path.H s v t ≠ a2.path.H s v t
  · obtain ⟨s, v, t, h⟩ := hH
    exact separate_H a1 a2 s v t h
  by_cases hJ : ∃ (s : ℝ) (x : T.M) (w : TangentSpace T.I x),
      (a1.path.J s).endo x w ≠ (a2.path.J s).endo x w
  · obtain ⟨s, x, w, h⟩ := hJ
    exact separate_J a1 a2 s x w h
  by_cases hu : ∃ (t s : ℝ), a1.map.u ((t : FloerTime), s) ≠ a2.map.u ((t : FloerTime), s)
  · obtain ⟨t, s, h⟩ := hu
    exact separate_u a1 a2 t s h
  exfalso
  apply hxy
  push_neg at hH hJ hu
  have eH : a1.path.H = a2.path.H := by
    funext s v t
    obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hH s v t'
  have eJ : a1.path.J = a2.path.J := by
    funext s
    have he : (a1.path.J s).endo = (a2.path.J s).endo := by
      funext x
      exact ContinuousLinearMap.ext fun w => hJ s x w
    revert he
    cases a1.path.J s
    cases a2.path.J s
    rintro rfl
    rfl
  have eu : a1.map = a2.map := by
    have h1 : a1.map.u = a2.map.u := by
      ext ⟨t, s⟩
      obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
      exact hu t' s
    revert h1
    cases a1.map
    cases a2.map
    rintro rfl
    rfl
  have eP : a1.path = a2.path := by
    have em : a1.path.minus = a2.path.minus := by
      obtain ⟨s, h1, h2⟩ := (a1.path.atMinus.and a2.path.atMinus).exists
      rw [← h1.2, ← h2.2, eJ]
    have ep : a1.path.plus = a2.path.plus := by
      obtain ⟨s, h1, h2⟩ := (a1.path.atPlus.and a2.path.atPlus).exists
      rw [← h1.2, ← h2.2, eJ]
    revert eH eJ em ep
    cases a1.path
    cases a2.path
    rintro rfl rfl rfl rfl
    rfl
  obtain ⟨P1, hs1, u1, hw1, l1, r1⟩ := a1
  obtain ⟨P2, hs2, u2, hw2, l2, r2⟩ := a2
  change P1 = P2 at eP
  change u1 = u2 at eu
  subst eP eu
  rfl

end Topo

/-- Pardon C.13.2: the operator data topology is Hausdorff and fixed tubes suffice. -/
theorem floerTopologyAnalysis : ImplicitAtlas.Full.EL.FloerTopologyAnalysis :=
  fun _ _ _ _ _ => ⟨Topo.operator_t2, fun _ A cut hcut => Topo.stage_topology_eq A cut hcut⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
end
