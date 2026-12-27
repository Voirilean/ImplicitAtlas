import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Geom
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-!
Smallness, on compact sets and for finitely many derivatives, of the tube coordinates of the
difference of two almost complex structures of nearby paths.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff Topology

theorem deriv_bdd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {V B : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hB : IsCompact B) (hBV : B ⊆ V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≤ k, ∀ y ∈ B, ‖iteratedFDeriv ℝ r f y‖ ≤ C := by
  have h : ∀ r : ℕ, ∃ C : ℝ, ∀ y ∈ B, ‖iteratedFDeriv ℝ r f y‖ ≤ C := by
    intro r
    have hc : ContinuousOn (iteratedFDeriv ℝ r f) B := by
      refine ((hf.continuousOn_iteratedFDerivWithin (m := r)
        (by exact WithTop.coe_le_coe.2 le_top) hV.uniqueDiffOn).congr ?_).mono hBV
      exact (iteratedFDerivWithin_of_isOpen r hV).symm
    exact hB.exists_bound_of_continuousOn hc
  choose C hC using h
  refine ⟨∑ r ∈ Finset.range (k+1), |C r|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun r hr y hy => ?_⟩
  exact (hC r y hy).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun r => |C r|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

section

variable {T : FloerTarget} {o : FloerEnd T} (A : FloerTube o)

def lam : T.E →L[ℝ] (Fin A.n → ℝ) :=
  show T.E →L[ℝ] (Fin A.n → ℝ) from
    ((A.frame 0).symm : TangentSpace T.I (o.loop 0) →L[ℝ] (Fin A.n → ℝ))

def bas (l : Fin A.n) : T.E := show T.E from A.frame 0 (Pi.single l 1)

theorem lam_dec (w : T.E) : w = ∑ l, lam A w l • bas A l := by
  have h : ∀ v : Fin A.n → ℝ, v = ∑ l, v l • (Pi.single l (1:ℝ) : Fin A.n → ℝ) := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Pi.single_smul]; simp
  let w' : TangentSpace T.I (o.loop 0) := w
  have h2 := congrArg (A.frame 0) (h ((A.frame 0).symm w'))
  rw [ContinuousLinearEquiv.apply_symm_apply, map_sum] at h2
  simp only [map_smul] at h2
  exact h2

def dom3 : Set (ℝ × ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ domS A}

theorem isOpen_dom3 : IsOpen (dom3 A) := (isOpen_domS A).preimage continuous_snd

def eW (x : T.M) : Set (ℝ × ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ eS A x}

theorem isOpen_eW (x : T.M) : IsOpen (eW A x) := (isOpen_eS A x).preimage continuous_snd

def psi (x : T.M) (z : ℝ × ℝ × (Fin A.n → ℝ)) : ℝ × T.E := (z.1, ex A x z.2)

theorem psi_smooth (x : T.M) : ContDiffOn ℝ ∞ (psi A x) (eW A x) :=
  contDiffOn_fst.prod ((ex_smooth A x).comp contDiffOn_snd fun _ hz => hz)

theorem psi_maps (x : T.M) : MapsTo (psi A x) (eW A x) (univ ×ˢ (extChartAt T.I x).target) :=
  fun _ hz => ⟨mem_univ _, (extChartAt T.I x).map_source hz.2⟩

theorem ex_lS (x : T.M) {z : ℝ × (Fin A.n → ℝ)} (hz : z ∈ eS A x) :
    (z.1, ex A x z) ∈ lS A x := by
  refine ⟨(extChartAt T.I x).map_source hz.2, ?_⟩
  show (extChartAt T.I x).symm (extChartAt T.I x (Ex A z.1 z.2)) ∈ _
  rw [(extChartAt T.I x).left_inv hz.2]
  exact Ex_mem A z.1 hz.1

theorem jCoord_eq {p q : FloerEnd T} (P : FloerCylinderPath T p q) (x : T.M) (w : T.E)
    (z : ℝ × T.E) : P.jCoord x w z = jc (T := T) x (P.J z.1) z.2 w := rfl

theorem Kj_apply (J : AlmostComplexStructure T.I T.M) (x : T.M) {t : ℝ} {v : Fin A.n → ℝ}
    (hz : (t, v) ∈ eS A x) (w : Fin A.n → ℝ) :
    Kj A J t v w = Dl A x (t, ex A x (t, v))
      (jc (T := T) x J (ex A x (t, v)) (De A x (t, v) w)) := by
  have hu : Ex A t v ∈ (extChartAt T.I x).source := hz.2
  have hi : Ex A t v ∈ A.image (t : FloerTime) := Ex_mem A t hz.1
  have hb : (extChartAt T.I x).symm (ex A x (t, v)) = Ex A t v := (extChartAt T.I x).left_inv hu
  show Dlog A t (Ex A t v) (J.endo (Ex A t v) (Dexp A t v w)) = _
  rw [Dlog_eq A x t hu hi, Dexp_eq A x hz w]
  unfold jc
  generalize hy : (extChartAt T.I x).symm (ex A x (t, v)) = y
  rw [hb] at hy
  subst hy
  rfl

def Bf (x : T.M) (i j l : Fin A.n) (z : ℝ × ℝ × (Fin A.n → ℝ)) : T.E →L[ℝ] ℝ :=
  lam A (De A x z.2 (Pi.single j 1)) l •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n => ℝ) i).comp
      (Dl A x (z.2.1, ex A x z.2))

theorem Bf_smooth (x : T.M) (i j l : Fin A.n) : ContDiffOn ℝ ∞ (Bf A x i j l) (eW A x) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Fin A.n → ℝ) =>
      lam A (De A x z.2 (Pi.single j 1)) l) (eW A x) := by
    have h := ((De_smooth A x).comp (contDiffOn_snd (s := eW A x)) fun z hz => hz).clm_apply
      (contDiffOn_const (c := (Pi.single j (1:ℝ) : Fin A.n → ℝ)))
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n => ℝ) l).comp
      (lam A)).contDiff.comp_contDiffOn h
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Fin A.n → ℝ) => (z.2.1, ex A x z.2)) (eW A x) :=
    ((contDiffOn_fst (s := univ)).comp contDiffOn_snd (mapsTo_univ _ _)).prod
      ((ex_smooth A x).comp contDiffOn_snd fun z hz => hz)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Fin A.n → ℝ) => Dl A x (z.2.1, ex A x z.2))
      (eW A x) := (Dl_smooth A x).comp h3 fun z hz => ex_lS A x hz
  exact h1.smul (contDiffOn_const.clm_comp h2)

theorem Kj_entry {p q : FloerEnd T} (P : FloerCylinderPath T p q) (x : T.M)
    {z : ℝ × ℝ × (Fin A.n → ℝ)} (hz : z ∈ eW A x) (i j : Fin A.n) :
    Kj A (P.J z.1) z.2.1 z.2.2 (Pi.single j 1) i =
      ∑ l, Bf A x i j l z (P.jCoord x (bas A l) (psi A x z)) := by
  rw [Kj_apply A (P.J z.1) x (t := z.2.1) (v := z.2.2) hz]
  obtain ⟨w, hw⟩ : ∃ w : T.E, w = De A x (z.2.1, z.2.2) (Pi.single j 1) := ⟨_, rfl⟩
  rw [← hw]
  conv_lhs => rw [lam_dec A w]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hw]
  rfl

theorem Kj_smooth {p q : FloerEnd T} (P : FloerCylinderPath T p q) (i j : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Fin A.n → ℝ) =>
      Kj A (P.J z.1) z.2.1 z.2.2 (Pi.single j 1) i) (dom3 A) := by
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Ex A z.2.1 z.2.2 := ⟨_, rfl⟩
  refine ⟨eW A x, isOpen_eW A x, ⟨hz, ?_⟩, ?_⟩
  · show Ex A z.2.1 z.2.2 ∈ (extChartAt T.I x).source
    rw [← hx]; simp
  have h : ContDiffOn ℝ ∞ (fun z => ∑ l, Bf A x i j l z (P.jCoord x (bas A l) (psi A x z)))
      (dom3 A ∩ eW A x) := by
    refine ContDiffOn.sum fun l _ => ?_
    refine ((Bf_smooth A x i j l).mono inter_subset_right).clm_apply ?_
    exact (smooth_jc (T := T) x P.J P.smoothJ (bas A l)).comp
      ((psi_smooth A x).mono inter_subset_right) (fun z hz => psi_maps A x hz.2)
  exact h.congr fun z hz => Kj_entry A P x hz.2 i j

/-- Local form of the smallness. -/
theorem J_local {p q : FloerEnd T} (k' : ℕ) (δ' : ℝ)
    (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ) (a : FloerPair T p q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ × (Fin A.n → ℝ)) (y0 : E) (hy0 : L y0 ∈ dom3 A) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N ∈ 𝓝 y0, ∃ O, Topo.PairOpen k' δ' tubes cut O ∧ a ∈ O ∧ ∀ c ∈ O, ∀ y ∈ N, ∀ r ≤ k,
      ∀ i j : Fin A.n, ‖iteratedFDeriv ℝ r (fun y =>
        Kj A (c.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i -
          Kj A (a.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i) y‖ ≤ ε := by
  haveI := FiniteDimensional.proper ℝ E
  obtain ⟨x, hx⟩ : ∃ x, x = Ex A (L y0).2.1 (L y0).2.2 := ⟨_, rfl⟩
  have hV : IsOpen (L ⁻¹' eW A x) := (isOpen_eW A x).preimage L.continuous
  have hy0V : y0 ∈ L ⁻¹' eW A x := ⟨hy0, by
    show Ex A (L y0).2.1 (L y0).2.2 ∈ (extChartAt T.I x).source
    rw [← hx]; simp⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV y0 hy0V
  have hB : IsCompact (closedBall y0 (ρ/2)) := isCompact_closedBall _ _
  have hBV : closedBall y0 (ρ/2) ⊆ L ⁻¹' eW A x :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hψ : ContDiffOn ℝ ∞ (fun y => psi A x (L y)) (L ⁻¹' eW A x) :=
    (psi_smooth A x).comp L.contDiff.contDiffOn fun y hy => hy
  have hS : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt T.I x).target) :=
    isOpen_univ.prod (isOpen_extChartAt_target x)
  have hψS : MapsTo (fun y => psi A x (L y)) (L ⁻¹' eW A x)
      (univ ×ˢ (extChartAt T.I x).target) := fun y hy => psi_maps A x hy
  have hKx : IsCompact ((fun y => psi A x (L y)) '' closedBall y0 (ρ/2)) :=
    hB.image_of_continuousOn (hψ.continuousOn.mono hBV)
  have hKxS : ∀ z ∈ (fun y => psi A x (L y)) '' closedBall y0 (ρ/2),
      z.2 ∈ (extChartAt T.I x).target := by
    rintro _ ⟨y, hy, rfl⟩; exact (hψS (hBV hy)).2
  obtain ⟨Cψ, hCψ0, hCψ⟩ := deriv_bdd hV hψ hB hBV k
  have hBf : ∀ i j l, ContDiffOn ℝ ∞ (fun y => Bf A x i j l (L y)) (L ⁻¹' eW A x) :=
    fun i j l => (Bf_smooth A x i j l).comp L.contDiff.contDiffOn fun y hy => hy
  have hBb : ∀ ijl : Fin A.n × Fin A.n × Fin A.n, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≤ k,
      ∀ y ∈ closedBall y0 (ρ/2),
      ‖iteratedFDeriv ℝ r (fun y => Bf A x ijl.1 ijl.2.1 ijl.2.2 (L y)) y‖ ≤ C :=
    fun ijl => deriv_bdd hV (hBf _ _ _) hB hBV k
  choose CB hCB0 hCB using hBb
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ ijl, CB ijl := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun _ _ => hCB0 _
  have hCle : ∀ ijl, CB ijl ≤ C := fun ijl =>
    hC ▸ Finset.single_le_sum (f := CB) (fun _ _ => hCB0 _) (Finset.mem_univ ijl)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + Cψ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (A.n : ℝ) * (2^k * C * (k.factorial * M^k)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨ε', hε'def⟩ : ∃ e : ℝ, e = ε / (Z + 1) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hZε : Z * ε' ≤ ε := by
    have : (Z + 1) * ε' = ε := by rw [hε'def]; field_simp
    nlinarith
  refine ⟨ball y0 (ρ/2), ball_mem_nhds _ (by linarith),
    ⋂ l ∈ (Finset.univ : Finset (Fin A.n)), ⋂ m ∈ Finset.range (k+1),
      {c | ∀ z ∈ (fun y => psi A x (L y)) '' closedBall y0 (ρ/2),
        ‖iteratedFDeriv ℝ m (c.1.jCoord x (bas A l)) z -
          iteratedFDeriv ℝ m (a.1.jCoord x (bas A l)) z‖ < ε'}, ?_, ?_, ?_⟩
  · unfold Topo.PairOpen
    letI := TopologicalSpace.generateFrom {s | FloerBasic k' δ' tubes cut s}
    refine isOpen_biInter_finset fun l _ => isOpen_biInter_finset fun m _ => ?_
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      (FloerBasic.j a.1 x (bas A l) m _ hKx hKxS ε' hε')
  · simp only [mem_iInter, mem_setOf_eq]
    intro l _ m _ z _
    rw [sub_self, norm_zero]
    exact hε'
  intro c hc y hy r hr i j
  simp only [mem_iInter, mem_setOf_eq] at hc
  have hyB : y ∈ closedBall y0 (ρ/2) := ball_subset_closedBall hy
  have hNo : IsOpen (ball y0 (ρ/2)) := isOpen_ball
  have hNV : ball y0 (ρ/2) ⊆ L ⁻¹' eW A x := ball_subset_closedBall.trans hBV
  have hU := hNo.uniqueDiffOn (𝕜 := ℝ)
  have hjs : ∀ (P : FloerCylinderPath T p q) (l : Fin A.n),
      ContDiffOn ℝ ∞ (P.jCoord x (bas A l)) (univ ×ˢ (extChartAt T.I x).target) :=
    fun P l => smooth_jc (T := T) x P.J P.smoothJ (bas A l)
  obtain ⟨D, hD⟩ : ∃ D : Fin A.n → ℝ × T.E → T.E,
      D = fun l z => c.1.jCoord x (bas A l) z - a.1.jCoord x (bas A l) z := ⟨_, rfl⟩
  have hDs : ∀ l, ContDiffOn ℝ ∞ (D l) (univ ×ˢ (extChartAt T.I x).target) := by
    intro l; rw [hD]; exact (hjs c.1 l).sub (hjs a.1 l)
  have hcomp : ∀ l, ContDiffOn ℝ ∞ (D l ∘ fun y => psi A x (L y)) (ball y0 (ρ/2)) :=
    fun l => (hDs l).comp (hψ.mono hNV) (hψS.mono_left hNV)
  have heq : EqOn (fun y => Kj A (c.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i -
        Kj A (a.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i)
      (fun y => ∑ l, (Bf A x i j l (L y)) ((D l ∘ fun y => psi A x (L y)) y))
      (ball y0 (ρ/2)) := by
    intro y hy
    show Kj A (c.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i -
        Kj A (a.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i = _
    rw [Kj_entry A c.1 x (hNV hy) i j, Kj_entry A a.1 x (hNV hy) i j,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hD]
    exact (map_sub _ _ _).symm
  have hterm : ∀ l, ContDiffOn ℝ ∞
      (fun y => (Bf A x i j l (L y)) ((D l ∘ fun y => psi A x (L y)) y)) (ball y0 (ρ/2)) :=
    fun l => ((hBf i j l).mono hNV).clm_apply (hcomp l)
  have hr' : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ∞ := fun n => by exact WithTop.coe_le_coe.2 le_top
  rw [← iteratedFDerivWithin_of_isOpen r hNo hy, iteratedFDerivWithin_congr heq hy,
    iteratedFDerivWithin_sum_apply hU hy (fun l _ => (hterm l).of_le (hr' r))]
  have hbound : ∀ l, ‖iteratedFDerivWithin ℝ r
      (fun y => (Bf A x i j l (L y)) ((D l ∘ fun y => psi A x (L y)) y)) (ball y0 (ρ/2)) y‖ ≤
      2^k * C * (k.factorial * M^k * ε') := by
    intro l
    refine (norm_iteratedFDerivWithin_clm_apply ((hBf i j l).mono hNV) (hcomp l) hU hy
      (hr' r)).trans ?_
    have hq : ∀ n ≤ r, ‖iteratedFDerivWithin ℝ n (D l ∘ fun y => psi A x (L y))
        (ball y0 (ρ/2)) y‖ ≤ k.factorial * M^k * ε' := by
      intro n hn
      have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := n) (g := D l)
        (f := fun y => psi A x (L y)) (N := ∞) (C := ε') (D := M) (hDs l) (hψ.mono hNV) (hr' n)
        hS.uniqueDiffOn hU (hψS.mono_left hNV) hy (by
          intro m hm
          have hz : psi A x (L y) ∈ (univ : Set ℝ) ×ˢ (extChartAt T.I x).target :=
            hψS (hNV hy)
          have e2 : ∀ (P : FloerCylinderPath T p q),
              iteratedFDerivWithin ℝ m (P.jCoord x (bas A l))
                (univ ×ˢ (extChartAt T.I x).target) (psi A x (L y)) =
              iteratedFDeriv ℝ m (P.jCoord x (bas A l)) (psi A x (L y)) :=
            fun P => iteratedFDerivWithin_of_isOpen m hS hz
          have h1 : ContDiffOn ℝ m (D l) (univ ×ˢ (extChartAt T.I x).target) :=
            (hDs l).of_le (hr' m)
          have h2 : ContDiffOn ℝ m (a.1.jCoord x (bas A l)) (univ ×ˢ (extChartAt T.I x).target) :=
            (hjs a.1 l).of_le (hr' m)
          have h3 : iteratedFDerivWithin ℝ m (fun z => D l z + a.1.jCoord x (bas A l) z)
              (univ ×ˢ (extChartAt T.I x).target) (psi A x (L y)) =
              iteratedFDerivWithin ℝ m (D l) (univ ×ˢ (extChartAt T.I x).target) (psi A x (L y)) +
                iteratedFDerivWithin ℝ m (a.1.jCoord x (bas A l))
                  (univ ×ˢ (extChartAt T.I x).target) (psi A x (L y)) :=
            iteratedFDerivWithin_add_apply' (by first | exact h1 | exact h1 _ hz)
              (by first | exact h2 | exact h2 _ hz) hS.uniqueDiffOn hz
          have h4 : (fun z => D l z + a.1.jCoord x (bas A l) z) = c.1.jCoord x (bas A l) := by
            funext z; rw [hD]; simp
          rw [h4, e2 c.1, e2 a.1] at h3
          rw [eq_sub_of_add_eq h3.symm]
          exact (hc l (Finset.mem_univ _) m (Finset.mem_range.2 (by omega)) _
            ⟨y, hyB, rfl⟩).le)
        (by
          intro m hm1 hm
          rw [iteratedFDerivWithin_of_isOpen m hNo hy]
          refine (hCψ m (by omega) y hyB).trans ?_
          exact (show Cψ ≤ M by rw [hM]; linarith).trans (le_self_pow₀ hM1 (by omega)))
      refine h1.trans ?_
      have hf : ((n.factorial : ℕ) : ℝ) ≤ k.factorial := by
        exact_mod_cast Nat.factorial_le (hn.trans hr)
      have hp : M^n ≤ M^k := pow_le_pow_right₀ hM1 (hn.trans hr)
      calc (n.factorial : ℝ) * ε' * M^n ≤ (k.factorial : ℝ) * ε' * M^k := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hf hε'.le) hp (by positivity)
              (by positivity)
        _ = k.factorial * M^k * ε' := by ring
    have hsum : ∑ q ∈ Finset.range (r+1), (r.choose q : ℝ) *
        ‖iteratedFDerivWithin ℝ q (fun y => Bf A x i j l (L y)) (ball y0 (ρ/2)) y‖ *
        ‖iteratedFDerivWithin ℝ (r - q) (D l ∘ fun y => psi A x (L y)) (ball y0 (ρ/2)) y‖ ≤
        ∑ q ∈ Finset.range (r+1), (r.choose q : ℝ) * (C * (k.factorial * M^k * ε')) := by
      refine Finset.sum_le_sum fun q hq0 => ?_
      have hqr : q ≤ r := by
        have := Finset.mem_range.1 hq0; omega
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul ?_ (hq (r - q) (by omega)) (norm_nonneg _) hC0
      rw [iteratedFDerivWithin_of_isOpen q hNo hy]
      exact (hCB (i, j, l) q (hqr.trans hr) y hyB).trans (hCle _)
    refine hsum.trans ?_
    have h2 : ∑ q ∈ Finset.range (r+1), (r.choose q : ℝ) = 2^r := by
      exact_mod_cast Nat.sum_range_choose r
    rw [← Finset.sum_mul, h2, mul_assoc]
    rw [mul_assoc ((2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr)
      (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hbound l).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (A.n : ℝ) * (2^k * C * (k.factorial * M^k * ε')) = Z * ε' := by rw [hZ]; ring
    _ ≤ ε := hZε

/-- Smallness of the difference of the tube coordinates of `J` on compact sets. -/
theorem J_nbhd {p q : FloerEnd T} (k' : ℕ) (δ' : ℝ)
    (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ) (a : FloerPair T p q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ × (Fin A.n → ℝ)) (K : Set E) (hK : IsCompact K)
    (hKs : ∀ y ∈ K, L y ∈ dom3 A) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ O, Topo.PairOpen k' δ' tubes cut O ∧ a ∈ O ∧ ∀ c ∈ O, ∀ y ∈ K, ∀ r ≤ k,
      ∀ i j : Fin A.n, ‖iteratedFDeriv ℝ r (fun y =>
        Kj A (c.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i -
          Kj A (a.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i) y‖ ≤ ε := by
  have h : ∀ y0 : K, ∃ N ∈ 𝓝 (y0 : E), ∃ O, Topo.PairOpen k' δ' tubes cut O ∧ a ∈ O ∧
      ∀ c ∈ O, ∀ y ∈ N, ∀ r ≤ k, ∀ i j : Fin A.n, ‖iteratedFDeriv ℝ r (fun y =>
        Kj A (c.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i -
          Kj A (a.1.J (L y).1) (L y).2.1 (L y).2.2 (Pi.single j 1) i) y‖ ≤ ε :=
    fun y0 => J_local A k' δ' tubes cut a L y0 (hKs _ y0.2) k ε hε
  choose N hN O hO haO hb using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => N ⟨y, hy⟩) (fun y hy => hN ⟨y, hy⟩)
  refine ⟨⋂ y0 ∈ t, O y0, ?_, ?_, ?_⟩
  · unfold Topo.PairOpen
    letI := TopologicalSpace.generateFrom {s | FloerBasic k' δ' tubes cut s}
    exact isOpen_biInter_finset fun y0 _ => hO y0
  · simp only [mem_iInter]; exact fun y0 _ => haO y0
  · intro c hc y hy r hr i j
    have h2 := ht hy
    simp only [mem_iUnion] at h2
    obtain ⟨y0, hy0, hyN⟩ := h2
    simp only [mem_iInter] at hc
    exact hb y0 c (hc y0 hy0) y hyN r hr i j

end

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
