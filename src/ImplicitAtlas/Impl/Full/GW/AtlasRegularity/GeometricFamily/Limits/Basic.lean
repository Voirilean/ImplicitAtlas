import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Neck

/-!
Compactness of bounded true solutions with two radii (Pardon
arXiv:1309.2370v6, B.11): every sequence in the tube of radius `ρ` has a
subsequence converging in the tube of radius `C * ρ`.
-/

noncomputable section

open Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinBasic (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance modTopBasic (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTopBasic (I : Context) : TopologicalSpace I.Z :=
  ImplicitAtlas.Full.GW.paramTopology (FinFam I.data (I.B \ I.A))

/-- Transporting a solution does not change its values at the sites. -/
theorem obs_moved (σ : Sites w) {p q : g.D.P} {ξ : (w.f p).X} {ζ : (w.f q).X}
    (hp : ∀ (z : ↥g.fixed) (ξ : (w.f p).X),
      σ.ev p z ξ = w.fld p ξ (g.c.pos p z.val.1 z.val.2))
    (hq : ∀ (z : ↥g.fixed) (ξ : (w.f q).X),
      σ.ev q z ξ = w.fld q ξ (g.c.pos q z.val.1 z.val.2))
    (hm : Moved w p ξ q ζ) : σ.obs q ζ = σ.obs p ξ := by
  have hv : ∀ z : ↥g.fixed, σ.ev q z ζ = σ.ev p z ξ := by
    intro z
    rw [hp, hq]
    have hz : z.val.2 ∈ disk 2 := ball_subset_ball (by norm_num) z.2.1
    exact (g.frame z.val.1 z.val.2).injective (hm.core z.val.1 z.val.2 hz)
  refine Prod.ext ?_ ?_
  · funext i
    change (σ.s.sub i).mkQ (σ.ev q (σ.s.q i) ζ) = (σ.s.sub i).mkQ (σ.ev p (σ.s.q i) ξ)
    rw [hv]
  · change σ.s.small.mkQ (w.coeff q ζ) = σ.s.small.mkQ (w.coeff p ξ)
    rw [hm.coeff]

/-- Sequential compactness of the tubes, with a loss of radius. -/
theorem tube_seq (σ : Sites w) (hg : g.Good) (hw : w.Good) (hI : Indexed σ)
    (hId : Identified σ) :
    ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → C * ρ ≤ r₀ →
      ∀ z : ℕ → (family I g w σ).Q × ↥g.D.U, (∀ i, z i ∈ tubeSet σ ρ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t ∈ tubeSet σ (C * ρ), Tendsto (z ∘ φ) atTop (𝓝 t) := by
  haveI : FiniteDimensional ℝ w.K := hI.2.2.1
  obtain ⟨C, rx, hC, hrx, hx⟩ := extract hg hw
  obtain ⟨Ce, _re, hCe, _hre, hemb⟩ := hw.2.2.2.2.1
  obtain ⟨rc, hrc, hcr⟩ := crossing_eq_pts hg hw
  obtain ⟨-, ⟨ri, hri, hread⟩, -⟩ := hId
  obtain ⟨-, -, hσ⟩ := hI.1
  have hE : ∀ᶠ p in 𝓝 (0 : g.D.P), BaseOK g w Ce p ∧ w.EquationAt p ∧
      (∀ ξ : (w.f p).X, ‖ξ‖ ≤ rc → ξ ∈ w.dom p ∧ PtsOK w p ξ) ∧
      (∀ ξ : (w.f p).X, ‖ξ‖ ≤ ri → ξ ∈ w.dom p → (w.f p).F ξ = 0 →
        (w.read p ξ).val.val = w.tuple p ξ) ∧
      (∀ (z : ↥g.fixed) (ξ : (w.f p).X),
        σ.ev p z ξ = w.fld p ξ (g.c.pos p z.val.1 z.val.2)) ∧
      ∀ ξ : (w.f p).X, σ.L p ξ = σ.unpack (σ.obs p ξ) := by
    filter_upwards [(base_open hg).mem_nhds (base_zero hg), hemb, hcr, hread, hσ,
      hw.2.2.2.2.2] with p h1 h2 h3 h4 h5 h6
    have hest : Est g w Ce p := fun ξ => ⟨(h2 ξ).2.1, (h2 ξ).2.2.1, (h2 ξ).2.2.2⟩
    exact ⟨⟨h1, h6.1, hest⟩, h6.2.1, h3,
      fun ξ hξ hd hF => h4 ξ hξ ⟨hd, hF⟩, h5.1, h5.2⟩
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.1 hE
  refine ⟨C, min rx (min (δ0 / 2) (min rc ri)), hC,
    lt_min hrx (lt_min (half_pos hδ0) (lt_min hrc hri)), fun ρ hρ hρr z hz => ?_⟩
  have h1 : C * ρ ≤ rx := hρr.trans (min_le_left _ _)
  have h2 : C * ρ ≤ δ0 / 2 := hρr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : C * ρ ≤ rc :=
    hρr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : C * ρ ≤ ri :=
    hρr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρC : ρ ≤ C * ρ := le_mul_of_one_le_left hρ.le hC
  have hnear : ∀ p : g.D.P, ‖p‖ ≤ ρ → dist p 0 < δ0 := fun p hp => by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hp.trans (hρC.trans h2)) (half_lt_self hδ0)
  have hz' : ∀ n, ∃ ξ : (w.f (z n).1.1).X, ‖ξ‖ ≤ ρ ∧
      (ξ ∈ w.dom (z n).1.1 ∧ (w.f (z n).1.1).F ξ = 0) ∧
      σ.L (z n).1.1 ξ = (z n).1.2 ∧ w.read (z n).1.1 ξ = (z n).2 := fun n => (hz n).2
  choose ξ hξ hsol hL hrd using hz'
  obtain ⟨φ, hφ, q, hq, hlim, η, hη, -, ζ, hζ, hweak, hmov⟩ :=
    hx ρ hρ h1 (fun n => (z n).1.1) ξ (fun n => (hz n).1) hξ
  have hqE := hball (hnear q hq)
  have hpE := fun n => hball (hnear (z (φ n)).1.1 (hz (φ n)).1)
  have hηc := hqE.2.2.1 η (hη.trans h3)
  have hξi : ∀ n, ‖ξ (φ n)‖ ≤ ri := fun n => (hξ _).trans (hρC.trans h4)
  let d : Data w Ce (C * ρ) :=
    { q := q
      p := fun n => (z (φ n)).1.1
      ξ := fun n => ξ (φ n)
      η := η
      ζ := ζ
      C0 := hCe.le
      baseq := hqE.1
      base := fun n => (hpE n).1
      lim := hlim
      ξR := fun n => (hξ _).trans hρC
      ζR := hζ
      weak := hweak
      moved := hmov
      sol := fun n => ⟨(hsol (φ n)).1.2.2.1,
        (hpE n).2.2.2.1 _ (hξi n) (hsol (φ n)).1 (hsol (φ n)).2⟩
      solq := hηc.1.2.2.1 }
  have hn : ∀ n, PtsOK w (d.p n) (d.ξ n) := fun n =>
    ((hpE n).2.2.1 (ξ (φ n)) ((hξ _).trans (hρC.trans h3))).2
  have hF : (w.f q).F η = 0 :=
    d.equation hg hn hηc.2 hqE.2.1 (fun n => (hpE n).2.1) (fun n => hsol (φ n)) hηc.1
  have hr : (w.read q η).val.val = w.tuple q η :=
    hqE.2.2.2.1 η (hη.trans h4) hηc.1 hF
  refine ⟨φ, hφ, ((q, σ.L q η), w.read q η),
    ⟨hq.trans hρC, η, hη, ⟨hηc.1, hF⟩, rfl, rfl⟩, ?_⟩
  have hLn : ∀ n, σ.L (d.p n) (d.ξ n) = σ.L q (ζ n) := fun n => by
    refine ((hpE n).2.2.2.2.2 (ξ (φ n))).trans ?_
    refine Eq.trans ?_ (hqE.2.2.2.2.2 (ζ n)).symm
    exact congrArg σ.unpack (obs_moved σ (hpE n).2.2.2.2.1 hqE.2.2.2.2.1 (hmov n)).symm
  have hLt : Tendsto (fun n => σ.L (d.p n) (d.ξ n)) atTop (𝓝 (σ.L q η)) :=
    (tendsto_clm_of_weak hweak (σ.L q)).congr fun n => (hLn n).symm
  have hrt : Tendsto (fun n => w.read (d.p n) (d.ξ n)) atTop (𝓝 (w.read q η)) :=
    d.read_tendsto hg hn hηc.2 hr
  refine Tendsto.congr (fun n => ?_) ((hlim.prod_mk_nhds hLt).prod_mk_nhds hrt)
  change (((z (φ n)).1.1, σ.L (z (φ n)).1.1 (ξ (φ n))), w.read (z (φ n)).1.1 (ξ (φ n))) = z (φ n)
  rw [hL, hrd]
  exact rfl

/-- Sequential compactness with limits in a larger set gives a compact set in between. -/
theorem compact_between {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {T T' : Set X}
    (h : ∀ z : ℕ → X, (∀ i, z i ∈ T) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t ∈ T', Tendsto (z ∘ φ) atTop (𝓝 t)) :
    ∃ K, IsCompact K ∧ T ⊆ K ∧ K ⊆ T' := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨closure T, ?_, subset_closure, ?_⟩
  · refine (UniformSpace.isCompact_iff_isSeqCompact).2 fun x hx => ?_
    have hy : ∀ n : ℕ, ∃ y ∈ T, dist (x n) y < 1 / ((n : ℝ) + 1) := fun n =>
      Metric.mem_closure_iff.1 (hx n) _ (by positivity)
    choose y hyT hyd using hy
    obtain ⟨φ, hφ, t, -, ht⟩ := h y hyT
    refine ⟨t, mem_closure_of_tendsto ht (Eventually.of_forall fun n => hyT _), φ, hφ, ?_⟩
    refine ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
    rw [dist_comm]
    exact (hyd (φ n)).le
  · intro t ht
    obtain ⟨y, hyT, hy⟩ := mem_closure_iff_seq_limit.1 ht
    obtain ⟨φ, hφ, t', ht', hlim⟩ := h y hyT
    have e : t = t' := tendsto_nhds_unique (hy.comp hφ.tendsto_atTop) hlim
    rw [e]
    exact ht'

set_option synthInstance.maxHeartbeats 400000 in
/-- The compactness statement used by the neck analysis. -/
theorem compactSolutions (σ : Sites w) (hg : g.Good) (hw : w.Good) (hI : Indexed σ)
    (hId : Identified σ) : (family I g w σ).CompactSolutions := by
  obtain ⟨C, r₀, hC, hr₀, h⟩ := tube_seq σ hg hw hI hId
  haveI : TopologicalSpace.MetrizableSpace ↥g.D.U := hId.1
  haveI : TopologicalSpace.MetrizableSpace (g.D.P × w.K) := inferInstance
  haveI : TopologicalSpace.MetrizableSpace ((g.D.P × w.K) × ↥g.D.U) := inferInstance
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have hρ : 0 < r / C := div_pos hr hC0
  have hCρ : C * (r / C) = r := mul_div_cancel₀ r hC0.ne'
  refine ⟨r / C, hρ, div_le_self hr.le hC, ?_⟩
  refine compact_between (X := (g.D.P × w.K) × ↥g.D.U) (T := tubeSet σ (r / C))
    (T' := tubeSet σ r) fun y hy => ?_
  have := h (r / C) hρ (hCρ.le.trans hrr) y hy
  rwa [hCρ] at this

namespace Basic

/-- Card XT3_GW_REG_FAMILY_LIMITS. -/
theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.Limits := fun _ _ _ σ hg hw hI hId =>
  ⟨tube_seq σ hg hw hI hId, compactSolutions σ hg hw hI hId⟩

end Basic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
