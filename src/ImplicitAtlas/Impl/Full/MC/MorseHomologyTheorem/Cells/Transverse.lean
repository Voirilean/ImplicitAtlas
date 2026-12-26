import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Structure
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.Proof

/-!
# The level sphere of a cell, the trajectories it carries, and their transversality
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

namespace Frame

variable {k : ℕ} (Φ' : Frame F (k+1)) (r : CritIdx F (k+1))

/-- The level sphere of the descending cell of `r`. -/
def sph : C(Bdry Φ'.q, X) :=
  ⟨fun x => (Φ'.std r).cellPt Φ'.q x.1,
    ((Φ'.std r).cellPt_cont Φ'.q Φ'.hq).comp continuous_subtype_val⟩

theorem sph_stable (x : Bdry Φ'.q) : Φ'.sph r x ∈ stable F r.1 :=
  (Φ'.std r).cellPt_stable Φ'.q Φ'.hq x.1

theorem sph_ne (x : Bdry Φ'.q) : Φ'.sph r x ≠ r.1 := fun h =>
  ne_zero_of_bdry Φ'.q Φ'.hq x (((Φ'.std r).cellPt_eq_iff Φ'.q Φ'.hq x.1).mp h)

theorem sph_level (x : Bdry Φ'.q) : f (Φ'.sph r x) = (Φ'.std r).c :=
  (Φ'.std r).cellPt_level Φ'.q Φ'.hq x.2

theorem sph_mem (hMS : IsMorseSmale F) (x : Bdry Φ'.q) : Φ'.sph r x ∈ level F (k+1) := by
  have h := stable_sub_level hMS r.2.1 (Φ'.sph_stable r x) (Φ'.sph_ne r x)
  rwa [r.2.2] at h

theorem sph_inj : Function.Injective (Φ'.sph r) := fun x y h =>
  Subtype.ext ((Φ'.std r).cellPt_injective_on Φ'.q Φ'.hq x.2.le y.2.le h)

theorem sph_surj {y : X} (hy : y ∈ stable F r.1) (hc : f y = (Φ'.std r).c) :
    ∃ x : Bdry Φ'.q, Φ'.sph r x = y := by
  obtain ⟨x, hx, h⟩ := (Φ'.std r).exists_cellPt Φ'.q Φ'.hq hy hc
  exact ⟨⟨x, hx⟩, h⟩

/-! ### Trajectories -/

variable {Λ : Type} (α : Λ) (p : CritIdx F k)

/-- The points of the level sphere lying on trajectories to `p`. -/
abbrev Meet : Type := {x : Bdry Φ'.q // Φ'.sph r x ∈ unstable F p.1}

theorem r_ne_p : r.1 ≠ p.1 := by
  intro h
  have h1 := r.2.2
  rw [h, p.2.2] at h1
  omega

/-- The constant simplex path. -/
def constPath : AN.FloerMorsePath 0 1 where
  positive := one_pos
  vertex := fun _ => 0
  first := rfl
  last := Fin.ext rfl
  ordered := monotone_const
  line := fun _ _ => AN.FloerSimplex.vertex 0
  smooth := fun _ => contDiff_const
  flow := fun _ _ j => j.elim0
  leftLimit := fun _ => tendsto_const_nhds
  rightLimit := fun _ => tendsto_const_nhds

theorem orbit_descent (hMS : IsMorseSmale F) (y : X) : descentLine J f (fun t => dflow F t y) := by
  refine ((basics F hMS).hdesc _).mpr ?_
  have e : (fun t => dflow F (-t) y) = fun t => F.act t y := by
    funext t
    unfold dflow
    rw [neg_neg]
  rw [e]
  exact F.solves y

/-- The trajectory through a point of `Meet`. -/
def traj (hMS : IsMorseSmale F) (x : Φ'.Meet r p) : MorseTrajectory J f 0 Λ where
  k := 1
  positive := one_pos
  line := constPath
  u := fun _ t => dflow F t (Φ'.sph r x.1)
  crit := ![r.1, p.1]
  critLocus := fun i => by
    fin_cases i
    · exact r.2.1
    · exact p.2.1
  flow := fun _ => orbit_descent hMS _
  ends := fun i => by
    have h1 : lineEnds (fun t => dflow F t (Φ'.sph r x.1)) r.1 p.1 :=
      ⟨(mem_stable_iff F _ _).mp (Φ'.sph_stable r x.1), (mem_unstable_iff F _ _).mp x.2⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h1
  labelFrom := α
  labelTo := α
  label_agree := rfl

theorem traj_stable (hMS : IsMorseSmale F) (x : Φ'.Meet r p) :
    Stable (Φ'.traj r α p hMS x) := by
  haveI := M.hausdorff
  refine (stable_iff_no_constant _).mpr ?_
  rintro i ⟨z, hz⟩
  have h : ∀ t, dflow F t (Φ'.sph r x.1) = z.1 := fun t => congrArg Prod.fst (hz t)
  have h1 := (mem_stable_iff F _ _).mp (Φ'.sph_stable r x.1)
  have h2 := (mem_unstable_iff F _ _).mp x.2
  have e1 : r.1 = z.1 := tendsto_nhds_unique h1
    (tendsto_const_nhds.congr fun t => (h t).symm)
  have e2 : p.1 = z.1 := tendsto_nhds_unique h2
    (tendsto_const_nhds.congr fun t => (h t).symm)
  exact r_ne_p r p (e1.trans e2.symm)

/-- The class of the trajectory through a point of `Meet`. -/
def cls (hMS : IsMorseSmale F) (x : Φ'.Meet r p) : MorseSpace J f 0 Λ (r.1, α) (p.1, α) :=
  Quotient.mk _ ⟨Φ'.traj r α p hMS x, Φ'.traj_stable r α p hMS x, rfl, rfl⟩

theorem cls_injective (hMS : IsMorseSmale F) : Function.Injective (Φ'.cls r α p hMS) := by
  intro x x' h
  haveI := M.hausdorff
  have hB := basics F hMS
  have h' : TrajectoryIso (Φ'.traj r α p hMS x) (Φ'.traj r α p hMS x') := Quotient.exact h
  obtain ⟨hk, hi⟩ := h'
  obtain ⟨a, ha⟩ := hi (0 : Fin 1)
  have h0 : Φ'.sph r x.1 = dflow F a (Φ'.sph r x'.1) := by
    have h1 := (ha 0).2
    change dflow F 0 (Φ'.sph r x.1) = dflow F (0 + a) (Φ'.sph r x'.1) at h1
    rwa [dflow_zero, zero_add] at h1
  have hnc : Φ'.sph r x'.1 ∉ criticalLocus E f := by
    intro hc
    exact Φ'.sph_ne r x'.1 (crit_eq_of_stable hB hc (Φ'.sph_stable r x'.1))
  have hs := strictAnti_orbit F hB.hdesc hB.hcrit hB.hfix hB.smooth hnc
  have ha0 : a = 0 := by
    refine hs.injective ?_
    show f (dflow F a (Φ'.sph r x'.1)) = f (dflow F 0 (Φ'.sph r x'.1))
    rw [← h0, dflow_zero, Φ'.sph_level, Φ'.sph_level]
  rw [ha0, dflow_zero] at h0
  exact Subtype.ext (Φ'.sph_inj r h0)

theorem cls_surjective (hMS : IsMorseSmale F) : Function.Surjective (Φ'.cls r α p hMS) := by
  haveI := M.hausdorff
  have hB := basics F hMS
  intro u
  refine Quotient.inductionOn u fun σ => ?_
  obtain ⟨σ, hs, hsrc, htgt⟩ := σ
  have hc0 : σ.crit ⟨0, Nat.succ_pos _⟩ = r.1 := congrArg Prod.fst hsrc
  have hcl : σ.crit (Fin.last σ.k) = p.1 := congrArg Prod.fst htgt
  have hα : σ.labelFrom = α := congrArg Prod.snd hsrc
  have hk : σ.k = 1 := by
    have h := index_chain F hB.hdesc hB.huniq hB.hfix hMS σ hs σ.k (Nat.lt_succ_self _)
    have e : (⟨σ.k, Nat.lt_succ_self _⟩ : Fin (σ.k+1)) = Fin.last σ.k := rfl
    rw [e, hcl, hc0, p.2.2, r.2.2] at h
    have := σ.positive
    omega
  have hcast : (⟨0, σ.positive⟩ : Fin σ.k).castSucc = ⟨0, Nat.succ_pos _⟩ := rfl
  have hsucc : (⟨0, σ.positive⟩ : Fin σ.k).succ = Fin.last σ.k :=
    Fin.ext (by simp [hk])
  have hL : Line F r.1 p.1 (σ.u ⟨0, σ.positive⟩) := by
    have h := piece_line F hB.hdesc hB.huniq hB.hfix σ hs ⟨0, σ.positive⟩
    rwa [hcast, hsucc, hc0, hcl] at h
  set u0 := σ.u ⟨0, σ.positive⟩ with hu0
  set c := (Φ'.std r).c with hcdef
  have habove := hL.above F hB.hdesc hB.hcrit hB.hfix hB.smooth 0
  have hbelow := hL.below F hB.hdesc hB.hcrit hB.hfix hB.smooth 0
  have hpc : f p.1 < c := (Φ'.std r).lower p.1 p.2.1 (habove.trans hbelow)
  have hcr : c < f r.1 := (Φ'.std r).c_lt
  have hcont : Continuous fun t => f (u0 t) := hB.smooth.continuous.comp (hL.cont F)
  have h1 : ∀ᶠ t in atBot, c < f (u0 t) :=
    ((hB.smooth.continuous.tendsto r.1).comp hL.bot).eventually (lt_mem_nhds hcr)
  have h2 : ∀ᶠ t in atTop, f (u0 t) < c :=
    ((hB.smooth.continuous.tendsto p.1).comp hL.top).eventually (gt_mem_nhds hpc)
  obtain ⟨t1, ht1⟩ := h1.exists
  obtain ⟨t2, ht2⟩ := h2.exists
  obtain ⟨t, ht⟩ := intermediate_value_univ t2 t1 hcont ⟨ht2.le, ht1.le⟩
  have hmem := hL.mem F t
  obtain ⟨x, hx⟩ := Φ'.sph_surj r hmem.1 ht
  have hxp : Φ'.sph r x ∈ unstable F p.1 := by rw [hx]; exact hmem.2
  refine ⟨⟨x, hxp⟩, Quotient.sound ?_⟩
  refine ⟨hk.symm, fun i => ⟨t, fun s => ⟨Subsingleton.elim _ _, ?_⟩⟩⟩
  have hi : Fin.cast hk.symm i = ⟨0, σ.positive⟩ := by
    refine Fin.ext ?_
    have := i.2
    change i.val < 1 at this
    show i.val = 0
    omega
  show dflow F s (Φ'.sph r x) = σ.u (Fin.cast hk.symm i) (s + t)
  rw [hi, hx, ← hu0, hL.eq_flow F (s + t), hL.eq_flow F t, ← dflow_add]

/-- Trajectories from `r` to `p` are the points of the level sphere lying on the ascending set
of `p`. -/
def meetEquiv (hMS : IsMorseSmale F) :
    Φ'.Meet r p ≃ MorseSpace J f 0 Λ (r.1, α) (p.1, α) :=
  Equiv.ofBijective _ ⟨Φ'.cls_injective r α p hMS, Φ'.cls_surjective r α p hMS⟩

theorem meet_finite (hMS : IsMorseSmale F) : Finite (Φ'.Meet r p) := by
  haveI := M.hausdorff
  have h := ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.proved E X M J f F hMS
    Unit (r.1, ()) (p.1, ()) r.2.1 p.2.1 (by rw [r.2.2, p.2.2])
  haveI := h.1
  haveI := h.2
  have : Finite (MorseSpace J f 0 Unit (r.1, ()) (p.1, ())) := finite_of_compact_of_discrete
  exact Finite.of_equiv _ (Φ'.meetEquiv r () p hMS).symm

/-! ### Transversality -/

set_option maxHeartbeats 6400000 in
theorem chart_at (hMS : IsMorseSmale F) (Φ : Frame F k) (x : Φ'.Meet r p) (T : ℝ)
    (hT : dflow F T (Φ'.sph r x.1) ∈ (Φ.std p).B) (U : Set (Fin (k+1) → ℝ)) (hU : IsOpen U)
    (hxU : x.1.1 ∈ U) :
    ∃ W : Set (Fin k → ℝ), IsOpen W ∧ ∃ h0 : (0 : Fin k → ℝ) ∈ W, ∃ j : C(W, Bdry Φ'.q),
      Topology.IsOpenEmbedding j ∧ j ⟨0, h0⟩ = x.1 ∧
        ∀ w : W, (j w).1 ∈ U ∧ dflow F T (Φ'.sph r (j w)) ∈ (Φ.std p).B ∧
          ((Φ.std p).C.e (dflow F T (Φ'.sph r (j w)))).1 = w.1 := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hB := basics F hMS
  let S := Φ'.std r
  have hS : S = Φ'.std r := rfl
  let P := Φ.std p
  have hP : P = Φ.std p := rfl
  let b := Φ'.q
  have hb : b = Φ'.q := rfl
  have hbq := Φ'.hq
  let st := S.star
  have hst : st = S.star := rfl
  let a0 : Fin (k+1) → ℝ := st.fwd b x.1.1
  have ha0 : a0 = st.fwd b x.1.1 := rfl
  have hxb : gauge b x.1.1 = 1 := x.1.2
  have ha0ρ : ‖a0‖ < S.ρ := st.norm_fwd_lt b hbq hxb.le
  let s : (Fin (k+1) → ℝ) → X := fun a => S.C.e.symm (a, 0)
  have hs : s = fun a => S.C.e.symm (a, 0) := rfl
  let D : Set (Fin (k+1) → ℝ) := ball 0 S.ρ
  have hD : D = ball 0 S.ρ := rfl
  have htgt : ∀ a ∈ D, ((a, 0) : Model (k+1) (Module.finrank ℝ E - (k+1))) ∈ S.C.e.target := by
    intro a ha
    refine (S.box _ ?_).1
    rw [Prod.norm_def]
    exact max_le (mem_ball_zero_iff.mp ha).le (by rw [norm_zero]; exact S.ρ_pos.le)
  have ha0D : a0 ∈ D := mem_ball_zero_iff.mpr ha0ρ
  have hyx : Φ'.sph r x.1 = s a0 := by
    show S.C.e.symm (st.fwd b (clamp b x.1.1), 0) = _
    rw [clamp_of_le b hxb.le]
  let y := s a0
  have hy : y = s a0 := rfl
  have hinl : ContMDiff 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, Model (k+1) (Module.finrank ℝ E - (k+1))) ∞
      (ContinuousLinearMap.inl ℝ (Fin (k+1) → ℝ) (Fin (Module.finrank ℝ E - (k+1)) → ℝ)) :=
    ContinuousLinearMap.contMDiff
      (ContinuousLinearMap.inl ℝ (Fin (k+1) → ℝ) (Fin (Module.finrank ℝ E - (k+1)) → ℝ))
  have hsD : ContMDiffOn 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, E) ∞ s D :=
    S.C.smooth_symm.comp hinl.contMDiffOn fun a ha => htgt a ha
  let φ : X → X := F.act (-T)
  have hφ : φ = F.act (-T) := rfl
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := act_smooth (-T)
  let V : Set (Fin (k+1) → ℝ) := (D ∩ (φ ∘ s) ⁻¹' P.B) ∩ st.bwd b ⁻¹' U
  have hV : V = (D ∩ (φ ∘ s) ⁻¹' P.B) ∩ st.bwd b ⁻¹' U := rfl
  have hVo : IsOpen V :=
    ((hφs.continuous.comp_continuousOn hsD.continuousOn).isOpen_inter_preimage isOpen_ball
      (P.B_open hB.smooth.continuous)).inter (hU.preimage (st.bwd_cont b hbq))
  have ha0V : a0 ∈ V := by
    refine ⟨⟨ha0D, ?_⟩, ?_⟩
    · have h9 := hT
      rw [hyx] at h9
      exact h9
    · show st.bwd b a0 ∈ U
      rw [ha0, st.bwd_fwd b hbq]
      exact hxU
  let h : (Fin (k+1) → ℝ) → (Fin k → ℝ) × ℝ := fun a => ((P.C.e (φ (s a))).1, f (s a))
  have hh : h = fun a => ((P.C.e (φ (s a))).1, f (s a)) := rfl
  have hfstP : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ (fun z => (P.C.e z).1) P.C.e.source :=
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin (Module.finrank ℝ E - k) → ℝ)).contMDiff
      |>.comp_contMDiffOn P.C.smooth
  have h1V : ContMDiffOn 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun a => (P.C.e (φ (s a))).1) V :=
    hfstP.comp (hφs.comp_contMDiffOn (hsD.mono fun a ha => ha.1.1)) fun a ha => ha.1.2.1
  have h2V : ContMDiffOn 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, ℝ) ∞ (fun a => f (s a)) V :=
    hB.smooth.comp_contMDiffOn (hsD.mono fun a ha => ha.1.1)
  have hhV : ContDiffOn ℝ ∞ h V :=
    (contMDiffOn_iff_contDiffOn.mp h1V).prod (contMDiffOn_iff_contDiffOn.mp h2V)
  have hstr : HasStrictFDerivAt h (fderiv ℝ h a0) a0 :=
    (hhV.contDiffAt (hVo.mem_nhds ha0V)).hasStrictFDerivAt (by exact_mod_cast le_top)
  have hyst : y ∈ stable F r.1 := by
    have h9 := Φ'.sph_stable r x.1
    rw [hyx] at h9
    exact h9
  have hyun : y ∈ unstable F p.1 := by
    have h9 := x.2
    rw [hyx] at h9
    exact h9
  have hφy : φ y ∈ unstable F p.1 := unstable_flow F hyun T
  have hφB : φ y ∈ P.B := by
    have := hT
    rw [hyx] at this
    exact this
  have ha0t := htgt a0 ha0D
  have hysrc : y ∈ S.C.e.source := S.C.e.map_target ha0t
  have hrk : (k+1) + (Module.finrank ℝ E - (k+1)) = Module.finrank ℝ E := by
    have h1 := index_le hMS r.2.1
    rw [r.2.2] at h1
    omega
  have hpk : k + (Module.finrank ℝ E - k) = Module.finrank ℝ E := by
    have h1 := index_le hMS p.2.1
    rw [p.2.2] at h1
    omega
  have hinj : Function.Injective (fderiv ℝ h a0) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hsm : MDifferentiableAt 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, E) s a0 :=
      (hsD.contMDiffAt (isOpen_ball.mem_nhds ha0D)).mdifferentiableAt (by exact_mod_cast le_top)
    let w : E := mfderiv 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, E) s a0 v
    have hw : w = mfderiv 𝓘(ℝ, Fin (k+1) → ℝ) 𝓘(ℝ, E) s a0 v := rfl
    have hwds : w = S.C.ds (a0, 0) (v, 0) := by
      have hc := mfderiv_comp a0 (S.C.mdiff_symm ha0t)
        (hinl.mdifferentiableAt (x := a0) (by exact_mod_cast le_top))
      rw [hw]
      have e : s = S.C.e.symm ∘
          (ContinuousLinearMap.inl ℝ (Fin (k+1) → ℝ) (Fin (Module.finrank ℝ E - (k+1)) → ℝ)) :=
        rfl
      rw [e, hc, ContinuousLinearMap.mfderiv_eq]
      rfl
    have hdw : S.C.d y w = (v, 0) := by
      rw [hwds]
      exact S.C.d_ds ha0t (v, 0)
    have h1d : DifferentiableAt ℝ (fun a => (P.C.e (φ (s a))).1) a0 :=
      ((contMDiffOn_iff_contDiffOn.mp h1V).contDiffAt (hVo.mem_nhds ha0V)).differentiableAt
        (by exact_mod_cast le_top)
    have h2d : DifferentiableAt ℝ (fun a => f (s a)) a0 :=
      ((contMDiffOn_iff_contDiffOn.mp h2V).contDiffAt (hVo.mem_nhds ha0V)).differentiableAt
        (by exact_mod_cast le_top)
    have hfd : fderiv ℝ h a0 v = (fderiv ℝ (fun a => (P.C.e (φ (s a))).1) a0 v,
        fderiv ℝ (fun a => f (s a)) a0 v) := by
      rw [hh, h1d.fderiv_prod h2d]
      rfl
    rw [hfd, Prod.mk_eq_zero] at hv
    have hfm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y :=
      (hB.smooth y).mdifferentiableAt (by exact_mod_cast le_top)
    have hPm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) (fun z => (P.C.e z).1) (φ y) :=
      (hfstP.contMDiffAt (P.C.e.open_source.mem_nhds hφB.1)).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hφm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ y := act_mdiff (-T) y
    have h2m : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y w = (0 : ℝ) := by
      have hc := mfderiv_comp a0 (I'' := 𝓘(ℝ, ℝ)) hfm hsm
      have h3 := hv.2
      rw [← mfderiv_eq_fderiv] at h3
      have e : (fun a => f (s a)) = f ∘ s := rfl
      rw [e, hc] at h3
      exact h3
    have h1m : (P.C.d (φ y) (dact F (-T) y w)).1 = 0 := by
      have hc1 := mfderiv_comp y (I'' := 𝓘(ℝ, Fin k → ℝ)) hPm hφm
      have hc2 := mfderiv_comp a0 (I'' := 𝓘(ℝ, Fin k → ℝ)) (hPm.comp y hφm) hsm
      have h3 := hv.1
      rw [← mfderiv_eq_fderiv] at h3
      have e : (fun a => (P.C.e (φ (s a))).1) = ((fun z => (P.C.e z).1) ∘ φ) ∘ s := rfl
      rw [e, hc2, hc1] at h3
      rw [← P.C.dmap_fst hφB.1]
      exact h3
    have hwT : w ∈ leafT F atTop y :=
      (S.C.ker_snd hMS r.2.1 r.2.2 hrk hysrc hyst w).mp (by rw [hdw])
    have hpull : ∀ z : E, dact F (-T) y z ∈ leafT F atBot (φ y) → z ∈ leafT F atBot y := by
      intro z hz
      have h4 := leaf_flow (F := F) atBot T (tendsto_atBot_add_const_right _ T tendsto_id)
        (φ y) _ hz
      have e1 : F.act T (φ y) = y := by
        rw [hφ, ← F.compose, add_neg_cancel, F.initial]
      have e2 : dact F T (φ y) (dact F (-T) y z) = z := by
        rw [hφ, dact_comp, add_neg_cancel, dact_zero]
      rwa [e1, e2] at h4
    have hwB : w ∈ leafT F atBot y :=
      hpull w ((P.C.ker_fst hMS p.2.1 p.2.2 hpk hφB.1 hφy _).mp h1m)
    let G : E := MC.gradient J f y
    have hG : G = MC.gradient J f y := rfl
    have hGT : G ∈ leafT F atTop y := by
      refine (S.C.ker_snd hMS r.2.1 r.2.2 hrk hysrc hyst G).mp ?_
      rw [← S.C.dmap_snd hysrc]
      have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E - (k+1)) → ℝ)
          (fun z => (S.C.e z).2) y := by
        have hsm2 := (ContinuousLinearMap.snd ℝ (Fin (k+1) → ℝ)
          (Fin (Module.finrank ℝ E - (k+1)) → ℝ)).contMDiff.comp_contMDiffOn S.C.smooth
        exact (hsm2.contMDiffAt (S.C.e.open_source.mem_nhds hysrc)).mdifferentiableAt
          (by exact_mod_cast le_top)
      refine dmap_gradient (F := F) (fun z => (S.C.e z).2) y hm ?_
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F.act t y ∈ S.C.e.source := by
        have hc : Continuous fun t => F.act t y :=
          F.smooth.continuous.comp (continuous_id.prod_mk continuous_const)
        exact hc.continuousAt.preimage_mem_nhds (S.C.e.open_source.mem_nhds (by rwa [F.initial]))
      filter_upwards [hev] with t ht
      have h5 : F.act t y ∈ stable F r.1 := by
        have := stable_flow F hyst (-t)
        unfold dflow at this
        rwa [neg_neg] at this
      exact (S.C.st _ ht).mp h5
    have hGB : G ∈ leafT F atBot y := by
      refine hpull G ?_
      have e : dact F (-T) y G = MC.gradient J f (φ y) := dact_gradient (-T) y
      rw [e]
      refine (P.C.ker_fst hMS p.2.1 p.2.2 hpk hφB.1 hφy _).mp ?_
      rw [← P.C.dmap_fst hφB.1]
      refine dmap_gradient (F := F) (fun z => (P.C.e z).1) (φ y) hPm ?_
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F.act t (φ y) ∈ P.C.e.source := by
        have hc : Continuous fun t => F.act t (φ y) :=
          F.smooth.continuous.comp (continuous_id.prod_mk continuous_const)
        exact hc.continuousAt.preimage_mem_nhds
          (P.C.e.open_source.mem_nhds (by rw [F.initial]; exact hφB.1))
      filter_upwards [hev] with t ht
      have h5 : F.act t (φ y) ∈ unstable F p.1 := by
        have := unstable_flow F hφy (-t)
        unfold dflow at this
        rwa [neg_neg] at this
      exact (P.C.unst _ ht).mp h5
    have hync : y ∉ criticalLocus E f := by
      intro hc
      exact Φ'.sph_ne r x.1 (hyx.trans (crit_eq_of_stable hB hc hyst))
    have hG0 : G ≠ 0 := fun h0 => hync ((hB.hcrit y).mpr h0)
    have htr : leafT F atBot y ⊔ leafT F atTop y = ⊤ :=
      hMS.2 p.1 p.2.1 r.1 r.2.1 y ⟨hyun, hyst⟩
    have hdim : Module.finrank ℝ ↥(leafT F atBot y ⊓ leafT F atTop y) = 1 := by
      have h6 := Submodule.finrank_sup_add_finrank_inf_eq (leafT F atBot y) (leafT F atTop y)
      rw [htr, finrank_top, finrank_unstableT hMS p.2.1 hyun, finrank_stableT hMS r.2.1 hyst,
        p.2.2, r.2.2] at h6
      omega
    have hspan : Submodule.span ℝ {G} = leafT F atBot y ⊓ leafT F atTop y := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨hGB, hGT⟩
      · rw [hdim, finrank_span_singleton hG0]
    have hwG : w ∈ Submodule.span ℝ {G} := by
      rw [hspan]
      exact ⟨hwB, hwT⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwG
    have hpos : (0 : ℝ) < metric J y G G := metric_pos J y G hG0
    have hc0 : c = 0 := by
      have key : ∀ df : E →L[ℝ] ℝ, df G = metric J y G G → df w = 0 → c = 0 := by
        intro df h7 h9
        have h8 : df (c • G) = c * df G := by rw [map_smul, smul_eq_mul]
        rw [hc, h9, h7] at h8
        rcases mul_eq_zero.mp h8.symm with h10 | h10
        · exact h10
        · exact absurd h10 hpos.ne'
      exact key (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y) (gradient_spec J f y G).symm h2m
    have hw0 : w = 0 := by rw [← hc, hc0, zero_smul]
    have h10 := hdw
    rw [hw0, map_zero] at h10
    exact (congrArg Prod.fst h10).symm
  have hfr : Module.finrank ℝ (Fin (k+1) → ℝ) = Module.finrank ℝ ((Fin k → ℝ) × ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  haveI : T2Space ℝ := OrderClosedTopology.to_t2Space
  haveI : T2Space (Fin (k+1) → ℝ) := Pi.t2Space
  haveI : T2Space (Fin k → ℝ) := Pi.t2Space
  haveI : T2Space ((Fin k → ℝ) × ℝ) := Prod.t2Space
  let e' : (Fin (k+1) → ℝ) ≃L[ℝ] (Fin k → ℝ) × ℝ := (LinearEquiv.ofBijective (fderiv ℝ h a0).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp
        hinj⟩).toContinuousLinearEquiv
  have hstr' : HasStrictFDerivAt h (e' : (Fin (k+1) → ℝ) →L[ℝ] (Fin k → ℝ) × ℝ) a0 := by
    have : (e' : (Fin (k+1) → ℝ) →L[ℝ] (Fin k → ℝ) × ℝ) = fderiv ℝ h a0 :=
      ContinuousLinearMap.ext fun v => rfl
    rw [this]
    exact hstr
  let Ψ := hstr'.toPartialHomeomorph h
  have hΨ : Ψ = hstr'.toPartialHomeomorph h := rfl
  have hΨc : ∀ a, Ψ a = h a := fun a => rfl
  have ha0Ψ : a0 ∈ Ψ.source := hstr'.mem_toPartialHomeomorph_source
  have hha0 : h a0 = (0, S.c) := by
    refine Prod.ext ?_ ?_
    · exact (P.C.unst _ hφB.1).mp hφy
    · have h9 := Φ'.sph_level r x.1
      rw [hyx] at h9
      exact h9
  let W : Set (Fin k → ℝ) := (fun w => ((w, S.c) : (Fin k → ℝ) × ℝ)) ⁻¹'
    (Ψ.target ∩ Ψ.symm ⁻¹' V)
  have hW : W = (fun w => ((w, S.c) : (Fin k → ℝ) × ℝ)) ⁻¹'
    (Ψ.target ∩ Ψ.symm ⁻¹' V) := rfl
  have hWo : IsOpen W :=
    (Ψ.continuousOn_symm.isOpen_inter_preimage Ψ.open_target hVo).preimage
      (continuous_id.prod_mk continuous_const)
  have h0W : (0 : Fin k → ℝ) ∈ W := by
    have h1 : Ψ a0 = (0, S.c) := (hΨc a0).trans hha0
    refine ⟨by show (0, S.c) ∈ Ψ.target; rw [← h1]; exact Ψ.map_source ha0Ψ, ?_⟩
    show Ψ.symm (0, S.c) ∈ V
    rw [← h1, Ψ.left_inv ha0Ψ]
    exact ha0V
  have hah : ∀ w : W, h (Ψ.symm (w.1, S.c)) = (w.1, S.c) := fun w =>
    (hΨc _).symm.trans (Ψ.right_inv w.2.1)
  have haρ : ∀ w : W, ‖Ψ.symm (w.1, S.c)‖ ≤ S.ρ := fun w =>
    (mem_ball_zero_iff.mp w.2.2.1.1).le
  have hbd : ∀ w : W, gauge b (st.bwd b (Ψ.symm (w.1, S.c))) = 1 := fun w =>
    st.gauge_bwd_eq b hbq (haρ w) (congrArg Prod.snd (hah w))
  have hjc : Continuous fun w : W => st.bwd b (Ψ.symm (w.1, S.c)) :=
    (st.bwd_cont b hbq).comp (Ψ.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prod_mk continuous_const) fun w => w.2.1)
  let j : C(W, Bdry b) := ⟨fun w => ⟨st.bwd b (Ψ.symm (w.1, S.c)), hbd w⟩, hjc.subtype_mk _⟩
  have hsph : ∀ w : W, Φ'.sph r (j w) = s (Ψ.symm (w.1, S.c)) := by
    intro w
    show S.C.e.symm (st.fwd b (clamp b (st.bwd b (Ψ.symm (w.1, S.c)))), 0) = _
    rw [clamp_of_le b (hbd w).le, st.fwd_bwd b hbq]
  have hprop : ∀ w : W, (j w).1 ∈ U ∧ dflow F T (Φ'.sph r (j w)) ∈ P.B ∧
      (P.C.e (dflow F T (Φ'.sph r (j w)))).1 = w.1 := by
    intro w
    refine ⟨w.2.2.2, ?_, ?_⟩
    · rw [hsph]
      exact w.2.2.1.2
    · rw [hsph]
      exact congrArg Prod.fst (hah w)
  have hjinj : Function.Injective j := by
    intro w w' hww
    refine Subtype.ext ?_
    rw [← (hprop w).2.2, ← (hprop w').2.2, hww]
  have hjopen : IsOpenMap j := by
    intro O hO
    obtain ⟨O', hO', hOe⟩ := isOpen_induced_iff.mp hO
    have e : j '' O = (fun z : Bdry b => st.fwd b z.1) ⁻¹'
        ((V ∩ Ψ.source) ∩ h ⁻¹' (O' ×ˢ (univ : Set ℝ))) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hfw : st.fwd b (j w).1 = Ψ.symm (w.1, S.c) := st.fwd_bwd b hbq _
        show st.fwd b (j w).1 ∈ (V ∩ Ψ.source) ∩ h ⁻¹' (O' ×ˢ (univ : Set ℝ))
        rw [hfw]
        refine ⟨⟨w.2.2, Ψ.map_target w.2.1⟩, ?_, mem_univ _⟩
        rw [hah w]
        show w.1 ∈ O'
        rw [← hOe] at hw
        exact hw
      · rintro ⟨⟨hzV, hzΨ⟩, hzO, -⟩
        let a := st.fwd b z.1
        have ha : a = st.fwd b z.1 := rfl
        have hac : f (s a) = S.c := by
          have h9 : st.g a = st.c := st.g_fwd_of_gauge b hbq z.2
          exact h9
        have hhae : h a = ((h a).1, S.c) := Prod.ext rfl hac
        have hwW : (h a).1 ∈ W := by
          have h1 : Ψ a = ((h a).1, S.c) := (hΨc a).trans hhae
          refine ⟨by show ((h a).1, S.c) ∈ Ψ.target; rw [← h1]; exact Ψ.map_source hzΨ, ?_⟩
          show Ψ.symm ((h a).1, S.c) ∈ V
          rw [← h1, Ψ.left_inv hzΨ]
          exact hzV
        refine ⟨⟨(h a).1, hwW⟩, ?_, Subtype.ext ?_⟩
        · rw [← hOe]
          exact hzO
        · show st.bwd b (Ψ.symm ((h a).1, S.c)) = z.1
          rw [← hhae, ← hΨc, Ψ.left_inv hzΨ]
          exact st.bwd_fwd b hbq z.1
    rw [e]
    refine IsOpen.preimage ((st.fwd_cont b hbq).comp continuous_subtype_val) ?_
    have hhΨ : ContinuousOn h Ψ.source := Ψ.continuousOn
    have e2 : (V ∩ Ψ.source) ∩ h ⁻¹' (O' ×ˢ (univ : Set ℝ)) =
        V ∩ (Ψ.source ∩ h ⁻¹' (O' ×ˢ (univ : Set ℝ))) := inter_assoc _ _ _
    rw [e2]
    exact hVo.inter (hhΨ.isOpen_inter_preimage Ψ.open_source (hO'.prod isOpen_univ))
  refine ⟨W, hWo, h0W, j, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous
    hjinj hjopen, ?_, hprop⟩
  refine Subtype.ext ?_
  show st.bwd b (Ψ.symm (0, S.c)) = x.1.1
  have h1 : Ψ a0 = (0, S.c) := (hΨc a0).trans hha0
  rw [← h1, Ψ.left_inv ha0Ψ, ha0, st.bwd_fwd b hbq]

end Frame

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
