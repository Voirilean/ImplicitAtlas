import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Anchor

/-! A fitting value controls all sufficiently deep slices, with uniformity along converging angles. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

variable {A : DM.CurveCharts}

def AtNeck (I : FloerInteriorLimit S Dom ML) (j : Fin (Dom.k+1)) (m : ℕ)
    (R : ℝ) (p : Fin (S.rep (I.seq m)).1.1) (s : ℝ) : Prop :=
  Deep (Dom.pieceIdx (timeIdx I m)) (Dom.sShift (timeIdx I m)) j R p s

def Fits (I : FloerInteriorLimit S Dom ML) (j : Fin (Dom.k+1))
    (t₀ : AN.AngleCircle) (x : X) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ t : ℕ → AN.AngleCircle, Tendsto t atTop (𝓝 t₀) →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ m in atTop,
      ∀ p s, AtNeck I j (φ m) R p s →
      rho D (mainVal (S.rep (I.seq (φ m))).1.2 p (t m, s)) x < ε

def limitVal (I : FloerInteriorLimit S Dom ML) (i : Fin Dom.k) :=
  Dom.tree.mainCylinderMap I.map i

theorem obsLim_main (I : FloerInteriorLimit S Dom ML) (i : Fin Dom.k) (t : AN.AngleCircle) (s : ℝ) :
    obsLim I (mainQ Dom.tree i t s) =
      ((limitVal I i (t,s), t, ML.line.line i s), Dom.L_lim.point (mainQ Dom.tree i t s)) := by
  unfold obsLim
  rw [mainQ_coords]
  simp only [mainQ, Dom.tree.main_piece]
  rfl

theorem obs_main (S : FloerMarkedSeq D x) (m : ℕ) (p : Fin (S.rep m).1.1)
    (t : AN.AngleCircle) (s : ℝ) :
    (obs S m (mainQ (S.rep m).1.2.tree p t s)).1.1 = mainVal (S.rep m).1.2 p (t,s) := by
  simp only [obs, AN.FloerSmoothBuilding.value, mainQ, AN.FloerCylinderTree.main_piece]
  rfl

theorem anchor_tendsto (dm : Genus0DMData D.curves A)
    (I : FloerInteriorLimit S Dom ML) (i : Fin Dom.k) (s : ℝ)
    (hs : ∀ c : Dom.tree.Branch, (Dom.tree.cylinder i c default).2 ≠ s)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (t : ℕ → AN.AngleCircle) {t₀}
    (ht : Tendsto t atTop (𝓝 t₀)) :
    letI := D.curves.points 0 (2 + S.r)
    Tendsto (fun m => obs S (I.seq (φ m)) (anchor I i (φ m) (t m) s))
      atTop (𝓝 (obsLim I (mainQ Dom.tree i t₀ s))) := by
  letI := D.curves.points 0 (2 + S.r)
  intro V hV
  by_contra h
  obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨χ, -, hz⟩ := anchor_cluster dm I i s hs (hφ.comp hψ.tendsto_atTop)
    (t ∘ ψ) (ht.comp hψ.tendsto_atTop)
  obtain ⟨m,hm⟩ := (hz.eventually hV).exists
  exact hb (χ m) hm

theorem avoids (Dom : FloerDomainLimit S) {i : Fin Dom.k} {j : Fin (Dom.k+1)}
    {l : Filter ℝ} (e : Along i j l) :
    ∀ᶠ s in l, ∀ c : Dom.tree.Branch, (Dom.tree.cylinder i c default).2 ≠ s := by
  apply eventually_all.mpr
  intro c
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact (eventually_lt_atBot _).mono fun _ h => h.ne'
  · exact (eventually_gt_atTop _).mono fun _ h => h.ne

theorem fits_along (dm : Genus0DMData D.curves A) (nc : S.NoConcentration)
    (loc : FloerLocalFacts σ) (I : FloerInteriorLimit S Dom ML)
    {i : Fin Dom.k} {j : Fin (Dom.k+1)} {l : Filter ℝ} [l.NeBot] (e : Along i j l)
    (t₀ : AN.AngleCircle) (a : X)
    (htend : Tendsto (fun s => limitVal I i (t₀,s)) l (𝓝 a)) :
    Fits I j t₀ a := by
  letI := D.curves.points 0 (2 + S.r)
  intro φ hφ t ht ε he
  have hε : 0 < ε / 4 := by positivity
  obtain ⟨R,hR,h⟩ := neck_osc dm ML nc loc j (ε/4) hε
  have hclose : ∀ᶠ s in l, rho D (limitVal I i (t₀,s)) a < ε/4 := by
    have he' : rho D a a < ε/4 := by rw [rho_self]; exact hε
    exact ((rho_cont D).continuousAt.tendsto.comp (htend.prod_mk_nhds tendsto_const_nhds)).eventually
      (Iio_mem_nhds he')
  obtain ⟨s,hs,hdeep,hc⟩ := ((avoids Dom e).and ((anchor_deep I e R).and hclose)).exists
  have ha := (anchor_tendsto dm I i s hs hφ t ht).fst_nhds.fst_nhds
  rw [obsLim_main] at ha
  have hv : ∀ᶠ m in atTop, rho D (obs S (I.seq (φ m)) (anchor I i (φ m) (t m) s)).1.1 a < ε/4 :=
    ((rho_cont D).continuousAt.tendsto.comp (ha.prod_mk_nhds tendsto_const_nhds)).eventually
      (Iio_mem_nhds hc)
  have hp := I.ψ₃_mono.tendsto_atTop.comp hφ
  have hi := ML.ψ₂_mono.tendsto_atTop.comp hp
  refine ⟨R, ?_⟩
  filter_upwards [hv,hφ.eventually hdeep,hp.eventually h,hi.eventually Dom.pieceIdx_surj]
    with m hm hd ho hsurj
  intro p u hu
  unfold anchor at hm
  rw [obs_main] at hm
  have hb := pair_bound (D := D) (S.rep (I.seq (φ m))).1.2 hε hsurj ho hu hd (t m)
  exact lt_of_le_of_lt (rho_tri D _ _ _) ((add_lt_add_of_le_of_lt hb hm).trans
    (by linarith))

theorem fits_unique (I : FloerInteriorLimit S Dom ML)
    {i : Fin Dom.k} {j : Fin (Dom.k+1)} {l : Filter ℝ} [l.NeBot] (e : Along i j l)
    {t₀ : AN.AngleCircle} {a b : X} (ha : Fits I j t₀ a) (hb : Fits I j t₀ b) : a = b := by
  apply rho_eq D
  intro ε hε
  obtain ⟨Ra,hRa⟩ := ha id tendsto_id (fun _ => t₀) tendsto_const_nhds _ (half_pos hε)
  obtain ⟨Rb,hRb⟩ := hb id tendsto_id (fun _ => t₀) tendsto_const_nhds _ (half_pos hε)
  obtain ⟨s, hs⟩ := (anchor_deep I e (max Ra Rb)).exists
  obtain ⟨m,hm, ha',hb'⟩ := (hs.and (hRa.and hRb)).exists
  have h1 := ha' _ _ (deep_weaken hm (le_max_left _ _))
  have h2 := hb' _ _ (deep_weaken hm (le_max_right _ _))
  rw [rho_symm] at h1
  exact (rho_tri D _ _ _).trans ((add_lt_add h1 h2).le.trans_eq (add_halves ε))

theorem atMark_closure (dm : Genus0DMData D.curves A) (I : FloerInteriorLimit S Dom ML)
    {i : Fin Dom.k} {j : Fin (Dom.k+1)} {l : Filter ℝ} [l.NeBot] (e : Along i j l)
    (t : AN.AngleCircle) (a : X) (ha : Tendsto (fun s => limitVal I i (t,s)) l (𝓝 a)) :
    letI := D.curves.points 0 (2+S.r)
    ((a,t,AN.FloerSimplex.vertex (ML.line.vertex j)), atMark Dom j) ∈ closure (rawLim I) := by
  letI := D.curves.points 0 (2+S.r)
  have ht : Tendsto (fun s => Dom.L_lim.point (mainQ Dom.tree i t s)) l (𝓝 (atMark Dom j)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨R, _, hr⟩ := neck_uniform dm ML j (ε/2) (half_pos he) Set.univ
      isOpen_univ (Set.mem_univ _)
    filter_upwards [avoids Dom e, anchor_deep I e R] with s hs hd
    have hz := (anchor_tendsto dm I i s hs tendsto_id (fun _ => t) tendsto_const_nhds).snd_nhds
    have hle : dist (Dom.L_lim.point (mainQ Dom.tree i t s)) (atMark Dom j) ≤ ε / 2 := by
      apply le_of_tendsto (hz.dist tendsto_const_nhds)
      filter_upwards [hd, I.ψ₃_mono.tendsto_atTop.eventually hr] with m hdm hm
      have hq : DeepQ Dom (timeIdx I m) j R (anchor I i m t s) := by
        unfold anchor DeepQ
        dsimp only [FloerInteriorLimit.seq, timeIdx, Function.comp_apply]
        rw [mainQ_coords]
        simp only [mainQ, AN.FloerCylinderTree.main_piece]
        exact hdm
      exact (hm _ (mainQ_valid _ _ _ _) hq).1.le
    exact hle.trans_lt (half_lt_self he)
  have hv : Tendsto (ML.line.line i) l (𝓝 (AN.FloerSimplex.vertex (ML.line.vertex j))) := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ML.line.leftLimit i
    · exact ML.line.rightLimit i
  apply mem_closure_of_tendsto ((ha.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds hv)).prod_mk_nhds ht)
  exact Eventually.of_forall fun s => ⟨mainQ Dom.tree i t s, mainQ_valid _ _ _ _,
    (obsLim_main I i t s).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

