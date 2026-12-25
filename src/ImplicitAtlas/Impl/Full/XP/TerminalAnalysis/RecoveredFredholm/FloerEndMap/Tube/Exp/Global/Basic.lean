import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Local.Basic

noncomputable section
set_option maxHeartbeats 3000000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp

structure TubeInverse {T : FloerTarget} {p : FloerEnd T} {n : ℕ}
    {frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)}
    (A : TubePath T p n frame) where
  radius : ℝ
  radius_pos : 0 < radius
  image : FloerTime → Set T.M
  log : FloerTime → T.M → Fin n → ℝ
  openImage : IsOpen {z : ℝ × T.M | z.2 ∈ image (z.1 : FloerTime)}
  exp_log : ∀ t x, x ∈ image t → log t x ∈ Metric.ball 0 radius ∧ A.exp t (log t x) = x
  log_exp : ∀ t v, v ∈ Metric.ball 0 radius → A.exp t v ∈ image t ∧ log t (A.exp t v) = v
  smoothExp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I ∞
    (fun z : ℝ × (Fin n → ℝ) => A.exp (z.1 : FloerTime) z.2)
    {z | z.2 ∈ Metric.ball 0 radius}
  smoothLog : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin n → ℝ) ∞
    (fun z : ℝ × T.M => log (z.1 : FloerTime) z.2)
    {z | z.2 ∈ image (z.1 : FloerTime)}



/-- Real lift of the time circle, invariant under each integer shift. -/
private theorem shift_time (t : ℝ) (k : ℤ) : ((t - k : ℝ) : FloerTime) = (t : FloerTime) := by
  have h : Function.Periodic (fun t : ℝ => (t : FloerTime)) 1 := by
    intro r
    change ((r + 1 : ℝ) : FloerTime) = (r : FloerTime)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  simpa using h.sub_int_mul_eq k (x := t)

/-- Compactness of one real period gives a single radius on which each slice
is contained in a genuine local graph homeomorphism and is smooth. -/
private theorem uniformLocal {T : FloerTarget} {p : FloerEnd T} {n : ℕ}
    {frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)}
    (A : TubePath T p n frame) (hL : ∀ t : ℝ, Nonempty (TubeLocal A t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0:ℝ) 1,
      (∀ v : Fin n → ℝ, v ∈ Metric.ball 0 ρ →
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I ∞
          (fun z : ℝ × (Fin n → ℝ) => A.exp (z.1 : FloerTime) z.2) (t,v)) ∧
      ∃ L : TubeLocal A t, ∀ v : Fin n → ℝ, v ∈ Metric.ball 0 ρ → (t,v) ∈ L.homeo.source := by
  let V := Fin n → ℝ
  let Q : ℝ → ℝ → Prop := fun r t =>
    (∀ v : V, v ∈ Metric.ball 0 r →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) T.I ∞
        (fun z : ℝ × V => A.exp (z.1 : FloerTime) z.2) (t,v)) ∧
    ∃ L : TubeLocal A t, ∀ v : V, v ∈ Metric.ball 0 r → (t,v) ∈ L.homeo.source
  have hmono : ∀ (r r' t : ℝ), r' ≤ r → Q r t → Q r' t := by
    intro r r' t h ⟨hsm,L,hL⟩
    exact ⟨fun v hv => hsm v (Metric.ball_subset_ball h hv), L,
      fun v hv => hL v (Metric.ball_subset_ball h hv)⟩
  have hloc : ∀ t₀ : ℝ, ∃ r > 0, ∀ᶠ t in 𝓝 t₀, Q r t := by
    intro t₀
    obtain ⟨L⟩ := hL t₀
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.mp (L.homeo.open_source.mem_nhds L.mem_center)
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff_ball.mp (A.smoothNear t₀)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    refine ⟨r,hr,?_⟩
    filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht
    have hmem : ∀ v : V, v ∈ Metric.ball 0 r → (t,v) ∈ Metric.ball (t₀,(0:V)) r := by
      intro v hv
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ht hv
    have h0 : (t,(0:V)) ∈ L.homeo.source :=
      h₁ (Metric.ball_subset_ball (min_le_left _ _) (hmem 0 (Metric.mem_ball_self hr)))
    let L' : TubeLocal A t := ⟨L.homeo,h0,L.forward,L.smoothInv⟩
    exact ⟨fun v hv => h₂ _ (Metric.ball_subset_ball (min_le_right _ _) (hmem v hv)),
      L',fun v hv => h₁ (Metric.ball_subset_ball (min_le_left _ _) (hmem v hv))⟩
  refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).induction_on
    (p := fun s => ∃ r > 0, ∀ t ∈ s, Q r t) ⟨1,one_pos,fun t ht => ht.elim⟩ ?_ ?_ ?_
  · rintro s s' hss ⟨r,hr,h⟩
    exact ⟨r,hr,fun t ht => h t (hss ht)⟩
  · rintro s s' ⟨r,hr,h⟩ ⟨r',hr',h'⟩
    refine ⟨min r r',lt_min hr hr',fun t ht => ?_⟩
    rcases ht with ht|ht
    · exact hmono _ _ _ (min_le_left _ _) (h t ht)
    · exact hmono _ _ _ (min_le_right _ _) (h' t ht)
  · intro t₀ _
    obtain ⟨r,hr,h⟩ := hloc t₀
    exact ⟨{t | Q r t},mem_nhdsWithin_of_mem_nhds h,r,hr,fun t ht => ht⟩

theorem tubeInverseOfLocal :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    ∀ (A : TubePath T p n frame), (∀ t : ℝ, Nonempty (TubeLocal A t)) → Nonempty (TubeInverse A) := by
  intro T p n frame A hL
  classical
  letI := T.σ.manifold
  let V := Fin n → ℝ
  obtain ⟨ρ,hρ,hQ⟩ := uniformLocal A hL
  let B : Set V := Metric.ball 0 ρ
  have hB : IsOpen B := Metric.isOpen_ball
  have hrep : ∀ t : FloerTime, ∃ r : ℝ, (r : FloerTime) = t := QuotientAddGroup.mk_surjective
  have hinj : ∀ t : FloerTime, Set.InjOn (A.exp t) B := by
    intro t
    obtain ⟨r,rfl⟩ := hrep t
    let s : ℝ := r - ⌊r⌋
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg r,(Int.fract_lt_one r).le⟩
    obtain ⟨L,hLs⟩ := (hQ s hs).2
    intro v hv w hw heq
    have he : L.homeo (s,v) = L.homeo (s,w) := by
      rw [L.forward _ (hLs v hv), L.forward _ (hLs w hw)]
      change (s,A.exp (s : FloerTime) v) = (s,A.exp (s : FloerTime) w)
      simp only [s,shift_time]
      rw [heq]
    exact congrArg Prod.snd (L.homeo.injOn (hLs v hv) (hLs w hw) he)
  let image : FloerTime → Set T.M := fun t => A.exp t '' B
  let log : FloerTime → T.M → V := fun t x =>
    if hx : x ∈ image t then Classical.choose hx else 0
  have hlog : ∀ t x, x ∈ image t → log t x ∈ B ∧ A.exp t (log t x) = x := by
    intro t x hx
    rw [show log t x = Classical.choose hx by simp [log,hx]]
    exact Classical.choose_spec hx
  have hexp : ∀ t v, v ∈ B → A.exp t v ∈ image t ∧ log t (A.exp t v) = v := by
    intro t v hv
    have hx : A.exp t v ∈ image t := ⟨v,hv,rfl⟩
    exact ⟨hx,hinj t (hlog t _ hx).1 hv (hlog t _ hx).2⟩
  let I : Set (ℝ × T.M) := {z | z.2 ∈ image (z.1 : FloerTime)}
  -- Restrict each actual local graph to the same ball. Its image is open,
  -- lies in the global lifted image and computes the unique global log.
  have hlocal : ∀ (s : ℝ) (L : TubeLocal A s),
      ∃ O : Set (ℝ × T.M), IsOpen O ∧ O ⊆ I ∧ O ⊆ L.homeo.target ∧
        (∀ z ∈ O, log (z.1 : FloerTime) z.2 = (L.homeo.symm z).2) ∧
        (∀ v : V, v ∈ B → (s,v) ∈ L.homeo.source → (s,A.exp (s : FloerTime) v) ∈ O) := by
    intro s L
    let W : Set (ℝ × V) := L.homeo.source ∩ Prod.snd ⁻¹' B
    have hW : IsOpen W := L.homeo.open_source.inter (hB.preimage continuous_snd)
    let O := L.homeo '' W
    have hOW : ∀ z ∈ O, ∃ w : ℝ × V, w ∈ W ∧ z = (w.1,A.exp (w.1 : FloerTime) w.2) ∧
        L.homeo.symm z = w := by
      rintro z ⟨w,hw,rfl⟩
      exact ⟨w,hw,L.forward w hw.1,L.homeo.left_inv hw.1⟩
    refine ⟨O,L.homeo.isOpen_image_of_subset_source hW inter_subset_left, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl,_⟩ := hOW z hz
      exact (hexp _ _ hw.2).1
    · rintro z ⟨w,hw,rfl⟩
      exact L.homeo.map_source hw.1
    · intro z hz
      obtain ⟨w,hw,he,hi⟩ := hOW z hz
      rw [hi,he]
      exact (hexp _ _ hw.2).2
    · intro v hv hs
      exact ⟨(s,v),⟨hs,hv⟩,L.forward _ hs⟩
  -- At every point of the lifted global image use the chart at its real
  -- fractional representative, shifting by a fixed integer on a neighborhood.
  have hchart : ∀ z ∈ I, ∃ (k : ℤ) (s : ℝ) (L : TubeLocal A s) (O : Set (ℝ × T.M)),
      IsOpen O ∧ O ⊆ I ∧ O ⊆ L.homeo.target ∧ (z.1 - k,z.2) ∈ O ∧
      ∀ y ∈ O, log (y.1 : FloerTime) y.2 = (L.homeo.symm y).2 := by
    rintro ⟨t,x⟩ hx
    let k := ⌊t⌋
    let s := t-k
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
    obtain ⟨L,hLs⟩ := (hQ s hs).2
    obtain ⟨O,ho,hOI,hOt,hl,hmem⟩ := hlocal s L
    obtain ⟨v,hv,he⟩ := hx
    refine ⟨k,s,L,O,ho,hOI,hOt,?_,hl⟩
    have h := hmem v hv (hLs v hv)
    change (s,A.exp (s : FloerTime) v) ∈ O at h
    rw [show (s : FloerTime) = (t : FloerTime) from shift_time t k,he] at h
    exact h
  have hI : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨k,s,L,O,ho,hOI,hOt,hzO,hl⟩ := hchart z hz
    let tr : ℝ × T.M → ℝ × T.M := fun y => (y.1 - k,y.2)
    have hc : Continuous tr := (continuous_fst.sub continuous_const).prod_mk continuous_snd
    refine Filter.mem_of_superset ((ho.preimage hc).mem_nhds (show tr z ∈ O from hzO)) ?_
    intro y hy
    have h := hOI hy
    change y.2 ∈ image ((y.1 - k : ℝ) : FloerTime) at h
    rwa [shift_time] at h
  refine ⟨{
    radius := ρ
    radius_pos := hρ
    image := image
    log := log
    openImage := hI
    exp_log := hlog
    log_exp := hexp
    smoothExp := ?_
    smoothLog := ?_ }⟩
  · rintro ⟨t,v⟩ hv
    let k := ⌊t⌋
    let s := t-k
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
    have h := (hQ s hs).1 v hv
    let tr : ℝ × V → ℝ × V := fun y => (y.1-k,y.2)
    have htr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ,V)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ,V)) ∞ tr (t,v) := by
      exact (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp (t,v) contMDiffAt_fst).prod_mk contMDiffAt_snd
    have hcomp := h.comp (t,v) htr
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).contMDiffWithinAt
    change A.exp (y.1 : FloerTime) y.2 = A.exp ((y.1-k : ℝ) : FloerTime) y.2
    rw [shift_time]
  · intro z hz
    obtain ⟨k,s,L,O,ho,hOI,hOt,hzO,hl⟩ := hchart z hz
    let tr : ℝ × T.M → ℝ × T.M := fun y => (y.1-k,y.2)
    have htr : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod T.I) ∞ tr z := by
      exact (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp z contMDiffAt_fst).prod_mk contMDiffAt_snd
    have hInv : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ,V)) ∞ L.homeo.symm (tr z) :=
      L.smoothInv.contMDiffAt (L.homeo.open_target.mem_nhds (hOt hzO))
    have hcomp := contMDiffAt_snd.comp z (hInv.comp z htr)
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hc : Continuous tr := (continuous_fst.sub continuous_const).prod_mk continuous_snd
    filter_upwards [(ho.preimage hc).mem_nhds (show tr z ∈ O from hzO)] with y hy
    have h := hl (tr y) hy
    change log ((y.1-k : ℝ) : FloerTime) y.2 = (L.homeo.symm (tr y)).2 at h
    rwa [shift_time] at h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp
