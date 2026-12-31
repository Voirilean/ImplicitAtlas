import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli

/-! Pardon B.2.1–5. The full node problem on the original incidence slice. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes

open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Universality.Existence.BufferedCousin
open ImplicitAtlas.Full.DM.Impl.Deformation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000


section Assembly

variable {I : Context} (A : Pointed I)

theorem long_necks (N d : ℕ) :
    ∀ᶠ p : GWChartParameters N d in 𝓝 0, ∀ j, p.1 j ≠ 0 → 4 < length (p.1 j) := by
  apply eventually_all.mpr
  intro j
  have hc : Continuous (fun p : GWChartParameters N d => ‖p.1 j‖) :=
    ((continuous_apply j).comp continuous_fst).norm
  have hz : ‖(0 : GWChartParameters N d).1 j‖ < Real.exp (-24) := by
    simpa using Real.exp_pos (-24)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz)] with p hp
  intro h
  have hh := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)).mpr hp
  unfold length
  linarith

theorem continuous_center (hs : Selected A) : Continuous A.S.center.map := by
  haveI := A.S.P.geom.total_hausdorff
  let N := A.S.P.geom.norm A.S.s
  have ht : Continuous (A.S.center.map ∘ N.ν) := (selected_center A hs).choose_spec.1.continuous
  apply continuous_iff_isClosed.mpr
  intro B hB
  have he : A.S.center.map ⁻¹' B = N.ν '' ((A.S.center.map ∘ N.ν) ⁻¹' B) := by
    ext q
    constructor
    · intro hq
      obtain ⟨z,rfl⟩ := N.onto q
      exact ⟨z,hq,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact hz
  rw [he]
  exact ((hB.preimage ht).isCompact.image N.continuous).isClosed

variable (h : WT.HolomorphicPatch A.S.P)
    (D : WorkingCover (A.S.P.toData h) A.S.s)

theorem into_window {r : ℝ} {y : A.S.P.B} {j : Fin D.δ} {a : ℂ}
    (hf : Fits D r y j a) (V : Set A.S.P.T)
    (hV : ∀ x z : ℂ, ‖x‖ < 2*r → ‖z‖ < 2*r → x*z = D.τ j y → D.Z j y x z ∈ V)
    (z : ℂ × ℂ) (hz : z ∈ ann a 2) :
    (pair D r y j z).val ∈ V := by
  rw [pair_eq D hf hz]
  exact hV _ _ (bounds hf.1 hz.2.1) (bounds hf.1 hz.2.2)
    ((scaled_mul hz.1 r).trans hf.2.2.2.symm)

theorem central_eq {r : ℝ} {y : A.S.P.B} {j : Fin D.δ}
    (hf : Fits D r y j 0) (hy : y = A.S.s) :
    (pair D r y j 0).val = (A.S.P.realise A.S.s (D.q j)).val := by
  have hq := D.hpO j
  rw [D.hO_eq] at hq
  have h0 : (0:ℂ × ℂ) ∈ ann 0 2 := by simp [ann]
  rw [pair_eq D hf h0]
  obtain ⟨ht,hp,hx,hz⟩ := raw_spec D hf h0
  exact D.hinj j _ ht _ hq.1 ((hp.trans hy).trans (A.S.P.realise _ _).property.symm)
    (hx.trans ((mul_zero _).trans (D.hX0 j).symm))
    (hz.trans ((mul_zero _).trans (D.hY0 j).symm))

variable {d : ℕ}

def pars (φ : GWChartParameters D.δ d → A.S.P.B)
    (ψ : A.S.P.B → GWChartParameters D.δ d) (U : Set (GWChartParameters D.δ d)) :
    Parameters A := ⟨D.δ,d,φ,ψ,U⟩

def disks (r : ℝ) (φ : GWChartParameters D.δ d → A.S.P.B)
    (ψ : A.S.P.B → GWChartParameters D.δ d) (U : Set (GWChartParameters D.δ d)) :
    Disks (pars A h D φ ψ U) where
  m := 0
  patch _ i := Fin.elim0 i
  coord i := Fin.elim0 i
  pair p := pair D r (φ p)
  xy := xy D r
  cyl p j s := lift D r (φ p) j (p.1 j) s ∘ disc

theorem atlas (r : ℝ) (φ : GWChartParameters D.δ d → A.S.P.B)
    (ψ : A.S.P.B → GWChartParameters D.δ d) (U : Set (GWChartParameters D.δ d))
    (hc : ChartOK (pars A h D φ ψ U)) (hf : ∀ p ∈ U, ∀ j, Fits D r (φ p) j (p.1 j))
    (hl : ∀ p ∈ U, ∀ j, p.1 j ≠ 0 → 4 < length (p.1 j))
    (he : ∀ p ∈ U, ∃ e : {j : Fin D.δ // p.1 j = 0} ≃ ↥(A.S.P.obj (φ p)).val.curve.nodes,
      ∀ j, (A.S.P.realise (φ p) (e j).val).val = D.Z j.val (φ p) 0 0) :
    (disks A h D r φ ψ U).NodeAtlas := by
  refine ⟨?_,?_⟩
  · intro j
    refine ⟨(xy_smooth D r j).mono ?_,raw_smooth D r j φ U hc.2.2.2.2.2.2.1
      (fun p hp => hf p hp j)⟩
    rintro _ ⟨p,hp,z,hz,rfl⟩
    exact pair_mem D (hf p hp j) hz
  · intro p hp
    refine ⟨strata D p.1 (hf p hp) (he p hp),?_,?_⟩
    · intro j l hj
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
      have h1 := pair_mem D (hf p hp j) hz
      have h2 := pair_mem D (hf p hp l) hw
      exact Set.disjoint_left.mp (D.hdisj j l hj) h1 ((congrArg Subtype.val heq) ▸ h2)
    · intro j
      refine ⟨hl p hp j,open_pair D (hf p hp j),fun _ hz => xy_pair D (hf p hp j) hz,?_⟩
      intro s
      exact ⟨fun v hv => (ends D (hf p hp j) s v hv).1.contMDiffWithinAt,
        fun v hv => (ends D (hf p hp j) s v hv).2⟩

theorem clear (r : ℝ) (φ : GWChartParameters D.δ d → A.S.P.B)
    (ψ : A.S.P.B → GWChartParameters D.δ d) (U : Set (GWChartParameters D.δ d))
    (hc : ChartOK (pars A h D φ ψ U)) (hf : ∀ p ∈ U, ∀ j, Fits D r (φ p) j (p.1 j))
    (K : Set A.S.P.T) (W : Central A → Set I.X)
    (V : Fin D.δ → Set A.S.P.T)
    (hV : ∀ j, ∀ t ∈ V j, t ∉ K ∧ (∀ l, t ≠ A.S.P.F.mark l (A.S.P.F.proj t)) ∧
      ∀ y : Central A, y.val = t → A.S.center.map y ∈ W (A.S.P.realise A.S.s (D.q j)))
    (hfit : ∀ p ∈ U, ∀ j (x z : ℂ), ‖x‖ < 2*r → ‖z‖ < 2*r →
      x*z = D.τ j (φ p) → D.Z j (φ p) x z ∈ V j) :
    Clearance (disks A h D r φ ψ U) K W := by
  have hw (p) (hp : p ∈ U) (j) (z) (hz : z ∈ ann (p.1 j) 2) :=
    hV j _ (into_window A h D (hf p hp j) _ (hfit p hp j) z hz)
  constructor
  · intro p hp
    constructor
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_,⟨j,z,hz,rfl⟩,rfl⟩
      exact (hw p hp j z hz).1
    · rintro i ⟨_,⟨j,z,hz,rfl⟩,he⟩
      apply (hw p hp j z hz).2.1 i
      rw [show A.S.P.F.proj (pair D r (φ p) j z).val = φ p from (pair D r (φ p) j z).property]
      exact he
  · intro j z hz y hy
    obtain ⟨q,hq,he⟩ := hy
    have hz' : z = A.S.P.realise A.S.s (D.q j) :=
      Subtype.ext (hz.trans (central_eq A h D (hf 0 hc.2.2.1 j) hc.2.2.2.1))
    rw [hz']
    exact (hw 0 hc.2.2.1 j q hq).2.2 y he


theorem nonempty_nodes (hs : Selected A) (hk : KSInjective (A.S.P.toData h) A.S.s)
    (hn : (A.S.P.obj A.S.s).val.curve.nodes.Nonempty)
    (K : Set A.S.P.T) (hK : IsClosed K) (hk' : ∀ z : Central A, z.val ∈ K → z.val ∈ regular A.S)
    (W : Central A → Set I.X) (hw : ∀ z, z.val ∉ regular A.S →
      IsOpen (W z) ∧ A.S.center.map z ∈ W z) :
    ∃ (P : Parameters A) (c : Disks P), ChartOK P ∧ c.NodeAtlas ∧ Clearance c K W := by
  let F := A.S.P.toData h
  obtain ⟨C,hC⟩ := nodal_neighbourhood F A.S.s A.S.stab.range_ok hk hn
  have hw' (j : Fin C.δ) := windows A K hK hk' W hw (continuous_center A hs)
    (A.S.P.realise A.S.s (C.q j)) ((singular F _ _).mpr (C.hq_nodes j))
  choose V ho hm hs' using hw'
  obtain ⟨r,hr,hr',hV⟩ := fit C V ho hm
  obtain ⟨d,hd,e,he,h0,ha,hi,hT⟩ := hC r hr
  let φ := centerChart A e
  obtain ⟨hz,hz'⟩ := center_zero A e he h0
  have ht : Tendsto φ (𝓝 0) (𝓝 A.S.s) := by
    exact (congrArg (fun t => Tendsto φ (𝓝 0) (𝓝 t)) hz').mp (φ.continuousAt hz)
  obtain ⟨U,hU,hu⟩ := good_base A e hd he h0 ha hi _
    ((ht.eventually hV).and (hT.and (long_necks C.δ d)))
  have hf (p) (hp : p ∈ U) (j) : Fits C r (φ p) j (p.1 j) :=
    ⟨hr,hr',(hu p hp).1.1,(hu p hp).2.1.1 j⟩
  refine ⟨pars A h C φ φ.symm U,disks A h C r φ φ.symm U,hU,?_,?_⟩
  · exact atlas A h C r φ φ.symm U hU hf (fun p hp => (hu p hp).2.2)
      (fun p hp => (hu p hp).2.1.2)
  · exact clear A h C r φ φ.symm U hU hf K W V hs' (fun p hp => (hu p hp).1.2)

namespace Basic

/-- Pardon B.2.1–5 on the given incidence slice, for arbitrary total-space
and target-space clearances. -/
theorem proved : NodeProblem := by
  intro I A hs K hK hk W hw
  have h : WT.HolomorphicPatch A.S.P := by
    obtain ⟨x,hP⟩ := A.S.fromAtlas
    rw [hP]
    exact I.hol _ _ A.S.stab.range_ok x
  rcases Set.eq_empty_or_nonempty (A.S.P.obj A.S.s).val.curve.nodes with hn | hn
  · exact empty_nodes A h hn K W
  · obtain ⟨Q,hQ,b,hks,⟨e⟩,hc⟩ := slice_patch A.S
    exact nonempty_nodes A h hs (ks_transport Q A.S.P hQ.1 h b A.S.s e hc hks)
      hn K hK hk W hw

end Basic

end Assembly

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
