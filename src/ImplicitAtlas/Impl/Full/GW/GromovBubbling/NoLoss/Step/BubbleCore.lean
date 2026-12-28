import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

/-!
# Core Patch-Transfer and Node-Chart Lemmas for the Bubbling Step

Provides the shared geometric glue for `Bubble.lean`:
1. `fibreTransfer`: the canonical fibre bijection `P'.F.fibre b' → P.F.fibre b` induced by
   isomorphisms `e' : P'.obj b' ≅ L'.curve` and `e : P.obj b ≅ L.curve` on the same domain.
2. `eventually_maps_into_source_open`: near `y'_0` over `p` with `π p = q₀`, `fibreTransfer`
   eventually maps into any open neighborhood `W` of `y0`.
3. `transfer_chart_to_source`: transfers a holomorphic injective chart `Φ' : D' → P'.T` to
   an injective holomorphic map `f : D' → D ⊆ ℂ` with exact energy equality and omitted-mark
   preservation.
4. `concentration_le_of_open_bound`: bounds `S''.concentration p` from an eventual upper bound
   on `P'.total '' O'` along any subsequence `φ'`.
5. `node_chart_setup`: extracts a uniform polydisc of radius `R₀` from `nodeNormalForm` with
   the smoothing annulus (`t ≠ 0`) and persistent two-branch (`t = 0`) decompositions.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X} {J : TameJ M}
  {β : H₂ X} {g n : ℕ}

/-! ### Section 1: Fibre transfer between rigid patches -/
/-- Canonical fibre transfer from `P'.F.fibre b'` to `P.T` (landing in `P.F.fibre b`), induced
by curve isomorphisms `e' : (P'.obj b').val ≅ L'.curve.val` and `e : (P.obj b).val ≅ L.curve.val`
for two extra-markings `L', L` of the same stable map `a₀`. -/
def fibreTransfer {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') : P.T :=
  (P.realise b (e.symm.hom (e'.hom ((P'.realise b').symm ⟨y', hy'⟩)))).val

lemma fibreTransfer_proj {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    P.F.proj (fibreTransfer e e' y' hy') = b :=
  (P.realise b _).property

lemma fibreTransfer_injective {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    {y₁ y₂ : P'.T} (hy₁ : P'.F.proj y₁ = b') (hy₂ : P'.F.proj y₂ = b')
    (heq : fibreTransfer e e' y₁ hy₁ = fibreTransfer e e' y₂ hy₂) :
    y₁ = y₂ := by
  have h1 := (P.realise b).injective (Subtype.ext heq)
  have h2 := e.symm.hom.injective h1
  have h3 := e'.hom.injective h2
  have h4 := (P'.realise b').symm.injective h3
  exact congrArg Subtype.val h4

lemma fibreTransfer_total {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    (π : PointedClasses g (n + ℓ') → PointedClasses g (n + ℓ))
    (hπ : ∀ x : a₀.domain.curve.C, π (intoUniversal L'.curve x) = intoUniversal L.curve x)
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    P.total (fibreTransfer e e' y' hy') = π (P'.total y') := by
  set x : a₀.domain.curve.C := e'.hom ((P'.realise b').symm ⟨y', hy'⟩)
  have hP'_tot : P'.total y' = intoUniversal L'.curve x := by
    rw [total_eq P' y' b' hy']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ')))
      (a := ⟨P'.obj b', (P'.realise b').symm ⟨y', hy'⟩⟩) (b := ⟨L'.curve, x⟩)
      ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩
  have hP_tot : P.total (fibreTransfer e e' y' hy') = intoUniversal L.curve x := by
    unfold fibreTransfer
    rw [total_realise]
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ)))
      (a := ⟨P.obj b, e.symm.hom x⟩) (b := ⟨L.curve, x⟩)
      ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply x⟩
  rw [hP_tot, hP'_tot, hπ x]

lemma fibreTransfer_mark {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    (i : Fin (n + ℓ')) (hproj : P'.F.proj (P'.F.mark i b') = b') :
    fibreTransfer e e' (P'.F.mark i b') hproj =
      (P.realise b (e.symm.hom (L'.curve.val.mark i))).val := by
  unfold fibreTransfer
  have h1 : (P'.realise b').symm ⟨P'.F.mark i b', hproj⟩ = (P'.obj b').val.mark i := by
    apply (P'.realise b').injective
    rw [(P'.realise b').apply_symm_apply]
    exact Subtype.ext (P'.mark b' i).symm
  rw [h1, e'.hom_mark i]

/-- `fibreTransfer` preserves `NodalSmooth`: a point in `P'.F.fibre b'` lies in `NodalSmooth P'`
if and only if its image under `fibreTransfer` lies in `NodalSmooth P`. -/
lemma fibreTransfer_mem_nodalSmooth_iff {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    fibreTransfer e e' y' hy' ∈ NodalSmooth P ↔ y' ∈ NodalSmooth P' := by
  -- Both sides are equivalent to `e'.hom ((P'.realise b').symm ⟨y', hy'⟩)` having a unique preimage under `ν`.
  have hchar : ∀ {m : ℕ} (Q : CurvePatch g m) (c : Q.B) (z : Q.T) (hz : Q.F.proj z = c),
      z ∈ NodalSmooth Q ↔
        ∀ u v : (Q.obj c).val.curve.N,
          (Q.obj c).val.curve.ν u = (Q.realise c).symm ⟨z, hz⟩ →
          (Q.obj c).val.curve.ν v = (Q.realise c).symm ⟨z, hz⟩ → u = v := by
    intro m Q c z hz
    constructor
    · intro hsm u v hu hv
      have hu' : (Q.geom.norm c).ν (Q.norm c u) = ⟨z, hz⟩ := by
        rw [← Q.descent, hu, (Q.realise c).apply_symm_apply]
      have hv' : (Q.geom.norm c).ν (Q.norm c v) = ⟨z, hz⟩ := by
        rw [← Q.descent, hv, (Q.realise c).apply_symm_apply]
      have hsm' : ((Q.geom.norm c).ν (Q.norm c u)).val ∈ NodalSmooth Q := by
        rw [hu']; exact hsm
      exact (Q.norm c).injective ((Q.geom.norm c).unique_lift _ _ hsm' (hu'.trans hv'.symm))
    · intro huniq
      by_contra hnot
      obtain ⟨z₁, z₂, hne, hiff⟩ := (Q.geom.norm c).two_lifts ⟨z, hz⟩ hnot
      have h1 : (Q.obj c).val.curve.ν ((Q.norm c).symm z₁) = (Q.realise c).symm ⟨z, hz⟩ := by
        apply (Q.realise c).injective
        rw [Q.descent, (Q.norm c).apply_symm_apply, (hiff z₁).mpr (Or.inl rfl), (Q.realise c).apply_symm_apply]
      have h2 : (Q.obj c).val.curve.ν ((Q.norm c).symm z₂) = (Q.realise c).symm ⟨z, hz⟩ := by
        apply (Q.realise c).injective
        rw [Q.descent, (Q.norm c).apply_symm_apply, (hiff z₂).mpr (Or.inr rfl), (Q.realise c).apply_symm_apply]
      exact hne ((Q.norm c).symm.injective (huniq _ _ h1 h2))
  rw [hchar P b (fibreTransfer e e' y' hy') (fibreTransfer_proj e e' y' hy'),
      hchar P' b' y' hy']
  unfold fibreTransfer
  rw [(P.realise b).symm_apply_apply]
  constructor
  · intro h u v hu hv
    have hu' : (P.obj b).val.curve.ν (e.symm.lift (e'.lift u)) =
        e.symm.hom (e'.hom ((P'.realise b').symm ⟨y', hy'⟩)) := by
      rw [← e.symm.hom_ν]; erw [← e'.hom_ν]; rw [hu]
    have hv' : (P.obj b).val.curve.ν (e.symm.lift (e'.lift v)) =
        e.symm.hom (e'.hom ((P'.realise b').symm ⟨y', hy'⟩)) := by
      rw [← e.symm.hom_ν]; erw [← e'.hom_ν]; rw [hv]
    exact e'.lift.injective (e.symm.lift.injective (h _ _ hu' hv'))
  · intro h u v hu hv
    have hu' : (P'.obj b').val.curve.ν (e'.symm.lift (e.lift u)) =
        (P'.realise b').symm ⟨y', hy'⟩ := by
      rw [← e'.symm.hom_ν]; erw [← e.hom_ν]; rw [hu]
      exact (congrArg e'.symm.hom (e.hom.apply_symm_apply _)).trans (e'.hom.symm_apply_apply _)
    have hv' : (P'.obj b').val.curve.ν (e'.symm.lift (e.lift v)) =
        (P'.realise b').symm ⟨y', hy'⟩ := by
      rw [← e'.symm.hom_ν]; erw [← e.hom_ν]; rw [hv]
      exact (congrArg e'.symm.hom (e.hom.apply_symm_apply _)).trans (e'.hom.symm_apply_apply _)
    exact e.lift.injective (e'.symm.lift.injective (h _ _ hu' hv'))

/-! ### Section 2: Eventual containment in any source open neighborhood -/
/-- Near `y'_0` over `p` with `π p = q₀`, `fibreTransfer` eventually maps a neighborhood `O'` of
`y'_0` into any given open neighborhood `W` of `y0`. -/
theorem eventually_maps_into_source_open
    {ℓ ℓ' : ℕ} {a : ℕ → StableMap J β g n}
    {idx : ℕ → ℕ}
    {L : ∀ k, ExtraMarks (a (idx k)) ℓ}
    {L' : ∀ k, ExtraMarks (a (idx k)) ℓ'}
    {P : CurvePatch g (n + ℓ)} {P' : CurvePatch g (n + ℓ')}
    (hP_top : letI := D.curves.curves g (n + ℓ); letI := D.curves.points g (n + ℓ);
      Continuous P.base ∧ IsOpenMap P.base ∧ Continuous P.total ∧ IsOpenMap P.total ∧
      (∀ z₁ z₂, P.base z₁ = P.base z₂ ↔ ∃ γ : P.G, γ • z₁ = z₂) ∧
      (∀ y₁ y₂, P.total y₁ = P.total y₂ ↔ ∃ γ : P.G, γ • y₁ = y₂))
    (hP'_top : letI := D.curves.curves g (n + ℓ'); letI := D.curves.points g (n + ℓ');
      Continuous P'.base ∧ IsOpenMap P'.base ∧ Continuous P'.total ∧ IsOpenMap P'.total ∧
      (∀ z₁ z₂, P'.base z₁ = P'.base z₂ ↔ ∃ γ : P'.G, γ • z₁ = z₂) ∧
      (∀ y₁ y₂, P'.total y₁ = P'.total y₂ ↔ ∃ γ : P'.G, γ • y₁ = y₂))
    {b0 : P.B} {y0 : P.T} (hy0_fib : P.F.proj y0 = b0)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b0))
    {b' : ℕ → P'.B} {y'_0 : P'.T}
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (L k).curve.val)
    (e' : ∀ k, MarkedCurve.Iso (P'.obj (b' k)).val (L' k).curve.val)
    (π : PointedClasses g (n + ℓ') → PointedClasses g (n + ℓ))
    (hπ_cont : letI := D.curves.points g (n + ℓ'); letI := D.curves.points g (n + ℓ);
      Continuous π)
    (hπ_eq : ∀ k (x : (a (idx k)).domain.curve.C),
      π (intoUniversal (L' k).curve x) = intoUniversal (L k).curve x)
    (hπ_p : π (P'.total y'_0) = P.total y0)
    {W : Set P.T} (hW : IsOpen W) (hy0W : y0 ∈ W) :
    ∃ (O' : Set P'.T) (N : ℕ), IsOpen O' ∧ y'_0 ∈ O' ∧
      ∀ k ≥ N, ∀ y' ∈ O', ∀ hy' : P'.F.proj y' = b' k,
        fibreTransfer (e k) (e' k) y' hy' ∈ W := by
  letI := D.curves.curves g (n + ℓ)
  letI := D.curves.points g (n + ℓ)
  letI := D.curves.curves g (n + ℓ')
  letI := D.curves.points g (n + ℓ')
  obtain ⟨δ_q, B_W, hδq, hBW_open, hb0_mem, hsub⟩ :=
    total_preimage_subset_of_rigid P hP_top.2.2.1 hP_top.2.2.2.2.2 hy0_fib hstab0 hW hy0W
  let U_q : Set (PointedClasses g (n + ℓ)) := Metric.ball (P.total y0) δ_q
  have hUq_open : IsOpen U_q := Metric.isOpen_ball
  have hq0_mem : P.total y0 ∈ U_q := Metric.mem_ball_self hδq
  let O' : Set P'.T := P'.total ⁻¹' (π ⁻¹' U_q)
  have hO'_open : IsOpen O' := (hUq_open.preimage hπ_cont).preimage hP'_top.2.2.1
  have hy'_mem : y'_0 ∈ O' := by
    show π (P'.total y'_0) ∈ U_q
    rw [hπ_p]
    exact hq0_mem
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb (hBW_open.mem_nhds hb0_mem))
  refine ⟨O', N, hO'_open, hy'_mem, fun k hk y' hy'O' hy' => ?_⟩
  have hproj : P.F.proj (fibreTransfer (e k) (e' k) y' hy') ∈ B_W := by
    rw [fibreTransfer_proj]
    exact hN k hk
  have htot : dist (P.total (fibreTransfer (e k) (e' k) y' hy')) (P.total y0) < δ_q := by
    rw [fibreTransfer_total (e k) (e' k) π (hπ_eq k) y' hy']
    exact hy'O'
  exact hsub _ hproj htot

/-! ### Section 3: Holomorphic chart transfer and energy equality -/
/-- Transfer an injective holomorphic chart `Φ' : D' → P'.T` into a source chart `(Ψ, τ)` on `P`:
produces an injective holomorphic map `f : D' → D ⊆ ℂ` with `Ψ (f w) = fibreTransfer (Φ' w)`,
preserving omitted marks and identifying `surfaceEnergy` with `localEnergyMeasure`. -/
theorem transfer_chart_to_source
    {ℓ ℓ' : ℕ} {a₀ : StableMap J β g n}
    {L : ExtraMarks a₀ ℓ} {L' : ExtraMarks a₀ ℓ'}
    {P : CurvePatch g (n + ℓ)} (hP : CurvePatchHolomorphic P)
    {P' : CurvePatch g (n + ℓ')} (hP' : CurvePatchHolomorphic P')
    {b : P.B} (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    {b' : P'.B} (hstab' : ∀ γ : P'.G, γ • b' = b' → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.curve.val)
    {D_src : Set ℂ} (hD_src : IsOpen D_src)
    {W : Set P.T} {τ : P.T → ℂ}
    (hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + ℓ)) 𝓘(ℂ, ℂ) ω τ W)
    {Ψ : ℂ → P.T}
    (hΨ_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω Ψ D_src)
    (hΨ_inj : Set.InjOn Ψ D_src)
    (hΨ_prop : ∀ z ∈ D_src, P.F.proj (Ψ z) = b ∧ Ψ z ∈ NodalSmooth P ∧ Ψ z ∈ W ∧ τ (Ψ z) = z)
    {D' : Set ℂ} (hD' : IsOpen D')
    {Φ' : ℂ → P'.T}
    (hΦ'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ')) ω Φ' D')
    (hΦ'_inj : Set.InjOn Φ' D')
    (hΦ'_prop : ∀ w ∈ D', P'.F.proj (Φ' w) = b' ∧ Φ' w ∈ NodalSmooth P')
    (hmaps : ∀ w (hw : w ∈ D'),
      fibreTransfer e e' (Φ' w) (hΦ'_prop w hw).1 ∈ Ψ '' D_src)
    {v : ℂ → X}
    (hv : ∀ z ∈ D_src, ∀ h : P.F.proj (Ψ z) = b,
      v z = a₀.u (e.hom ((P.realise b).symm ⟨Ψ z, h⟩))) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f D' ∧
      Set.InjOn f D' ∧
      f '' D' ⊆ D_src ∧
      (∀ w (hw : w ∈ D'), Ψ (f w) = fibreTransfer e e' (Φ' w) (hΦ'_prop w hw).1) ∧
      (∀ (i : Fin (n + ℓ')) (z_m : ℂ), z_m ∈ D_src →
        P'.F.mark i b' ∉ Φ' '' D' →
        (P.realise b (e.symm.hom (L'.curve.val.mark i))).val = Ψ z_m →
        z_m ∉ f '' D') ∧
      (∀ (U' : Set ℂ), IsOpen U' → U' ⊆ D' →
        surfaceEnergy J a₀.domain.curve.surface (a₀.u ∘ a₀.domain.curve.ν)
          {u | ∃ w ∈ U', intoUniversal L'.curve (a₀.domain.curve.ν u) = P'.total (Φ' w)} =
        localEnergyMeasure (J := J) v D_src (f '' U')) := by
  classical
  obtain ⟨σ', hσ'_hol, hσ'_inj, hσ'_ν⟩ :=
    exists_lift P' hP' b' Φ' D' hD' hΦ'_hol hΦ'_inj hΦ'_prop
  -- Holomorphic map `g_tot : ℂ → P.T` agreeing with `fibreTransfer e e' (Φ' w) _` on `D'`.
  let γ : (P'.geom.norm b').surface.carrier → (P.geom.norm b).surface.carrier :=
    fun u => P.norm b (e.symm.lift (e'.lift ((P'.norm b').symm u)))
  have hγ_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ :=
    (P.norm b).contMDiff.comp
      (e.symm.lift.contMDiff.comp (e'.lift.contMDiff.comp (P'.norm b').symm.contMDiff))
  let g_tot : ℂ → P.T := fun w => ((P.geom.norm b).ν (γ (σ' w))).val
  have hg_eq : ∀ w (hw : w ∈ D'), g_tot w = fibreTransfer e e' (Φ' w) (hΦ'_prop w hw).1 := by
    intro w hw
    have h1 : P'.realise b' ((P'.obj b').val.curve.ν ((P'.norm b').symm (σ' w))) =
        ⟨Φ' w, (hΦ'_prop w hw).1⟩ := by
      rw [P'.descent, (P'.norm b').apply_symm_apply]
      exact Subtype.ext (hσ'_ν w hw)
    have h2 : (P'.obj b').val.curve.ν ((P'.norm b').symm (σ' w)) =
        (P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hw).1⟩ := by
      rw [← h1, (P'.realise b').symm_apply_apply]
    have h3 : ((P.geom.norm b).ν (γ (σ' w))).val =
        (P.realise b ((P.obj b).val.curve.ν (e.symm.lift (e'.lift ((P'.norm b').symm (σ' w)))))).val := by
      change ((P.geom.norm b).ν (P.norm b _)).val = _
      rw [← P.descent]
    rw [show g_tot w = ((P.geom.norm b).ν (γ (σ' w))).val from rfl, h3, ← e.symm.hom_ν]
    erw [← e'.hom_ν]
    rw [h2]
    rfl
  let f : ℂ → ℂ := fun w => τ (g_tot w)
  have hf_img : ∀ w (hw : w ∈ D'), f w ∈ D_src ∧ Ψ (f w) = fibreTransfer e e' (Φ' w) (hΦ'_prop w hw).1 := by
    intro w hw
    obtain ⟨z, hz, hΨz⟩ := hmaps w hw
    have hfw : f w = z := by
      simp only [f, hg_eq w hw, ← hΨz]
      exact (hΨ_prop z hz).2.2.2
    rw [hfw]
    exact ⟨hz, hΨz⟩
  have hf_sub : f '' D' ⊆ D_src := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hf_img w hw).1
  have hg_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω g_tot D' :=
    (hP b).comp_contMDiffOn (hγ_hol.comp_contMDiffOn hσ'_hol)
  have hg_W : Set.MapsTo g_tot D' W := by
    intro w hw
    rw [hg_eq w hw]
    obtain ⟨z, hz, hΨz⟩ := hmaps w hw
    rw [← hΨz]
    exact (hΨ_prop z hz).2.2.1
  have hf_mdiff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f D' :=
    hτ_hol.comp hg_hol hg_W
  have hf_diff : DifferentiableOn ℂ f D' := by
    intro w hw
    exact ((hf_mdiff w hw).mdifferentiableWithinAt (by decide)).differentiableWithinAt
  have hf_inj : Set.InjOn f D' := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : fibreTransfer e e' (Φ' w₁) (hΦ'_prop w₁ hw₁).1 =
        fibreTransfer e e' (Φ' w₂) (hΦ'_prop w₂ hw₂).1 := by
      rw [← (hf_img w₁ hw₁).2, ← (hf_img w₂ hw₂).2, heq]
    exact hΦ'_inj hw₁ hw₂ (fibreTransfer_injective e e' _ _ h1)
  refine ⟨f, hf_diff, hf_inj, hf_sub, fun w hw => (hf_img w hw).2, ?_, ?_⟩
  · intro i z_m _ homit hmark hmem
    obtain ⟨w, hw, hfw⟩ := hmem
    have hproj_m : P'.F.proj (P'.F.mark i b') = b' := by
      rw [← P'.mark b' i]
      exact (P'.realise b' _).property
    have h1 : fibreTransfer e e' (Φ' w) (hΦ'_prop w hw).1 =
        fibreTransfer e e' (P'.F.mark i b') hproj_m := by
      rw [← (hf_img w hw).2, hfw, ← hmark, fibreTransfer_mark e e' i hproj_m]
    have h2 : Φ' w = P'.F.mark i b' := fibreTransfer_injective e e' _ _ h1
    exact homit ⟨w, hw, h2⟩
  · intro U' hU' hU'sub
    have hfU'_open : IsOpen (f '' U') :=
      isOpen_image_of_differentiableOn_injOn hU' (hf_diff.mono hU'sub) (hf_inj.mono hU'sub)
    have hfU'_sub : f '' U' ⊆ D_src := (Set.image_mono hU'sub).trans hf_sub
    rw [localEnergyMeasure_apply v hD_src.measurableSet, Set.inter_eq_left.mpr hfU'_sub]
    have hdeq := disc_energy_eq (J := J) L P hP b hstab e Ψ (f '' U') hfU'_open
      (hΨ_hol.mono hfU'_sub) (hΨ_inj.mono hfU'_sub)
      (fun z hz => ⟨(hΨ_prop z (hfU'_sub hz)).1, (hΨ_prop z (hfU'_sub hz)).2.1⟩)
      v (fun z hz h => hv z (hfU'_sub hz) h)
    rw [hdeq.2]
    congr 1
    ext u
    constructor
    · rintro ⟨w, hw, huw⟩
      have hwD' : w ∈ D' := hU'sub hw
      refine ⟨f w, ⟨w, hw, rfl⟩, ?_⟩
      have htot' : P'.total (Φ' w) =
          intoUniversal L'.curve (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)) := by
        rw [total_eq P' (Φ' w) b' (hΦ'_prop w hwD').1]
        exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ')))
          (a := ⟨P'.obj b', (P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩⟩)
          (b := ⟨L'.curve, e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)⟩)
          ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩
      have hC_eq : a₀.domain.curve.ν u = e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩) :=
        intoUniversal_injective_of_trivial_stab L' P' b' hstab' e' (huw.trans htot')
      rw [hC_eq, (hf_img w hwD').2]
      unfold fibreTransfer
      rw [total_realise]
      exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ)))
        (a := ⟨P.obj b, e.symm.hom (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩))⟩)
        (b := ⟨L.curve, e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)⟩)
        ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply _⟩).symm
    · rintro ⟨z, ⟨w, hw, rfl⟩, huw⟩
      have hwD' : w ∈ D' := hU'sub hw
      refine ⟨w, hw, ?_⟩
      have htot : P.total (Ψ (f w)) =
          intoUniversal L.curve (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)) := by
        rw [(hf_img w hwD').2]
        unfold fibreTransfer
        rw [total_realise]
        exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ)))
          (a := ⟨P.obj b, e.symm.hom (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩))⟩)
          (b := ⟨L.curve, e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)⟩)
          ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply _⟩
      have hC_eq : a₀.domain.curve.ν u = e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩) :=
        intoUniversal_injective_of_trivial_stab L P b hstab e (huw.trans htot)
      rw [hC_eq, total_eq P' (Φ' w) b' (hΦ'_prop w hwD').1]
      exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ')))
        (a := ⟨P'.obj b', (P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩⟩)
        (b := ⟨L'.curve, e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)⟩)
        ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩).symm

/-! ### Section 4: Concentration upper bound from an open neighborhood in a patch -/
/-- If `O' ⊆ P'.T` is an open neighborhood of `y'_0` with `P'.total y'_0 = p` and the energy over
`P'.total '' O'` is eventually `≤ C` along a subsequence `φ'`, then `S''.concentration p ≤ C`. -/
lemma concentration_le_of_open_bound
    {a : ℕ → StableMap J β g n}
    (S'' : Bubbling.Marked D a)
    {P' : CurvePatch g (n + S''.ℓ)}
    (hto' : letI := D.curves.points g (n + S''.ℓ); IsOpenMap P'.total)
    {y'_0 : P'.T} {p : PointedClasses g (n + S''.ℓ)} (hy'_tot : P'.total y'_0 = p)
    {O' : Set P'.T} (hO'_open : IsOpen O') (hy'_mem : y'_0 ∈ O')
    {φ' : ℕ → ℕ} (hφ' : StrictMono φ')
    {C : ℝ≥0∞}
    (hbound : ∀ᶠ k in atTop,
      surfaceEnergy J (a (S''.idx (φ' k))).domain.curve.surface
        ((a (S''.idx (φ' k))).u ∘ (a (S''.idx (φ' k))).domain.curve.ν)
        {w | intoUniversal (S''.L (φ' k)).curve ((a (S''.idx (φ' k))).domain.curve.ν w) ∈
          P'.total '' O'} ≤ C) :
    S''.concentration p ≤ C := by
  letI : MetricSpace (PointedClasses g (n + S''.ℓ)) := D.curves.points g (n + S''.ℓ)
  have hU_open : IsOpen (P'.total '' O') := hto' O' hO'_open
  have hp_mem : p ∈ P'.total '' O' := ⟨y'_0, hy'_mem, hy'_tot⟩
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open p hp_mem
  have hle_base : S''.concentration p ≤
      liminf (fun k => surfaceEnergy J (a (S''.idx k)).domain.curve.surface
        ((a (S''.idx k)).u ∘ (a (S''.idx k)).domain.curve.ν)
        {w | dist (intoUniversal (S''.L k).curve ((a (S''.idx k)).domain.curve.ν w)) p < δ})
        atTop := iInf₂_le δ hδ
  refine hle_base.trans ?_
  refine liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_atTop]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  intro M
  let k := max M N
  refine ⟨φ' k, le_trans (le_max_left M N) (hφ'.id_le k), ?_⟩
  exact (surfaceEnergy_mono J _ _ fun w hw => hball_sub hw).trans (hN k (le_max_right M N))

/-! ### Section 5: Uniform node-chart polydisc setup -/
/-- Polydisc wrapper around `nodeNormalForm` at a nodal point `c ∉ NodalSmooth P`. -/
theorem node_chart_setup {m : ℕ} (hg : stableRange g m) (P : CurvePatch g m)
    (hP : CurvePatchHolomorphic P) (c : P.T) (hc : c ∉ NodalSmooth P) :
    ∃ (md : ℕ) (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
      (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ))) (R₀ : ℝ),
      0 < R₀ ∧ c ∈ A.source ∧ A c = 0 ∧ Set.MapsTo P.F.proj A.source B.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A A.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel g m) ω A.symm A.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B B.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel g m) ω B.symm B.target ∧
      (∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2)) ∧
      (∀ v : ℂ × ℂ × (Fin md → ℂ), ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → ‖v.2.2‖ < R₀ → v ∈ A.target) ∧
      (∀ t : ℂ, ∀ s : Fin md → ℂ, ‖t‖ < R₀ * R₀ → ‖s‖ < R₀ → (t, s) ∈ B.target) := by
  obtain ⟨md, A, B, hcA, hAc, hmaps, hA, hAs, hB, hBs, hid⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g m hg (P.toData hP) c hc
  have h0A : (0 : ℂ × ℂ × (Fin md → ℂ)) ∈ A.target := by
    have := A.map_source hcA; rwa [hAc] at this
  have h0B : (0 : ℂ × (Fin md → ℂ)) ∈ B.target := by
    have h1 := B.map_source (hmaps hcA)
    rw [hid c hcA, hAc] at h1
    simpa using h1
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp A.open_target 0 h0A
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.mp B.open_target 0 h0B
  let R₀ : ℝ := min 1 (min rA rB / 2)
  have hR₀ : 0 < R₀ := lt_min zero_lt_one (div_pos (lt_min hrA hrB) two_pos)
  refine ⟨md, A, B, R₀, hR₀, hcA, hAc, hmaps, hA, hAs, hB, hBs, hid, ?_, ?_⟩
  · intro v hv1 hv2 hv3
    apply hballA
    rw [Metric.mem_ball, dist_zero_right]
    have hRle : R₀ ≤ rA / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    have h1 : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by
      simp [Prod.norm_def]
    rw [h1]
    exact max_lt (hv1.trans_le (by linarith)) (max_lt (hv2.trans_le (by linarith)) (hv3.trans_le (by linarith)))
  · intro t s ht hs
    apply hballB
    rw [Metric.mem_ball, dist_zero_right]
    have hR1 : R₀ ≤ 1 := min_le_left _ _
    have hRle : R₀ ≤ rB / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    have h1 : ‖(t, s)‖ = max ‖t‖ ‖s‖ := rfl
    rw [h1]
    have ht' : ‖t‖ < R₀ := ht.trans_le (by nlinarith)
    exact max_lt (ht'.trans_le (by linarith)) (hs.trans_le (by linarith))

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore
end
