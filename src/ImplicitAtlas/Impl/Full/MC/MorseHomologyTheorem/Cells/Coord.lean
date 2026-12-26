import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Chart

/-!
# The coordinate chart `(G, H)` at a critical point
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

/-- The model space of the coordinates. -/
abbrev Model (k l : ℕ) : Type := (Fin k → ℝ) × (Fin l → ℝ)

/-- Coordinates at `p` whose first component cuts out the ascending set and whose second component
cuts out the descending set. -/
structure CritChart (F : GradientFlow J f) (p : X) (k l : ℕ) where
  e : PartialHomeomorph X (Model k l)
  mem : p ∈ e.source
  zero : e p = 0
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model k l) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, Model k l) 𝓘(ℝ, E) ∞ e.symm e.target
  unst : ∀ y ∈ e.source, (y ∈ unstable F p ↔ (e y).1 = 0)
  st : ∀ y ∈ e.source, (y ∈ stable F p ↔ (e y).2 = 0)

theorem mfderiv_chart_eq [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Φ : X → V) (p : X) (hΦ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) Φ p) :
    dmap (E := E) Φ p = fderiv ℝ (Φ ∘ (chartAt E p).symm) (chartAt E p p) := by
  unfold dmap
  rw [hΦ.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

/-- Inverse function theorem on the manifold. -/
theorem local_coords [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (Φ : X → V) (N : Set X)
    (hN : IsOpen N) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ N) (p : X) (hp : p ∈ N)
    (L : E ≃L[ℝ] V) (hL : (L : E →L[ℝ] V) = dmap (E := E) Φ p) :
    ∃ e : PartialHomeomorph X V, p ∈ e.source ∧ e.source ⊆ N ∧ (∀ y ∈ e.source, e y = Φ y) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ e.symm e.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set χ := chartAt E p with hχ
  set y0 := χ p with hy0def
  set g : E → V := Φ ∘ χ.symm with hg
  set U : Set E := χ.target ∩ χ.symm ⁻¹' N with hU
  have hUo : IsOpen U := χ.continuousOn_symm.isOpen_inter_preimage χ.open_target hN
  have hy0 : y0 ∈ U := by
    refine ⟨mem_chart_target E p, ?_⟩
    show χ.symm (χ p) ∈ N
    rw [χ.left_inv (mem_chart_source E p)]
    exact hp
  have hgU : ContDiffOn ℝ ∞ g U := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine hΦ.comp ((contMDiffOn_chart_symm (x := p)).mono Set.inter_subset_left) ?_
    exact fun z hz => hz.2
  have hgd : fderiv ℝ g y0 = (L : E →L[ℝ] V) := by
    rw [hL, mfderiv_chart_eq Φ p ((hΦ.contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt hd1)]
  have hcd : ContDiffAt ℝ ∞ g y0 := hgU.contDiffAt (hUo.mem_nhds hy0)
  have hfd : HasFDerivAt g (L : E →L[ℝ] V) y0 := by
    rw [← hgd]
    exact (hcd.differentiableAt hd1).hasFDerivAt
  set e0 := hcd.toPartialHomeomorph g hfd hd1 with he0
  have he0c : (e0 : E → V) = g := hcd.toPartialHomeomorph_coe hfd hd1
  set O : Set E := U ∩ fderiv ℝ g ⁻¹' Set.range ((↑) : (E ≃L[ℝ] V) → E →L[ℝ] V) with hOdef
  have hO : IsOpen O :=
    (hgU.continuousOn_fderiv_of_isOpen hUo hd1).isOpen_inter_preimage hUo ContinuousLinearEquiv.isOpen
  have hy0O : y0 ∈ O := ⟨hy0, L, hgd.symm⟩
  set e1 := e0.restrOpen O hO with he1
  have he1c : (e1 : E → V) = g := by rw [he1]; exact he0c
  set e := χ.trans e1 with he
  have hsrc : ∀ y ∈ e.source, y ∈ χ.source ∧ χ y ∈ O := by
    intro y hy
    rw [he, PartialHomeomorph.trans_source] at hy
    exact ⟨hy.1, hy.2.2⟩
  have hsrcN : e.source ⊆ N := by
    intro y hy
    obtain ⟨h1, h2⟩ := hsrc y hy
    have := h2.1.2
    rwa [Set.mem_preimage, χ.left_inv h1] at this
  have hval : ∀ y ∈ e.source, e y = Φ y := by
    intro y hy
    obtain ⟨h1, -⟩ := hsrc y hy
    show e1 (χ y) = Φ y
    rw [he1c]
    show Φ (χ.symm (χ y)) = Φ y
    rw [χ.left_inv h1]
  refine ⟨e, ?_, hsrcN, hval, (hΦ.mono hsrcN).congr hval, ?_⟩
  · rw [he, PartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E p, hcd.mem_toPartialHomeomorph_source hfd hd1, hy0O⟩
  · have h1 : ContDiffOn ℝ ∞ e1.symm e1.target := by
      intro z hz
      have hzs : e1.symm z ∈ e1.source := e1.map_target hz
      have hzO : e1.symm z ∈ O := hzs.2
      obtain ⟨L', hL'⟩ := hzO.2
      have hcz : ContDiffAt ℝ ∞ g (e1.symm z) := hgU.contDiffAt (hUo.mem_nhds hzO.1)
      refine (PartialHomeomorph.contDiffAt_symm e1 (n := ∞) (f₀' := L') hz ?_ ?_).contDiffWithinAt
      · rw [he1c, hL']
        exact (hcz.differentiableAt hd1).hasFDerivAt
      · rw [he1c]
        exact hcz
    have htgt : e.target ⊆ e1.target ∩ e1.symm ⁻¹' χ.target := by
      rw [he, PartialHomeomorph.trans_target]
    have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (χ.symm ∘ e1.symm) e.target :=
      (contMDiffOn_chart_symm (x := p)).comp
        (h1.contMDiffOn.mono fun z hz => (htgt hz).1) fun z hz => (htgt hz).2
    exact h2.congr fun z _ => rfl

theorem exists_coord (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) (k l : ℕ)
    (hk : morseIndex E f p = k) (hkl : k + l = Module.finrank ℝ E) :
    Nonempty (CritChart F p k l) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hB := basics F hMS
  have hf : IsMorse E f := hMS.1
  -- the time reversed flow is a gradient flow of `-f`
  obtain ⟨R, hR⟩ : ∃ R : GradientFlow J (fun x => -f x), R.act = fun t x => F.act (-t) x := by
    refine ⟨{ act := fun t x => F.act (-t) x
              initial := fun x => by
                show F.act (-0) x = x
                rw [neg_zero]
                exact F.initial x
              compose := fun s t x => by
                show F.act (-(s + t)) x = F.act (-s) (F.act (-t) x)
                rw [neg_add]
                exact F.compose _ _ _
              smooth := ?_
              solves := ?_ }, rfl⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun z : ℝ × X => (-z.1, z.2)) := (contMDiff_fst.neg).prod_mk contMDiff_snd
      exact F.smooth.comp h1
    · intro x
      have h1 : descentLine J f (fun s => F.act (-s) x) := by
        refine (hB.hdesc _).mpr ?_
        have e : (fun t => F.act (- -t) x) = fun t => F.act t x := by
          funext t
          rw [neg_neg]
        rw [e]
        exact F.solves x
      intro s
      refine ⟨(h1 s).1, (h1 s).2.trans ?_⟩
      exact (ImplicitAtlas.Impl.Full.MC.StableManifold.gradient_neg (J := J) (f := f) _).symm
  have hcrit : p ∈ criticalLocus E (fun x => -f x) := by
    show fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) (chartAt E p p) = 0
    rw [fderiv_neg]
    have h1 : fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) = 0 := hp
    rw [h1, neg_zero]
  have hhess : hessian E (fun x => -f x) p = -hessian E f p := by
    unfold hessian
    have e : fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) =
        fun y => -fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) y := by
      funext y
      rw [fderiv_neg]
    rw [e]
    exact fderiv_neg
  have hf' : IsMorse E (fun x => -f x) := by
    refine ⟨hf.1.neg, fun q hq => ?_⟩
    have hq' : q ∈ criticalLocus E f := by
      have h1 : fderiv ℝ (fun v : E => -f ((chartAt E q).symm v)) (chartAt E q q) = 0 := hq
      rw [fderiv_neg, neg_eq_zero] at h1
      exact h1
    have h2 : hessian E (fun x => -f x) q = -hessian E f q := by
      unfold hessian
      have e : fderiv ℝ (fun v : E => -f ((chartAt E q).symm v)) =
          fun y => -fderiv ℝ (fun v : E => f ((chartAt E q).symm v)) y := by
        funext y
        rw [fderiv_neg]
      rw [e]
      exact fderiv_neg
    rw [h2]
    intro v w h
    exact hf.2 q hq' (neg_injective h)
  have hst : stable R p = unstable F p := by
    ext x
    show Tendsto (fun t => R.act t x) atTop (𝓝 p) ↔ Tendsto (fun t => F.act t x) atBot (𝓝 p)
    rw [hR]
    exact ImplicitAtlas.Impl.Full.MC.StableManifold.tendsto_reverse (fun t => F.act t x) _
  have hlt : leafT R atTop p = leafT F atBot p := by
    have hdec : decaying R atTop p = decaying F atBot p := by
      ext v
      unfold decaying
      rw [hR]
      exact ImplicitAtlas.Impl.Full.MC.StableManifold.tendsto_reverse
        (fun t => metric J (F.act t p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) p v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) p v)) _
    show Submodule.span ℝ (decaying R atTop p) = Submodule.span ℝ (decaying F atBot p)
    rw [hdec]
  -- the two local equations
  have hpu : p ∈ unstable F p := crit_unstable hB hp
  have hps : p ∈ stable F p := crit_stable hB hp
  have hfrb : Module.finrank ℝ (leafT F atBot p) = l := by
    rw [finrank_unstableT hMS hp hpu]
    omega
  have hfrt : Module.finrank ℝ (leafT F atTop p) = k := by
    rw [finrank_stableT hMS hp hps, hk]
  have hidx : morseIndex E (fun x => -f x) p = l := by
    have htan := (ImplicitAtlas.Impl.Full.MC.StableManifold.proved E X M _ hf').2 J R p hcrit
    have h1 := finrank_leaf htan.2.1 (show p ∈ stable R p from hst ▸ hpu)
    rw [hlt, hfrb] at h1
    exact h1.symm
  obtain ⟨m1, hm1, N1, H0, hN1, hpN1, hH, hHz, hHs⟩ :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.local_defining hf p hp F
  obtain ⟨m2, hm2, N2, G0, hN2, hpN2, hG, hGz, hGs⟩ :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.local_defining hf' p hcrit R
  have e1 : l = m1 := by omega
  have e2 : k = m2 := by omega
  subst e1 e2
  have hGz' : ∀ y ∈ N2, (y ∈ unstable F p ↔ G0 y = 0) := fun y hy => by
    rw [← hst]; exact hGz y hy
  set N := N1 ∩ N2 with hNdef
  have hN : IsOpen N := hN1.inter hN2
  have hpN : p ∈ N := ⟨hpN1, hpN2⟩
  set Φ : X → Model k l := fun y => (G0 y, H0 y) with hΦ
  have hΦs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model k l) ∞ Φ N :=
    (hG.mono Set.inter_subset_right).prod_mk_space (hH.mono Set.inter_subset_left)
  have hΦd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model k l) Φ p :=
    (hΦs.contMDiffAt (hN.mem_nhds hpN)).mdifferentiableAt hd1
  have hfst : ∀ v, dmap (E := E) G0 p v = (dmap (E := E) Φ p v).1 := by
    intro v
    have h := mfderiv_comp p
      (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ)).mdifferentiableAt hΦd
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact congrArg (fun T : E →L[ℝ] (Fin k → ℝ) => T v) h
  have hsnd : ∀ v, dmap (E := E) H0 p v = (dmap (E := E) Φ p v).2 := by
    intro v
    have h := mfderiv_comp p
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).mdifferentiableAt hΦd
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact congrArg (fun T : E →L[ℝ] (Fin l → ℝ) => T v) h
  have hkerG := ker_leaf (W := unstable F p) (l := atBot) (d := l) (m := k) hMS
    (by
      have := (tangentSt hMS p hp).2.2.1
      rwa [show Module.finrank ℝ E - morseIndex E f p = l by omega] at this)
    (by omega) G0 N2 hN2 hG (fun y hy h => (hGz' y hy).mp h) hpN2 hpu (hGs p hpN2)
  have hkerH := ker_leaf (W := stable F p) (l := atTop) (d := k) (m := l) hMS
    (by
      have := (tangentSt hMS p hp).2.1
      rwa [hk] at this)
    hkl H0 N1 hN1 hH (fun y hy h => (hHz y hy).mp h) hpN1 hps (hHs p hpN1)
  have htr : leafT F atBot p ⊔ leafT F atTop p = ⊤ := hMS.2 p hp p hp p ⟨hpu, hps⟩
  have hinf : leafT F atBot p ⊓ leafT F atTop p = ⊥ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (leafT F atBot p) (leafT F atTop p)
    rw [htr, _root_.finrank_top, hfrb, hfrt] at h
    have h0 : Module.finrank ℝ ↥(leafT F atBot p ⊓ leafT F atTop p) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  have hinj : Function.Injective (dmap (E := E) Φ p).toLinearMap := by
    refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
    have hv' : dmap (E := E) Φ p v = 0 := hv
    have h1 : v ∈ leafT F atBot p := by
      rw [← hkerG]
      show dmap (E := E) G0 p v = 0
      rw [hfst, hv']
      rfl
    have h2 : v ∈ leafT F atTop p := by
      rw [← hkerH]
      show dmap (E := E) H0 p v = 0
      rw [hsnd, hv']
      rfl
    have : v ∈ leafT F atBot p ⊓ leafT F atTop p := ⟨h1, h2⟩
    rw [hinf] at this
    exact this
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Model k l) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, hkl]
  set Le : E ≃ₗ[ℝ] Model k l :=
    (dmap (E := E) Φ p).toLinearMap.linearEquivOfInjective hinj hdim with hLe
  set L : E ≃L[ℝ] Model k l := Le.toContinuousLinearEquiv with hLdef
  have hL : (L : E →L[ℝ] Model k l) = dmap (E := E) Φ p :=
    ContinuousLinearMap.ext fun v => rfl
  obtain ⟨e, hpe, heN, hev, hes, hess⟩ := local_coords Φ N hN hΦs p hpN L hL
  refine ⟨⟨e, hpe, ?_, hes, hess, fun y hy => ?_, fun y hy => ?_⟩⟩
  · rw [hev p hpe]
    exact Prod.ext ((hGz' p hpN2).mp hpu) ((hHz p hpN1).mp hps)
  · rw [hev y hy]
    exact hGz' y (heN hy).2
  · rw [hev y hy]
    exact hHz y (heN hy).1

/-! ## Derivatives of the coordinates -/

namespace CritChart

variable {p : X} {k l : ℕ} (C : CritChart F p k l)

def d (y : X) : E →L[ℝ] Model k l := dmap (E := E) C.e y

def ds (z : Model k l) : Model k l →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Model k l) 𝓘(ℝ, E) C.e.symm z

theorem mdiff {y : X} (hy : y ∈ C.e.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model k l) C.e y :=
  (C.smooth.contMDiffAt (C.e.open_source.mem_nhds hy)).mdifferentiableAt (by exact_mod_cast le_top)

theorem mdiff_symm {z : Model k l} (hz : z ∈ C.e.target) :
    MDifferentiableAt 𝓘(ℝ, Model k l) 𝓘(ℝ, E) C.e.symm z :=
  (C.smooth_symm.contMDiffAt (C.e.open_target.mem_nhds hz)).mdifferentiableAt
    (by exact_mod_cast le_top)

theorem d_ds {z : Model k l} (hz : z ∈ C.e.target) (w : Model k l) :
    C.d (C.e.symm z) (C.ds z w) = w := by
  have h := mfderiv_comp z (C.mdiff (C.e.map_target hz)) (C.mdiff_symm hz)
  have e : (C.e ∘ C.e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [C.e.open_target.mem_nhds hz] with x hx
    exact C.e.right_inv hx
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun T : Model k l →L[ℝ] Model k l => T w) h).symm

theorem ds_d {y : X} (hy : y ∈ C.e.source) (v : E) : C.ds (C.e y) (C.d y v) = v := by
  have hz : C.e y ∈ C.e.target := C.e.map_source hy
  have hs : MDifferentiableAt 𝓘(ℝ, Model k l) 𝓘(ℝ, E) C.e.symm (C.e y) := C.mdiff_symm hz
  have h := mfderiv_comp y hs (C.mdiff hy)
  have e : (C.e.symm ∘ C.e) =ᶠ[𝓝 y] id := by
    filter_upwards [C.e.open_source.mem_nhds hy] with x hx
    exact C.e.left_inv hx
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun T : E →L[ℝ] E => T v) h).symm

theorem d_surj {y : X} (hy : y ∈ C.e.source) : Function.Surjective (C.d y) := by
  intro w
  have hz : C.e y ∈ C.e.target := C.e.map_source hy
  refine ⟨C.ds (C.e y) w, ?_⟩
  have h := C.d_ds hz w
  rwa [C.e.left_inv hy] at h

theorem dmap_fst {y : X} (hy : y ∈ C.e.source) (v : E) :
    dmap (E := E) (fun x => (C.e x).1) y v = (C.d y v).1 := by
  have h := mfderiv_comp y
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ)).mdifferentiableAt (C.mdiff hy)
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun T : E →L[ℝ] (Fin k → ℝ) => T v) h

theorem dmap_snd {y : X} (hy : y ∈ C.e.source) (v : E) :
    dmap (E := E) (fun x => (C.e x).2) y v = (C.d y v).2 := by
  have h := mfderiv_comp y
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).mdifferentiableAt (C.mdiff hy)
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun T : E →L[ℝ] (Fin l → ℝ) => T v) h

/-- The first component of the coordinates has the ascending leaf tangent as its kernel. -/
theorem ker_fst (hMS : IsMorseSmale F) (hp : p ∈ criticalLocus E f) (hk : morseIndex E f p = k)
    (hkl : k + l = Module.finrank ℝ E) {y : X} (hy : y ∈ C.e.source) (hyu : y ∈ unstable F p)
    (v : E) : (C.d y v).1 = 0 ↔ v ∈ leafT F atBot y := by
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ (fun x => (C.e x).1) C.e.source :=
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ)).contMDiff.comp_contMDiffOn C.smooth
  have hsur : Function.Surjective (dmap (E := E) (fun x => (C.e x).1) y) := by
    intro w
    obtain ⟨u, hu⟩ := C.d_surj hy (w, 0)
    exact ⟨u, by rw [C.dmap_fst hy, hu]⟩
  have h := ker_leaf (W := unstable F p) (l := atBot) (d := l) (m := k) hMS
    (by
      have := (tangentSt hMS p hp).2.2.1
      rwa [show Module.finrank ℝ E - morseIndex E f p = l by omega] at this)
    (by omega) (fun x => (C.e x).1) C.e.source C.e.open_source hs
    (fun x hx h => (C.unst x hx).mp h) hy hyu hsur
  rw [← h, ← C.dmap_fst hy]
  rfl

theorem ker_snd (hMS : IsMorseSmale F) (hp : p ∈ criticalLocus E f) (hk : morseIndex E f p = k)
    (hkl : k + l = Module.finrank ℝ E) {y : X} (hy : y ∈ C.e.source) (hys : y ∈ stable F p)
    (v : E) : (C.d y v).2 = 0 ↔ v ∈ leafT F atTop y := by
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin l → ℝ) ∞ (fun x => (C.e x).2) C.e.source :=
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).contMDiff.comp_contMDiffOn C.smooth
  have hsur : Function.Surjective (dmap (E := E) (fun x => (C.e x).2) y) := by
    intro w
    obtain ⟨u, hu⟩ := C.d_surj hy (0, w)
    exact ⟨u, by rw [C.dmap_snd hy, hu]⟩
  have h := ker_leaf (W := stable F p) (l := atTop) (d := k) (m := l) hMS
    (by
      have := (tangentSt hMS p hp).2.1
      rwa [hk] at this)
    hkl (fun x => (C.e x).2) C.e.source C.e.open_source hs
    (fun x hx h => (C.st x hx).mp h) hy hys hsur
  rw [← h, ← C.dmap_snd hy]
  rfl

theorem zero_mem : (0 : Model k l) ∈ C.e.target := by
  rw [← C.zero]; exact C.e.map_source C.mem

theorem symm_zero : C.e.symm 0 = p := by
  rw [← C.zero]; exact C.e.left_inv C.mem

/-- The second derivative of `f` in coordinates along a linear slice through `0`. -/
theorem hess_slice [IsManifold 𝓘(ℝ, E) ∞ X] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hp : p ∈ criticalLocus E f) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : V →L[ℝ] Model k l) :
    ∃ U : Set V, IsOpen U ∧ (0:V) ∈ U ∧ (∀ a ∈ U, ι a ∈ C.e.target) ∧
      ContDiffOn ℝ 2 (fun a => f (C.e.symm (ι a))) U ∧
      fderiv ℝ (fun a => f (C.e.symm (ι a))) 0 = 0 ∧
      ∀ a b, fderiv ℝ (fderiv ℝ (fun a => f (C.e.symm (ι a)))) 0 a b =
        hessian E f p (C.ds 0 (ι a)) (C.ds 0 (ι b)) := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  set χ := chartAt E p with hχ
  set y0 := χ p with hy0def
  set fc : E → ℝ := fun v => f (χ.symm v) with hfc
  set σ : V → E := fun a => χ (C.e.symm (ι a)) with hσ
  set U : Set V := ι ⁻¹' (C.e.target ∩ C.e.symm ⁻¹' χ.source) with hUdef
  have hUo : IsOpen U :=
    (C.e.continuousOn_symm.isOpen_inter_preimage C.e.open_target χ.open_source).preimage
      ι.continuous
  have h0U : (0:V) ∈ U := by
    show ι 0 ∈ C.e.target ∧ C.e.symm (ι 0) ∈ χ.source
    rw [map_zero]
    refine ⟨C.zero_mem, ?_⟩
    rw [C.symm_zero]
    exact mem_chart_source E p
  have hσ0 : σ 0 = y0 := by
    show χ (C.e.symm (ι 0)) = χ p
    rw [map_zero, C.symm_zero]
  have hsymm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun a => C.e.symm (ι a)) U :=
    C.smooth_symm.comp ι.contMDiff.contMDiffOn fun a ha => ha.1
  have hσs : ContDiffOn ℝ ∞ σ U :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (x := p)).comp hsymm fun a ha => ha.2)
  have hgs : ContDiffOn ℝ ∞ (fun a => f (C.e.symm (ι a))) U :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hsymm)
  have hfcs : ContDiffOn ℝ ∞ fc χ.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_chart_symm (x := p)))
  have hfc0 : fderiv ℝ fc y0 = 0 := hp
  have hy0t : y0 ∈ χ.target := mem_chart_target E p
  have hσt : ∀ a ∈ U, σ a ∈ χ.target := fun a ha => χ.map_source ha.2
  have hfcd : ∀ a ∈ U, DifferentiableAt ℝ fc (σ a) := fun a ha =>
    (hfcs.contDiffAt (χ.open_target.mem_nhds (hσt a ha))).differentiableAt hd1
  have hσd : ∀ a ∈ U, DifferentiableAt ℝ σ a := fun a ha =>
    (hσs.contDiffAt (hUo.mem_nhds ha)).differentiableAt hd1
  have heq : ∀ a ∈ U, (fun a => f (C.e.symm (ι a))) =ᶠ[𝓝 a] fc ∘ σ := by
    intro a ha
    filter_upwards [hUo.mem_nhds ha] with b hb
    show f (C.e.symm (ι b)) = f (χ.symm (χ (C.e.symm (ι b))))
    rw [χ.left_inv hb.2]
  have hfd : ∀ a ∈ U, fderiv ℝ (fun a => f (C.e.symm (ι a))) a =
      (fderiv ℝ fc (σ a)).comp (fderiv ℝ σ a) := by
    intro a ha
    rw [(heq a ha).fderiv_eq]
    exact fderiv_comp a (hfcd a ha) (hσd a ha)
  have hds : ∀ a : V, fderiv ℝ σ 0 a = C.ds 0 (ι a) := by
    intro a
    have h0t : (0 : Model k l) ∈ C.e.target := C.zero_mem
    have h1 : C.ds 0 = fderiv ℝ (χ ∘ C.e.symm) 0 := by
      have hm := C.mdiff_symm h0t
      unfold CritChart.ds
      rw [hm.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      have e : (extChartAt 𝓘(ℝ, Model k l) (0 : Model k l)) 0 = 0 := rfl
      rw [e]
      have e2 : writtenInExtChartAt 𝓘(ℝ, Model k l) 𝓘(ℝ, E) (0 : Model k l) C.e.symm =
          χ ∘ C.e.symm := by
        funext z
        show (extChartAt 𝓘(ℝ, E) (C.e.symm 0)) (C.e.symm z) = χ (C.e.symm z)
        rw [C.symm_zero]
        rfl
      rw [e2]
    have h2' : DifferentiableAt ℝ (χ ∘ C.e.symm) (ι 0) := by
      have hs : ContDiffOn ℝ ∞ (χ ∘ C.e.symm) (C.e.target ∩ C.e.symm ⁻¹' χ.source) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart (x := p)).comp
          (C.smooth_symm.mono Set.inter_subset_left) fun z hz => hz.2)
      exact (hs.contDiffAt ((C.e.continuousOn_symm.isOpen_inter_preimage C.e.open_target
        χ.open_source).mem_nhds h0U)).differentiableAt hd1
    have h3 : fderiv ℝ σ 0 = (fderiv ℝ (χ ∘ C.e.symm) (ι 0)).comp ι := by
      have e : σ = (χ ∘ C.e.symm) ∘ ι := rfl
      rw [e, fderiv_comp 0 h2' ι.differentiableAt, ι.fderiv]
    rw [h3, h1, map_zero]
    rfl
  refine ⟨U, hUo, h0U, fun a ha => ha.1, hgs.of_le h2, ?_, fun a b => ?_⟩
  · rw [hfd 0 h0U, hσ0, hfc0, ContinuousLinearMap.zero_comp]
  · have hev : fderiv ℝ (fun a => f (C.e.symm (ι a))) =ᶠ[𝓝 0]
        fun a => (fderiv ℝ fc (σ a)).comp (fderiv ℝ σ a) := by
      filter_upwards [hUo.mem_nhds h0U] with c hc
      exact hfd c hc
    have hfc2 : DifferentiableAt ℝ (fderiv ℝ fc) (σ 0) :=
      ((hfcs.contDiffAt (χ.open_target.mem_nhds (hσt 0 h0U))).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have hσ2 : DifferentiableAt ℝ (fderiv ℝ σ) 0 :=
      ((hσs.contDiffAt (hUo.mem_nhds h0U)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have hc : HasFDerivAt (fun a => fderiv ℝ fc (σ a))
        ((fderiv ℝ (fderiv ℝ fc) (σ 0)).comp (fderiv ℝ σ 0)) 0 :=
      hfc2.hasFDerivAt.comp 0 (hσd 0 h0U).hasFDerivAt
    have hcd := hc.clm_comp hσ2.hasFDerivAt
    rw [hev.fderiv_eq, hcd.fderiv]
    have hz : fderiv ℝ fc (σ 0) = 0 := by rw [hσ0]; exact hfc0
    have key : ∀ T : E →L[ℝ] ℝ, T = 0 → ∀ (A : V →L[ℝ] V →L[ℝ] E) (a b : V),
        (((ContinuousLinearMap.compL ℝ V E ℝ) T).comp A) a b = 0 := by
      intro T hT A a b
      rw [hT]
      simp
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, key _ hz, zero_add]
    show fderiv ℝ (fderiv ℝ fc) (σ 0) (fderiv ℝ σ 0 a) (fderiv ℝ σ 0 b) = _
    rw [hσ0, hds, hds]
    rfl

end CritChart

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
