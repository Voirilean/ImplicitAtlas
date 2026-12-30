import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic

/-! Two-family maps and filters, extending Node.IsomProper.Assembly.Basic
759–837 and 1340–1386. All convergence tests use the source filter.
The off-fibre value of Bim is never used.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

variable {g n : ℕ} (F R : CurveFamilyData g n)

theorem tendsto_of_seq (b : F.B) (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b))
    (S : ℕ → F.T → R.T) {p : F.T} {q : R.T} (hp : F.F.proj p = b)
    (hfull : ∀ y : ℕ → F.T, (∀ j, F.F.proj (y j) = a j) → Tendsto y atTop (𝓝 p) →
      Tendsto (fun j => S j (y j)) atTop (𝓝 q)) :
    Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a p) (𝓝 q) := by
  classical
  haveI : FirstCountableTopology F.T := firstCountable_of_charted (TotalModel g n) F.T
  haveI := countablyGenerated_Lf F a p
  obtain ⟨y0, hy0, hy0f⟩ := exists_approx F b a ha hp
  have hne : ∀ j, ∃ y, F.F.proj y = a j := by
    intro j
    obtain ⟨c⟩ := (F.obj (a j)).val.curve.connected.toNonempty
    exact ⟨(F.realise (a j) c).val, (F.realise (a j) c).property⟩
  choose anyf hany using hne
  set s : ℕ → F.T := fun j => if F.F.proj (y0 j) = a j then y0 j else anyf j with hs
  have hsf : ∀ j, F.F.proj (s j) = a j := by
    intro j
    by_cases h : F.F.proj (y0 j) = a j
    · rw [hs]; simp only [if_pos h]; exact h
    · rw [hs]; simp only [if_neg h]; exact hany j
  have hsp : Tendsto s atTop (𝓝 p) := hy0.congr' (hy0f.mono fun j hj => (if_pos hj).symm)
  rw [_root_.tendsto_nhds]
  intro O hO hqO
  by_contra h
  have h' : (Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 h)
  obtain ⟨u, hu⟩ := exists_seq_tendsto (Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O})
  have hu1 : Tendsto u atTop (Lf F a p) := hu.mono_right inf_le_left
  have hu2 : ∀ᶠ m in atTop, S (u m).1 (u m).2 ∉ O :=
    tendsto_principal.1 (hu.mono_right inf_le_right)
  obtain ⟨ψ, hψ, hψk⟩ := strictMono_subseq_of_tendsto_atTop ((tendsto_fst_Lf F a p).comp hu1)
  set k : ℕ → ℕ := fun m => (u (ψ m)).1 with hk
  set y : ℕ → F.T := fun m => (u (ψ m)).2 with hy
  have hkm : StrictMono k := hψk
  have huψ : Tendsto (fun m => u (ψ m)) atTop (Lf F a p) := hu1.comp hψ.tendsto_atTop
  have hyp : Tendsto y atTop (𝓝 p) := (tendsto_snd_Lf F a p).comp huψ
  have hyf : ∀ᶠ m in atTop, F.F.proj (y m) = a (k m) := huψ.eventually (eventually_Lf F a p)
  set Y : ℕ → F.T := fun j =>
    if h : ∃ m, k m = j ∧ F.F.proj (y m) = a j then y h.choose else s j with hY
  have hYf : ∀ j, F.F.proj (Y j) = a j := by
    intro j
    by_cases h : ∃ m, k m = j ∧ F.F.proj (y m) = a j
    · rw [hY]; simp only [dif_pos h]; exact h.choose_spec.2
    · rw [hY]; simp only [dif_neg h]; exact hsf j
  have hYp : Tendsto Y atTop (𝓝 p) := by
    rw [_root_.tendsto_nhds]
    intro V hV hpV
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hyp.eventually (hV.mem_nhds hpV))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hsp.eventually (hV.mem_nhds hpV))
    refine mem_atTop_sets.2 ⟨max J (k M), fun j hj => ?_⟩
    show Y j ∈ V
    by_cases h : ∃ m, k m = j ∧ F.F.proj (y m) = a j
    · have e : Y j = y h.choose := dif_pos h
      rw [e]
      refine hM _ (hkm.le_iff_le.1 ?_)
      rw [h.choose_spec.1]
      exact le_trans (le_max_right _ _) hj
    · have e : Y j = s j := dif_neg h
      rw [e]
      exact hJ j (le_trans (le_max_left _ _) hj)
  have h1 := (hfull Y hYf hYp).comp hkm.tendsto_atTop
  have h2 := h1.eventually (hO.mem_nhds hqO)
  obtain ⟨m, hm1, hm2, hm3⟩ := (h2.and (hyf.and (hψ.tendsto_atTop.eventually hu2))).exists
  have hex : ∃ m', k m' = k m ∧ F.F.proj (y m') = a (k m) := ⟨m, rfl, hm2⟩
  have e : Y (k m) = y m := by
    have e1 : Y (k m) = y hex.choose := dif_pos hex
    rw [e1, hkm.injective hex.choose_spec.1]
  have hm1' : S (k m) (Y (k m)) ∈ O := hm1
  rw [e] at hm1'
  exact hm3 hm1'

/-! ### Limits of fibre maps -/

/-- Maps from the fibres over `a k` to the fibres over `c k`, holomorphic on normalizations. -/
structure BiFam (a : ℕ → F.B) (c : ℕ → R.B) (S : ℕ → F.T → R.T) : Prop where
  proj : ∀ k y, F.F.proj y = a k → R.F.proj (S k y) = c k
  cont : ∀ k, ContinuousOn (S k) (F.F.proj ⁻¹' {a k})
  holo : ∀ k, ∃ L : (F.obj (a k)).val.curve.N → (R.obj (c k)).val.curve.N,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L ∧ ∀ z, S k (mu F (a k) z) = mu R (c k) (L z)

/-- A fibre isomorphism, read on the total space. -/
def Bim (a : ℕ → F.B) (c : ℕ → R.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val) (k : ℕ)
    (y : F.T) : R.T :=
  open Classical in
  if h : F.F.proj y = a k then (R.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨y, h⟩))).val
  else (R.realise (c k) (Classical.choice (R.obj (c k)).val.curve.connected.toNonempty)).val

variable (a : ℕ → F.B) (c : ℕ → R.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val)

theorem Bim_of {k : ℕ} {y : F.T} (h : F.F.proj y = a k) :
    Bim F R a c e k y = (R.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨y, h⟩))).val :=
  dif_pos h

theorem Bim_realise (k : ℕ) (x : (F.obj (a k)).val.curve.C) :
    Bim F R a c e k (F.realise (a k) x).val = (R.realise (c k) ((e k).hom x)).val := by
  rw [Bim_of F R a c e (F.realise (a k) x).property, Subtype.coe_eta, Homeomorph.symm_apply_apply]

theorem fam_Bim : BiFam F R a c (Bim F R a c e) := by
  refine ⟨fun k y h => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Bim_of F R a c e h]
    exact (R.realise (c k) _).property
  · rw [continuousOn_iff_continuous_restrict]
    have h : (F.F.proj ⁻¹' {a k}).restrict (Bim F R a c e k) = fun y =>
        (R.realise (c k) ((e k).toHomeomorph ((F.realise (a k)).symm y))).val := by
      funext y
      exact Bim_of F R a c e y.2
    rw [h]
    exact continuous_subtype_val.comp ((R.realise (c k)).continuous.comp
      ((e k).toHomeomorph.continuous.comp (F.realise (a k)).symm.continuous))
  · refine ⟨(e k).lift, (e k).lift.contMDiff, fun z => ?_⟩
    rw [mu, mu, Bim_realise, (e k).hom_ν]

theorem Bim_symm (k : ℕ) (y : F.T) (h : F.F.proj y = a k) :
    Bim R F c a (fun k => (e k).symm) k (Bim F R a c e k y) = y := by
  set x := (F.realise (a k)).symm ⟨y, h⟩ with hx
  have hy : (F.realise (a k) x).val = y := by rw [hx, Homeomorph.apply_symm_apply]
  rw [← hy, Bim_realise, Bim_realise]
  show (F.realise (a k) ((e k).hom.symm ((e k).hom x))).val = _
  rw [Equiv.symm_apply_apply]

theorem Bim_symm' (k : ℕ) (y : R.T) (h : R.F.proj y = c k) :
    Bim F R a c e k (Bim R F c a (fun k => (e k).symm) k y) = y := by
  set x := (R.realise (c k)).symm ⟨y, h⟩ with hx
  have hy : (R.realise (c k) x).val = y := by rw [hx, Homeomorph.apply_symm_apply]
  rw [← hy, Bim_realise, Bim_realise]
  show (R.realise (c k) ((e k).hom ((e k).hom.symm x))).val = _
  rw [Equiv.apply_symm_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
