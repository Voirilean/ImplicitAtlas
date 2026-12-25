import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Path.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option maxHeartbeats 3000000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp

structure TubeLocal {T : FloerTarget} {p : FloerEnd T} {n : ℕ}
    {frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)}
    (A : TubePath T p n frame) (t : ℝ) where
  homeo : PartialHomeomorph (ℝ × (Fin n → ℝ)) (ℝ × T.M)
  mem_center : (t, 0) ∈ homeo.source
  forward : ∀ z ∈ homeo.source, homeo z = (z.1, A.exp (z.1 : FloerTime) z.2)
  smoothInv : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞
    homeo.symm homeo.target


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport

/-- Restrict the genuine inverse function theorem homeomorphism to an open
neighborhood where the actual derivative remains invertible and the map smooth. -/
private theorem smoothLocalInverse {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : X → Y) (a : X) (C : X ≃L[ℝ] Y)
    (hd : HasFDerivAt f (C : X →L[ℝ] Y) a)
    (hsm : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z)
    (U : Set X) (hU : U ∈ 𝓝 a) :
    ∃ e : PartialHomeomorph X Y, a ∈ e.source ∧ e.source ⊆ U ∧
      (⇑e = f) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hsm.self_of_nhds
  have hstrict : HasStrictFDerivAt f (C : X →L[ℝ] Y) a := by
    have h := hfa.hasStrictFDerivAt (by norm_num)
    rwa [hd.fderiv] at h
  let e := hstrict.toPartialHomeomorph f
  have he : ⇑e = f := hstrict.toPartialHomeomorph_coe
  have ha : a ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hc : ContinuousAt (fderiv ℝ f) a := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (show Function.Injective (fderiv ℝ f a) by rw [hd.fderiv]; exact C.injective))
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp (show
      {z | ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) ∧ z ∈ U} ∈ 𝓝 a from
    hsm.and (hi.and hU))
  let r := e.restrOpen W hWo
  have hr : r.source = e.source ∩ W := e.restrOpen_source W hWo
  refine ⟨r, by rw [hr]; exact ⟨ha,haW⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact (hW (show z ∈ W from (hr ▸ hz).2)).2.2
  · exact he
  · intro y hy
    have hz : r.symm y ∈ r.source := r.map_target hy
    have hw : r.symm y ∈ W := (hr ▸ hz).2
    obtain ⟨hs, hi, _⟩ := hW hw
    have hdim : Module.finrank ℝ X = Module.finrank ℝ Y := C.toLinearEquiv.finrank_eq
    have hsurj : Function.Surjective (fderiv ℝ f (r.symm y)).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
    let D : X ≃L[ℝ] Y := (LinearEquiv.ofBijective (fderiv ℝ f (r.symm y)).toLinearMap
      ⟨hi, hsurj⟩).toContinuousLinearEquiv
    have hD : HasFDerivAt f (D : X →L[ℝ] Y) (r.symm y) :=
      (hs.differentiableAt (by norm_num)).hasFDerivAt
    have hh : ⇑r = f := he
    exact (r.contDiffAt_symm hy (hh ▸ hD) (hh ▸ hs)).contDiffWithinAt

/-- Graph of the actual periodic local addition; the linearized graph is
triangular because the time coordinate is unchanged. -/
theorem tubeLocalOfPath :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    ∀ (A : TubePath T p n frame) (t : ℝ), Nonempty (TubeLocal A t) := by
  intro T p n frame A t
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  letI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let V := Fin n → ℝ
  let x := p.loop (t : FloerTime)
  let a : ℝ × V := (t, 0)
  let φ := extChartAt T.I x
  let u : ℝ × V → T.M := fun z => A.exp (z.1 : FloerTime) z.2
  have hu : u a = x := A.center _
  have hsx : x ∈ φ.source := mem_extChartAt_source x
  have hsm : ∀ᶠ z in 𝓝 a, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) T.I ∞ u z := A.smoothNear t
  have hsrc : ∀ᶠ z in 𝓝 a, u z ∈ φ.source :=
    hsm.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds (by rw [hu]; exact hsx))
  let f : ℝ × V → T.E := fun z => φ (u z)
  have hfd : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z := by
    filter_upwards [hsm, hsrc] with z hz hzs
    have hc : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ (u z) :=
      contMDiffAt_extChartAt' (by rwa [show φ = extChartAt T.I x from rfl, extChartAt_source] at hzs)
    have h := hc.comp z hz
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  let L := fderiv ℝ f a
  let D : V →L[ℝ] T.E := (mfderiv T.I 𝓘(ℝ, T.E) φ x).comp (frame (t : FloerTime)).toContinuousLinearMap
  have hfd0 : HasFDerivAt f L a := (hfd.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
  have hvert : L.comp (ContinuousLinearMap.inr ℝ ℝ V) = D := by
    have h1 : HasFDerivAt (fun v : V => f (t,v)) (L.comp (ContinuousLinearMap.inr ℝ ℝ V)) 0 :=
      hfd0.comp (0 : V) (hasFDerivAt_prod_mk_right t (0 : V))
    have hc : HasMFDerivAt T.I 𝓘(ℝ, T.E) φ (A.exp (t : FloerTime) 0)
        (mfderiv T.I 𝓘(ℝ, T.E) φ x) := by
      rw [A.center]
      exact (mdifferentiableAt_chart x hsx).hasMFDerivAt
    have h2 : HasFDerivAt (fun v : V => f (t,v)) D 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hc.comp (0 : V) (A.vertical (t : FloerTime)))
    exact h1.unique h2
  have hDapp : ∀ v : V, L (0,v) = D v := fun v => DFunLike.congr_fun hvert v
  have hz : φ x ∈ φ.target := φ.map_source hsx
  have hleft : ∀ b : T.E, mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x)
      (mfderiv T.I 𝓘(ℝ, T.E) φ x b) = b := by
    intro b
    have h := dsymm_dchart (I := T.I) x hz b
    rw [φ.left_inv hsx] at h
    exact h
  have hright : ∀ b : T.E, mfderiv T.I 𝓘(ℝ, T.E) φ x
      (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) b) = b := by
    intro b
    have h := dchart_dsymm (I := T.I) x hz b
    rw [φ.left_inv hsx] at h
    exact h
  have hDi : Function.Injective D := by
    intro v w h
    apply (frame (t : FloerTime)).injective
    change mfderiv T.I 𝓘(ℝ, T.E) φ x (frame (t : FloerTime) v) =
      mfderiv T.I 𝓘(ℝ, T.E) φ x (frame (t : FloerTime) w) at h
    have := congrArg (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x)) h
    rwa [hleft, hleft] at this
  have hDs : Function.Surjective D := by
    intro b
    obtain ⟨v, hv⟩ := (frame (t : FloerTime)).surjective (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) b)
    refine ⟨v, ?_⟩
    change mfderiv T.I 𝓘(ℝ, T.E) φ x (frame (t : FloerTime) v) = b
    rw [hv, hright]
  let F : ℝ × V → ℝ × T.E := fun z => (z.1, f z)
  let B : (ℝ × V) →L[ℝ] (ℝ × T.E) := (ContinuousLinearMap.fst ℝ ℝ V).prod L
  have hB : HasFDerivAt F B a :=
    (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.prod hfd0
  have hsplit : ∀ (r : ℝ) (v : V), L (r,v) = L (r,0) + D v := by
    intro r v
    rw [show (r,v) = (r,0) + (0,v) by simp, map_add, hDapp]
  have hBi : Function.Injective B := by
    rintro ⟨r,v⟩ ⟨s,w⟩ h
    have h1 : r = s := congrArg Prod.fst h
    subst s
    have h2 : L (r,v) = L (r,w) := congrArg Prod.snd h
    rw [hsplit r v, hsplit r w] at h2
    have h3 := hDi (add_left_cancel h2)
    rw [h3]
  have hBs : Function.Surjective B := by
    rintro ⟨r,b⟩
    obtain ⟨v,hv⟩ := hDs (b - L (r,0))
    refine ⟨(r,v), Prod.ext rfl ?_⟩
    change L (r,v) = b
    rw [hsplit r v, hv]
    abel
  let C : (ℝ × V) ≃L[ℝ] (ℝ × T.E) :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hBi,hBs⟩).toContinuousLinearEquiv
  have hC : HasFDerivAt F (C : (ℝ × V) →L[ℝ] (ℝ × T.E)) a := hB
  have hFsm : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ F z := by
    filter_upwards [hfd] with z hz
    exact contDiffAt_fst.prod hz
  obtain ⟨e,hae,heU,he,hInv⟩ := smoothLocalInverse F a C hC hFsm (u ⁻¹' φ.source) hsrc
  let c : PartialHomeomorph T.M T.E := (chartAt T.B x).transHomeomorph T.I.toHomeomorph
  have hcsrc : c.source = φ.source := by
    rw [PartialHomeomorph.transHomeomorph_source, extChartAt_source]
  have hcapp : ⇑c = ⇑φ := rfl
  let g := (PartialHomeomorph.refl ℝ).prod c
  let G := e.trans g.symm
  have hgsrc : g.source = univ ×ˢ φ.source := by
    rw [PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, hcsrc]
  have hgapp : ∀ z : ℝ × T.M, g z = (z.1, φ z.2) := fun _ => rfl
  have hforward : ∀ z ∈ e.source, (z.1,u z) ∈ g.source ∧ e z = g (z.1, u z) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [hgsrc]; exact ⟨mem_univ _, heU hz⟩
    · rw [he, hgapp]
  have hGsrc : G.source = e.source := by
    rw [PartialHomeomorph.trans_source]
    apply inter_eq_left.mpr
    intro z hz
    change e z ∈ g.target
    rw [(hforward z hz).2]
    exact g.map_source (hforward z hz).1
  refine ⟨{ homeo := G, mem_center := ?_, forward := ?_, smoothInv := ?_ }⟩
  · rwa [hGsrc]
  · intro z hz
    rw [hGsrc] at hz
    change g.symm (e z) = (z.1, u z)
    rw [(hforward z hz).2, g.left_inv (hforward z hz).1]
  · intro z hz
    have hzt : z ∈ g.source ∧ g z ∈ e.target := by
      exact hz
    have hcc : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, T.E) ∞ (fun z : ℝ × T.M => φ z.2) z := by
      have hzs : z.2 ∈ φ.source := by rw [hgsrc] at hzt; exact hzt.1.2
      have hφ : ContMDiffAt T.I 𝓘(ℝ,T.E) ∞ φ z.2 :=
        contMDiffAt_extChartAt' (by rwa [show φ = extChartAt T.I x from rfl, extChartAt_source] at hzs)
      exact hφ.comp z contMDiffAt_snd
    have hgg : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) ∞ g z :=
      contMDiffAt_fst.prod_mk hcc
    have hh := (hInv.contDiffAt (e.open_target.mem_nhds hzt.2)).contMDiffAt
    -- `g` and `e` are genuine partial homeomorphisms, so the graph inverse is their composition.
    have hhh : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ,T.E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ,V)) ∞ e.symm (g z) := by
      rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod]
      exact hh
    exact (hhh.comp z hgg).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp
