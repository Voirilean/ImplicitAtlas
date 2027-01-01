import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten

/-!
# Marked locus closedness and `Γ`-action holomorphicity (Pardon Lemma 9.2.9)

Proves closedness and `Γ`-invariance of `markedLocus`, holomorphicity of `actVertical`
with respect to `NodalGeometry.j`, and functoriality of `actVertical`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

section MarkedLocus

variable {g n r : ℕ}

/-- `F.markedLocus` is closed in `F.C` via the local pullbacks of `openPresentation`. -/
theorem isClosed_markedLocus (atlas : ThickeningAtlas) (hr : markedRange g n r)
    (F : ThickeningFamily g n r)
    (hp : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr))) :
    IsClosed F.markedLocus := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  let m : F.M := F.F.proj z
  let y : StableClasses g (n + r) := DMcoarsePoint (markedRelation g (n + r)) (F.obj m)
  let Q : CurvePatch g (n + r) := atlas.charts g (n + r) (markedRange_iff.mp hr) y
  obtain ⟨b, hb⟩ := atlas.covers g (n + r) (markedRange_iff.mp hr) y
  obtain ⟨e0⟩ := markedIso_iff_nonemptyIso.mp
    ((DMcoarsePoint_eq (markedRelation g (n + r)) (F.obj m) (Q.obj b)).mp hb.symm)
  let e : AuxiliaryIso (n := n) (F.obj m) (Q.obj b) (1 : Equiv.Perm (Fin r)) :=
    show MarkedCurve.Iso (F.obj m).val (reindex (n := n) (Q.obj b).val 1) from
      (reindex_one (n := n) (Q.obj b).val).symm ▸ e0
  obtain ⟨f, u, hm, hfm, hu_src, _, _, _, _, _, _, hfib⟩ := (hp y).1 m b 1 e
  let S_Q : Set Q.T := ⋃ k : Fin (n + r), {q : Q.T | q = Q.F.mark k (Q.F.proj q)}
  have hS_Q : IsClosed S_Q := by
    letI := Q.geom.total_hausdorff
    exact isClosed_iUnion_of_finite fun k =>
      isClosed_eq continuous_id ((Q.F.mark_continuous k).comp Q.F.proj_continuous)
  refine ⟨u.source ∩ u ⁻¹' S_Qᶜ, ?_, ?_, ?_⟩
  · intro w hw hmark
    obtain ⟨a, j, rfl⟩ := hmark
    have ha_proj : F.F.proj (F.realise a ((F.obj a).val.mark j)).val = a :=
      (F.realise a ((F.obj a).val.mark j)).property
    have ha : a ∈ f.source := by
      have hsrc : (F.realise a ((F.obj a).val.mark j)).val ∈ F.F.proj ⁻¹' f.source :=
        hu_src ▸ hw.1
      simpa [ha_proj] using hsrc
    obtain ⟨τ, i, hi⟩ := hfib a ha
    have huw : u (F.realise a ((F.obj a).val.mark j)).val =
        Q.F.mark (auxIndex n τ j) (f a) := by
      rw [hi, i.hom_mark j]
      exact Q.mark (f a) (auxIndex n τ j)
    have hmem : u (F.realise a ((F.obj a).val.mark j)).val ∈ S_Q := by
      refine mem_iUnion.mpr ⟨auxIndex n τ j, ?_⟩
      change u (F.realise a ((F.obj a).val.mark j)).val =
        Q.F.mark (auxIndex n τ j) (Q.F.proj (u (F.realise a ((F.obj a).val.mark j)).val))
      rw [huw, Q.F.mark_section]
    exact hw.2 hmem
  · exact u.continuousOn.isOpen_inter_preimage u.open_source hS_Q.isOpen_compl
  · have hz_src : z ∈ u.source := by rw [hu_src]; exact hm
    refine ⟨hz_src, fun hmem => hz ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    obtain ⟨τ, i, hi⟩ := hfib m hm
    let x := (F.realise m).symm ⟨z, rfl⟩
    have hx_val : (F.realise m x).val = z := by simp [x]
    have huz : u z = (Q.realise (f m) (i.hom x)).val := by rw [← hx_val]; exact hi x
    have hproj : Q.F.proj (u z) = f m := by rw [huz]; exact (Q.realise (f m) (i.hom x)).property
    have heq : (Q.realise (f m) (i.hom x)).val =
        (Q.realise (f m) ((Q.obj (f m)).val.mark k)).val := by
      rw [Q.mark]
      exact huz.symm.trans (hk.trans (congrArg (Q.F.mark k) hproj))
    have hix : i.hom x = (Q.obj (f m)).val.mark k :=
      (Q.realise (f m)).injective (Subtype.ext heq)
    let j : Fin (n + r) := (auxIndex n τ).symm k
    have hj : i.hom ((F.obj m).val.mark j) = (Q.obj (f m)).val.mark k := by
      simpa [reindex, j] using i.hom_mark j
    have hxm : x = (F.obj m).val.mark j := i.hom.injective (hix.trans hj.symm)
    exact ⟨m, j, by rw [← hxm, hx_val]⟩

/-- `F.markedLocus` is invariant under the `F.Γ`-action. -/
theorem smul_mem_markedLocus (F : ThickeningFamily g n r) (γ : F.Γ) {z : F.C}
    (hz : z ∈ F.markedLocus) : γ • z ∈ F.markedLocus := by
  obtain ⟨m, j, rfl⟩ := hz
  obtain ⟨σ, e, he⟩ := F.actsByIso γ m
  refine ⟨γ • m, auxIndex n σ j, ?_⟩
  rw [he, e.hom_mark j]
  rfl

theorem smul_mem_markedLocus_iff (F : ThickeningFamily g n r) (γ : F.Γ) (z : F.C) :
    γ • z ∈ F.markedLocus ↔ z ∈ F.markedLocus :=
  ⟨fun h => by simpa using smul_mem_markedLocus F γ⁻¹ h, smul_mem_markedLocus F γ⟩

end MarkedLocus

section HoloAndAction

/-- Any holomorphic map of complex one-manifolds commutes with multiplication by `i` on `mfderiv`. -/
theorem holo_mfderiv_j {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace ℂ N₁]
    [TopologicalSpace N₂] [ChartedSpace ℂ N₂] {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (z : N₁) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (Complex.I * v)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) := by
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z := (hf.mdifferentiable (by simp)) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf' : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z f)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf'.restrictScalars ℝ)
  rw [hhasR.mfderiv]
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z) (Complex.I • v) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z) v
  exact map_smul _ Complex.I v

variable {g n r : ℕ}

theorem actVertical_one_val (F : ThickeningFamily g n r) (z : F.C) (v : F.vertical z) :
    (F.actVertical 1 z v).val = v.val := by
  have hfun : (fun c : F.C => (1 : F.Γ) • c) = id := funext fun c => one_smul F.Γ c
  change mfderiv 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r))
    (fun c : F.C => (1 : F.Γ) • c) z v.val = v.val
  rw [hfun, mfderiv_id]
  rfl

theorem actVertical_mul_val (F : ThickeningFamily g n r) (γ δ : F.Γ) (z : F.C) (v : F.vertical z) :
    (F.actVertical (γ * δ) z v).val =
      (F.actVertical γ (δ • z) (F.actVertical δ z v)).val := by
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  have hfun : (fun c : F.C => (γ * δ) • c) =
      (fun c : F.C => γ • c) ∘ (fun c : F.C => δ • c) :=
    funext fun c => mul_smul γ δ c
  change mfderiv IC IC (fun c : F.C => (γ * δ) • c) z v.val =
    mfderiv IC IC (fun c : F.C => γ • c) (δ • z)
      (mfderiv IC IC (fun c : F.C => δ • c) z v.val)
  rw [hfun, mfderiv_comp z ((F.actC γ).mdifferentiableAt (by simp))
    ((F.actC δ).mdifferentiableAt (by simp))]
  rfl

/-- `F.actVertical γ` commutes with the vertical complex structure `F.geom.j`. -/
theorem actVertical_j (F : ThickeningFamily g n r) (γ : F.Γ) (z : F.C) (hz : z ∈ F.regular)
    (v : F.vertical z) :
    F.actVertical γ z (F.geom.j z hz v) =
      F.geom.j (γ • z) (F.act_regular γ z hz) (F.actVertical γ z v) := by
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let m : F.M := F.F.proj z
  obtain ⟨σ, e, he⟩ := F.actsByIso γ m
  obtain ⟨q, hq⟩ := (F.geom.norm m).onto ⟨z, rfl⟩
  have hqz : ((F.geom.norm m).ν q).val = z := congrArg Subtype.val hq
  let ψ : (F.geom.norm m).surface.carrier → (F.geom.norm (γ • m)).surface.carrier :=
    fun s => F.norm (γ • m) (e.lift ((F.norm m).symm s))
  have hψ_holo : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ :=
    (F.norm (γ • m)).contMDiff.comp (e.lift.contMDiff.comp (F.norm m).symm.contMDiff)
  have hψ_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ := contMDiff_real_of_complex hψ_holo
  have hcomm : (fun c : F.C => γ • c) ∘ (fun s => ((F.geom.norm m).ν s).val) =
      (fun s => ((F.geom.norm (γ • m)).ν s).val) ∘ ψ := by
    funext s
    let s' := (F.norm m).symm s
    have hs : F.norm m s' = s := (F.norm m).apply_symm_apply s
    have h1 : ((F.geom.norm m).ν s).val = (F.realise m ((F.obj m).val.curve.ν s')).val := by
      rw [← hs]; exact (congrArg Subtype.val (F.descent m s')).symm
    change γ • ((F.geom.norm m).ν s).val = ((F.geom.norm (γ • m)).ν (F.norm (γ • m) (e.lift s'))).val
    rw [h1, he, e.hom_ν]
    exact congrArg Subtype.val (F.descent (γ • m) (e.lift s'))
  have hderiv : ∀ w : TangentSpace 𝓘(ℝ, ℂ) q,
      mfderiv IC IC (fun c : F.C => γ • c) ((F.geom.norm m).ν q).val
        ((F.geom.norm m).dν q w).val =
      ((F.geom.norm (γ • m)).dν (ψ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q w)).val := by
    intro w
    have hL := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := IC) (I'' := IC) q
      ((F.actC γ).mdifferentiableAt (by simp)) ((F.geom.norm m).smooth.mdifferentiableAt (by simp))
    have hR := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := IC) q
      ((F.geom.norm (γ • m)).smooth.mdifferentiableAt (by simp)) (hψ_real.mdifferentiableAt (by simp))
    have hEq := congrArg (fun fn => mfderiv 𝓘(ℝ, ℂ) IC fn q w) hcomm
    dsimp only at hEq
    rw [hL, hR] at hEq
    exact hEq
  have hmain : ∀ (z' : F.C) (hz' : z' ∈ F.regular) (v' : F.vertical z')
      (heq : ((F.geom.norm m).ν q).val = z'),
      F.actVertical γ z' (F.geom.j z' hz' v') =
        F.geom.j (γ • z') (F.act_regular γ z' hz') (F.actVertical γ z' v') := by
    rintro _ hz' v' rfl
    obtain ⟨u, hu⟩ := (F.geom.norm m).spans q hz' v'.val v'.property
    have hv' : v' = (F.geom.norm m).dν q u := Subtype.ext hu.symm
    rw [hv', F.geom.compatible m q hz' u]
    have hpt : γ • ((F.geom.norm m).ν q).val = ((F.geom.norm (γ • m)).ν (ψ q)).val :=
      congrFun hcomm q
    have hstep : ∀ (w' : F.C) (hw' : w' ∈ F.regular)
        (hEq : ((F.geom.norm (γ • m)).ν (ψ q)).val = w') (a b : F.vertical w'),
        a.val = ((F.geom.norm (γ • m)).dν (ψ q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q ((F.geom.norm m).surface.j q u))).val →
        b.val = ((F.geom.norm (γ • m)).dν (ψ q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q u)).val →
        a = F.geom.j w' hw' b := by
      rintro _ hw' rfl a b ha hb
      have hb' : b = (F.geom.norm (γ • m)).dν (ψ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q u) :=
        Subtype.ext hb
      rw [hb', F.geom.compatible (γ • m) (ψ q) hw']
      apply Subtype.ext
      rw [ha]
      congr 2
      exact holo_mfderiv_j hψ_holo q u
    exact hstep _ (F.act_regular γ _ hz') hpt.symm _ _ (hderiv _) (hderiv _)
  exact hmain z hz v hqz

end HoloAndAction

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
