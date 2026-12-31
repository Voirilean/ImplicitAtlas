import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Transition

/-! Smoothness of frame change matrices `M` and one-form pullback matrices
`formMatrix Φ M` across overlapping patches, using tangent-bundle trivializations
and Cramer's rule. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

set_option maxHeartbeats 2400000

section MatrixSmooth

variable {d : ℕ}

lemma matrix_det_contDiffOn {W : Set PlaneCoord} {A : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) W) :
    ContDiffOn ℝ ∞ (fun y => (A y).det) W := by
  have hprod : ∀ (σ : Equiv.Perm (Fin d)) (s : Finset (Fin d)),
      ContDiffOn ℝ ∞ (fun y => ∏ i ∈ s, A y (σ i) i) W := by
    intro σ s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | @insert a s ha ih =>
      exact ((hA (σ a) a).mul ih).congr fun y _ => by rw [Finset.prod_insert ha]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      ContDiffOn ℝ ∞ (fun y => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A y (σ i) i) W := fun σ =>
    contDiffOn_const.mul (hprod σ Finset.univ)
  have hsum : ContDiffOn ℝ ∞
      (fun y => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A y (σ i) i) W :=
    ContDiffOn.sum fun σ _ => hterm σ
  refine hsum.congr fun y _ => ?_
  simp [Matrix.det_apply', Units.smul_def, zsmul_eq_mul]

lemma matrix_adjugate_contDiffOn {W : Set PlaneCoord} {A : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) W) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => (A y).adjugate i j) W := by
  let B : PlaneCoord → Matrix (Fin d) (Fin d) ℝ :=
    fun y => (A y).updateRow j (Pi.single i (1 : ℝ))
  have hB : ∀ r c, ContDiffOn ℝ ∞ (fun y => B y r c) W := by
    intro r c
    by_cases hr : r = j
    · subst hr
      simpa [B, Matrix.updateRow_self] using
        (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Fin d → ℝ) c))
    · simpa [B, Matrix.updateRow_ne hr] using hA r c
  refine (matrix_det_contDiffOn hB).congr fun y _ => ?_
  exact Matrix.adjugate_apply (A y) i j

lemma matrix_inv_contDiffOn {W : Set PlaneCoord} {A : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) W)
    (hdet : ∀ y ∈ W, (A y).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => (A y)⁻¹ i j) W := by
  have hinv : ContDiffOn ℝ ∞ (fun y => ((A y).det)⁻¹ * (A y).adjugate i j) W :=
    ((matrix_det_contDiffOn hA).inv hdet).mul (matrix_adjugate_contDiffOn hA i j)
  refine hinv.congr fun y hy => ?_
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv', smul_eq_mul]

lemma formMatrix_contDiffOn {I : Context} {W : Set PlaneCoord}
    {Φ : PlaneCoord → PlaneCoord}
    {M : PlaneCoord → Matrix (Component I) (Component I) ℝ}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hM : ContDiffOn ℝ ∞ (fun y i j => M y i j) W) :
    ContDiffOn ℝ ∞ (fun y i j => formMatrix (I := I) Φ M y i j) W := by
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Φ y) W :=
    hΦ.fderiv_of_isOpen hW (by simp)
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  have h1 : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ Φ y (planeDir i.1)) j.1) W := by
    have hev : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Φ y (planeDir i.1)) W :=
      (ContinuousLinearMap.apply ℝ PlaneCoord (planeDir i.1)).contDiff.comp_contDiffOn hfd
    exact (EuclideanSpace.proj j.1).contDiff.comp_contDiffOn hev
  have h2 : ContDiffOn ℝ ∞ (fun y => M y i.2 j.2) W :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp hM) i.2)) j.2
  exact h1.mul h2

end MatrixSmooth

/-- Fixed linear equivalence `I.V ≃ₗ[ℝ] I.R` for expressing tangent-bundle trivializations
as square matrices. -/
def stdFrame (I : Context) : I.V ≃ₗ[ℝ] I.R := by
  letI := I.J.ac.finite
  exact LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one])

/-- Constant base point with linear fibre map is smooth into the tangent bundle. -/
lemma const_base_linear_tangent_smooth {I : Context} (x : I.X) (L : I.R →ₗ[ℝ] I.V) :
    letI := I.J.ac.manifold
    ContMDiff 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t : PlaneCoord × I.R => (⟨x, L t.2⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  intro t
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  let e_x : I.V →ₗ[ℝ] I.V :=
    ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x).linearEquivAt ℝ x
      (mem_chart_source I.V x)).toLinearMap
  have hL : ContDiff ℝ ∞ (fun s : PlaneCoord × I.R => e_x (L s.2)) :=
    (e_x.comp L).toContinuousLinearMap.contDiff.comp contDiff_snd
  exact hL.contMDiff.contMDiffAt

/-- Domain condition for a point `z` in patch `a`. -/
def InDom {I : Context} (g : G I) (p : g.D.P) (a : Patch g) (z : PlaneCoord) : Prop :=
  match a with | .inl _ => z ∈ disk 2 | .inr (j, _) => valid (p.1 j) (z 1)

/-- Every patch `a` admits an open neighbourhood `U ∋ z` on which its inverse frame
section `(y, v) ↦ ⟨u_p(y), (frame g p a y).symm v⟩` is smooth into `I.TX`. -/
lemma patch_bundle_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : Patch g) {z : PlaneCoord} (hz : InDom g p a z) :
    letI := I.J.ac.manifold
    ∃ U : Set PlaneCoord, IsOpen U ∧ z ∈ U ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R =>
          (⟨g.u p ((g.D.norm p).ν (lift g p a t.1)), (frame g p a t.1).symm t.2⟩ : I.TX))
        (U ×ˢ univ) := by
  letI := I.J.ac.manifold
  cases a with
  | inl i =>
    refine ⟨disk 2, Metric.isOpen_ball, hz, ?_⟩
    have hpre := hg.2.2.2.2.1.2.1 i
    have hfix := (hg.2.2.2.2.1.2.2 p hp).2.1
    refine hpre.congr fun t ht => ?_
    change (⟨g.u p (g.c.pos p i t.1), (g.frame i t.1).symm t.2⟩ : I.TX) =
      (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX)
    rw [hfix i t.1 ht.1]
  | inr jb =>
    rcases jb with ⟨j, side⟩
    let u_cyl : PlaneCoord → I.X := fun y => g.u p (g.c.endPt p j side y)
    have hu_smooth : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u_cyl (wide (p.1 j)) := by
      have hu_norm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u p ∘ (g.D.norm p).ν) :=
        (hg.2.2.2.2.1.2.2 p hp).1
      have hcyl_smooth : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j side) (wide (p.1 j)) :=
        (((hg.2.2.1.2 p hp).2.2 j).2.2.2 side).1
      exact hu_norm.comp_contMDiffOn hcyl_smooth
    have htarget_z : (g.node j, u_cyl z) ∈ g.tube.target := by
      have hpr := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 side z hz
      have hsrc : (⟨g.node j, g.flat p j side (z 1, z 0)⟩ : I.TX) ∈ g.tube.source := hpr.2.1
      have ht := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
      change (g.node j, g.tube.exp (g.node j) (g.flat p j side (z 1, z 0))) ∈ g.tube.target at ht
      simpa [u_cyl, hpr.1] using ht
    let U : Set PlaneCoord := wide (p.1 j) ∩ (fun y => (g.node j, u_cyl y)) ⁻¹' g.tube.target
    have hUopen : IsOpen U :=
      (continuousOn_const.prod hu_smooth.continuousOn).isOpen_inter_preimage
        (wide_isOpen (p.1 j)) hg.2.2.2.1.2.1
    have hzU : z ∈ U := ⟨valid_mem_wide hz, htarget_z⟩
    refine ⟨U, hUopen, hzU, ?_⟩
    have hbase : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R => (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX))
        (U ×ˢ univ) :=
      (const_base_linear_tangent_smooth (g.node j) (g.nodeFrame j).symm.toLinearMap).contMDiffOn
    have hu_prod : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
        (fun t : PlaneCoord × I.R => u_cyl t.1) (U ×ˢ univ) :=
      (hu_smooth.mono inter_subset_left).comp contDiff_fst.contMDiff.contMDiffOn
        (fun _ ht => ht.1)
    have hpt : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
        (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
        {t | (t.1.1, t.2) ∈ g.tube.target} :=
      hg.2.2.2.1.2.2.2.2.1
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R =>
          (⟨u_cyl t.1, g.tube.pt (g.node j) (u_cyl t.1) ((g.nodeFrame j).symm t.2)⟩ : I.TX))
        (U ×ˢ univ) :=
      hpt.comp (hbase.prod_mk hu_prod) (fun t ht => ht.1.2)
    refine hcomp.congr fun t ht => ?_
    have htar_sym : (u_cyl t.1, g.node j) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht.1.2).1
    have hpt_inv : ∀ w, g.tube.pt (g.node j) (u_cyl t.1) (g.tube.pt (u_cyl t.1) (g.node j) w) = w :=
      fun w => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_sym).2.2.2 w).1
    have hsymm : (frame g p (.inr (j, side)) t.1).symm t.2 =
        g.tube.pt (g.node j) (u_cyl t.1) ((g.nodeFrame j).symm t.2) := by
      apply (frame g p (.inr (j, side)) t.1).injective
      rw [LinearEquiv.apply_symm_apply]
      symm
      change g.nodeFrame j (g.tube.pt (u_cyl t.1) (g.node j)
        (g.tube.pt (g.node j) (u_cyl t.1) ((g.nodeFrame j).symm t.2))) = t.2
      have hpt_inv2 := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht.1.2).2.2.2 ((g.nodeFrame j).symm t.2)).1
      rw [hpt_inv2, LinearEquiv.apply_symm_apply]
    change (⟨u_cyl t.1, (frame g p (.inr (j, side)) t.1).symm t.2⟩ : I.TX) = _
    rw [hsymm]

/-- Construct a smooth frame-change matrix `M` on a shrunk open neighbourhood `W' ⊆ W`
of `z₀` such that `frame g p a y v = (M y).mulVec (frame g p b (Φ y) v)`. -/
theorem frame_change_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {a b : Patch g} {W V : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord} {z₀ : PlaneCoord}
    (hz₀ : z₀ ∈ W) (hT : Transition W V Φ Ψ)
    (hlift : ∀ y ∈ W, lift g p a y = lift g p b (Φ y))
    (ha_dom : InDom g p a z₀) (hb_dom : InDom g p b (Φ z₀)) :
    ∃ (W' : Set PlaneCoord) (M : PlaneCoord → Matrix (Component I) (Component I) ℝ),
      IsOpen W' ∧ z₀ ∈ W' ∧ W' ⊆ W ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W' ∧
      ∀ y ∈ W', ∀ v, frame g p a y v = (M y).mulVec (frame g p b (Φ y) v) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  obtain ⟨Ua, hUa_open, hza_Ua, hFa⟩ := patch_bundle_smooth hg hp a ha_dom
  obtain ⟨Ub, hUb_open, hzb_Ub, hFb⟩ := patch_bundle_smooth hg hp b hb_dom
  let ua : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν (lift g p a y))
  let x₀ : I.X := ua z₀
  let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hua_cont : ContinuousOn ua Ua := by
    have h0 : ContinuousOn (fun y : PlaneCoord =>
        (⟨ua y, (frame g p a y).symm 0⟩ : I.TX)) Ua :=
      hFa.continuousOn.comp
        (continuous_id.prod_mk (continuous_const (y := (0 : I.R)))).continuousOn
        (fun y hy => ⟨hy, mem_univ _⟩)
    exact (FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp_continuousOn h0
  let W' : Set PlaneCoord := W ∩ Ua ∩ Φ ⁻¹' Ub ∩ ua ⁻¹' tr.baseSet
  have hW'_open : IsOpen W' := by
    have h1 : IsOpen (W ∩ Ua) := hT.1.inter hUa_open
    have h2 : IsOpen (W ∩ Φ ⁻¹' Ub) :=
      hT.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hT.1 hUb_open
    have h3 : IsOpen (Ua ∩ ua ⁻¹' tr.baseSet) :=
      hua_cont.isOpen_inter_preimage hUa_open tr.open_baseSet
    convert (h1.inter h2).inter h3 using 1
    ext y; simp only [W', mem_inter_iff, mem_preimage]; tauto
  have hz₀' : z₀ ∈ W' :=
    ⟨⟨⟨hz₀, hza_Ua⟩, hzb_Ub⟩, mem_chart_source I.V x₀⟩
  have hW'W : W' ⊆ W := fun _ hy => hy.1.1.1
  let e0 : I.V ≃ₗ[ℝ] I.R := stdFrame I
  let A : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) k
  let B : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, (frame g p b (Φ y)).symm (Pi.single j 1)⟩ : I.TX)).2) k
  have htr_smooth : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => (tr t).2) tr.source :=
    contMDiff_snd.comp_contMDiffOn (Trivialization.contMDiffOn (IB := 𝓘(ℝ, I.V)) (n := ∞) tr)
  have hA_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun y => A y k j) W' := by
    intro k j
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)) W' :=
      hFa.comp (contDiff_id.prod contDiff_const).contMDiff.contMDiffOn
        (fun y hy => ⟨hy.1.1.2, mem_univ _⟩)
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) W' :=
      (htr_smooth.comp hsec (fun y hy => hy.2)).contDiffOn
    exact (ContinuousLinearMap.proj k).contDiff.comp_contDiffOn
      (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
  have hB_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun y => B y k j) W' := by
    intro k j
    have hΦ_s : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
        (fun y => (Φ y, (Pi.single j 1 : I.R))) W' :=
      ((hT.2.2.2.2.2.2.1.mono hW'W).prod contDiffOn_const).contMDiffOn
    have hsec0 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨g.u p ((g.D.norm p).ν (lift g p b (Φ y))),
          (frame g p b (Φ y)).symm (Pi.single j 1)⟩ : I.TX)) W' :=
      hFb.comp hΦ_s (fun y hy => ⟨hy.1.2, mem_univ _⟩)
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, (frame g p b (Φ y)).symm (Pi.single j 1)⟩ : I.TX)) W' := by
      refine hsec0.congr fun y hy => ?_
      change (⟨g.u p ((g.D.norm p).ν (lift g p a y)), _⟩ : I.TX) = _
      rw [hlift y (hW'W hy)]
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, (frame g p b (Φ y)).symm (Pi.single j 1)⟩ : I.TX)).2) W' :=
      (htr_smooth.comp hsec (fun y hy => hy.2)).contDiffOn
    exact (ContinuousLinearMap.proj k).contDiff.comp_contDiffOn
      (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
  have hA_mulVec : ∀ (y : PlaneCoord) (hy : y ∈ W'), ∀ w : I.R,
      (A y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2) ((frame g p a y).symm w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R :=
      e0.toLinearMap.comp ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp
        (frame g p a y).symm.toLinearMap)
    have hL : ∀ j, L (Pi.single j 1) = fun k => A y k j := fun _ => rfl
    ext k
    have hw : w = ∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    change _ = L (∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R)) k
    rw [map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul, hL, mul_comm]
  have hB_mulVec : ∀ (y : PlaneCoord) (hy : y ∈ W'), ∀ w : I.R,
      (B y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2) ((frame g p b (Φ y)).symm w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R :=
      e0.toLinearMap.comp ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp
        (frame g p b (Φ y)).symm.toLinearMap)
    have hL : ∀ j, L (Pi.single j 1) = fun k => B y k j := fun _ => rfl
    ext k
    have hw : w = ∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    change _ = L (∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R)) k
    rw [map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul, hL, mul_comm]
  have hA_det : ∀ y ∈ W', (A y).det ≠ 0 := by
    intro y hy h0
    have hns : ¬ Function.Injective (A y).mulVec := by
      intro hinj
      have hbi : Function.Bijective (A y).mulVecLin :=
        ⟨hinj, (LinearMap.injective_iff_surjective (f := (A y).mulVecLin)).mp hinj⟩
      have hunit : IsUnit (A y) := by
        let eA := LinearEquiv.ofBijective (A y).mulVecLin hbi
        let C : Matrix (Component I) (Component I) ℝ :=
          Matrix.of fun k j => eA.symm (Pi.single j 1) k
        have hAC : A y * C = 1 := by
          ext k j
          have hkj : (A y).mulVec (eA.symm (Pi.single j (1 : ℝ) : I.R)) k =
              (Pi.single j (1 : ℝ) : I.R) k :=
            congrFun (eA.apply_symm_apply (Pi.single j (1 : ℝ) : I.R)) k
          simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, C,
            Pi.single_apply] using hkj
        have hCA : C * A y = 1 := Matrix.mul_eq_one_comm.mp hAC
        exact ⟨⟨A y, C, hAC, hCA⟩, rfl⟩
      exact (Matrix.isUnit_iff_isUnit_det (A y)).mp hunit |>.ne_zero h0
    apply hns
    intro w₁ w₂ hEq
    rw [hA_mulVec y hy, hA_mulVec y hy] at hEq
    exact (frame g p a y).symm.injective
      ((tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hEq))
  let M : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y => (A y)⁻¹ * B y
  have hM_smooth : ContDiffOn ℝ ∞ (fun y i j => M y i j) W' := by
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ k : Component I, (A y)⁻¹ i k * B y k j) W' :=
      ContDiffOn.sum fun k _ => (matrix_inv_contDiffOn hA_smooth hA_det i k).mul (hB_smooth k j)
    refine hsum.congr fun y _ => ?_
    simp [M, Matrix.mul_apply]
  refine ⟨W', M, hW'_open, hz₀', hW'W, hM_smooth, ?_⟩
  intro y hy v
  have hunit : IsUnit (A y).det := isUnit_iff_ne_zero.mpr (hA_det y hy)
  have hmul : (A y).mulVec ((M y).mulVec (frame g p b (Φ y) v)) =
      (B y).mulVec (frame g p b (Φ y) v) := by
    rw [Matrix.mulVec_mulVec, show A y * M y = B y by
      simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]]
  rw [hA_mulVec y hy, hB_mulVec y hy, LinearEquiv.symm_apply_apply] at hmul
  have hinj : (frame g p a y).symm ((M y).mulVec (frame g p b (Φ y) v)) = v :=
    (tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hmul)
  have := congrArg (frame g p a y) hinj
  simpa [LinearEquiv.apply_symm_apply] using this.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
