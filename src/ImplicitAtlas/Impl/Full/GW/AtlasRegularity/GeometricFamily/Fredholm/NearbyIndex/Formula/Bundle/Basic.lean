import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexFormulaParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle.Construct
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle.Points
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm

/-! Pardon arXiv:1309.2370v6, B.4 and (B.5.7)-(B.5.9). At every parameter near `0` of a good
family, the normalization of the fibre curve carries the pullback bundle `u^*TX`, in frames
which are smooth on the charts, with the node pairs, marked points and divisor constraints. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle

/-- The divisor has real codimension two. -/
theorem finrank_quot_tangent {I : Context} (g : G I) (x : I.X) (hx : x ∈ g.D.S.stab.D.carrier) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, I.V) x ⧸ g.D.S.stab.D.tangent x) = 2 := by
  obtain ⟨c, -, -, q, -, hchart⟩ := g.D.S.stab.D.localModel x hx
  dsimp only at hchart
  obtain ⟨hnsurj, hker, -⟩ := hchart
  rw [hker]
  exact (LinearMap.quotKerEquivOfSurjective _ hnsurj).finrank_eq.trans (by simp)

/-- Near the centre the bundle data can be chosen with frames **smooth** on every chart.
The smoothness clause is stronger than the continuity recorded in `BundleData`. -/
theorem exists_bundleData_smooth {I : Context} (g : G I) (hg : g.Good) (p : g.D.P)
    (hpΩ : p ∈ g.D.Ω)
    (hrep : (g.D.norm p).surface.PushesFundamentalClass (g.u p ∘ (g.D.norm p).ν) I.β) :
    letI := I.J.ac.manifold
    ∃ B : BundleData I g p, ∀ (a : B.A) (v : Fin (Module.finrank ℝ I.V) → ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun z : (fibCurve g p).N =>
          (⟨fibMap g p ((fibCurve g p).ν z), B.e a z v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
        (B.bundle.S.chart a).source := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  letI := I.J.ac.manifold
  have hP := hg.2.2.2.2.1.2.2 p hpΩ
  have hu : (fibCurve g p).IsSmooth 𝓘(ℝ, I.V) (fibMap g p) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u p ∘ (g.D.norm p).ν) := hP.1
    have h2 := h1.comp (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).contMDiff)
    have heq : fibMap g p ∘ (fibCurve g p).ν =
        (g.u p ∘ (g.D.norm p).ν) ∘ g.D.S.P.norm (g.D.base p) :=
      funext fun z => congrArg (g.u p) (g.D.S.P.descent (g.D.base p) z)
    show ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fibMap g p ∘ (fibCurve g p).ν)
    rw [heq]
    exact h2
  have hβ : PushesCurveClass (fibCurve g p).surface (fibCurve g p).ν (fibMap g p) I.β :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.pushesCurveClass_of_norm
      (P := g.D.S.P) (g.D.base p) (u := g.u p) hrep
  -- the pullback bundle
  obtain ⟨A, fA, B, e, hch, hsm, htr, hJ⟩ :=
    exists_pullbackBundle I.J (fibCurve g p) (fibMap g p) hu
  -- marked points
  let mk : Fin g.D.S.stab.ℓ → (fibCurve g p).C :=
    fun j => (g.D.S.P.realise (g.D.base p)).symm (g.tip p j)
  have hmk_eq : ∀ j, mk j =
      (g.D.S.P.obj (g.D.base p)).val.mark (Fin.natAdd I.n j) := fun j =>
    (g.D.S.P.realise (g.D.base p)).toEquiv.symm_apply_eq.2
      (Subtype.ext (g.D.S.P.mark (g.D.base p) (Fin.natAdd I.n j)).symm)
  have hmk : legalMarks (fibCurve g p).ν mk := by
    have hleg := (g.D.S.P.obj (g.D.base p)).val.legal
    rw [show mk = fun j => (g.D.S.P.obj (g.D.base p)).val.mark (Fin.natAdd I.n j) from
      funext hmk_eq]
    refine ⟨hleg.1.comp fun a b h => Fin.ext ?_, fun j => hleg.2 _⟩
    simpa using congrArg Fin.val h
  -- divisor constraints
  let T' : Fin g.D.S.stab.ℓ → Submodule ℝ I.V :=
    fun j => g.D.S.stab.D.tangent (g.u p (g.tip p j))
  have hT : ∀ j, Module.finrank ℝ (I.V ⧸ T' j) = 2 := by
    intro j
    have h0 : ∀ᶠ v : I.V in 𝓝 0,
        g.tube.exp (g.u p (g.tip p j)) v ∈ g.D.S.stab.D.interior ↔
          v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p j)) := hP.2.2.1 j
    have hexp : g.tube.exp (g.u p (g.tip p j)) 0 = g.u p (g.tip p j) :=
      (hg.2.2.2.1.2.2.2.2.2.1 (g.u p (g.tip p j))).2.1
    have hmem := h0.self_of_nhds.2 (Submodule.zero_mem _)
    rw [hexp] at hmem
    exact finrank_quot_tangent g _ hmem.1
  obtain ⟨nd, q, T, hd, hnode, hsurj, hglue, htip, htan⟩ :=
    exists_incidence (Γ := fibCurve g p) B.S e mk hmk T' hT
  exact ⟨{ A := A
           finA := fA
           bundle := B
           chart_holo := hch
           e := e
           e_cont := fun a v => (hsm a v).continuousOn
           e_smooth := hsm
           e_trans := htr
           e_J := hJ
           smooth_u := hu
           pushes_class := hβ
           pNode := nd
           qMark := q
           TSub := T
           distinct := hd
           pNode_ν := hnode
           pNode_cover := node_cover nd hnode hsurj
           pNode_glue := hglue
           qMark_ν := fun j => by
             rw [htip j]
             exact (g.D.S.P.realise (g.D.base p)).apply_symm_apply _
           TSub_eq := htan }, hsm⟩

namespace Basic

theorem proved : BundleExists := by
  intro hcls I g hg
  have hΩ : g.D.Ω ∈ 𝓝 (0 : g.D.P) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩo, hΩ0, -⟩ := hg.1
    exact hΩo.mem_nhds hΩ0
  filter_upwards [hcls I g hg, hΩ] with p hrep hpΩ
  obtain ⟨B, -⟩ := exists_bundleData_smooth g hg p hpΩ hrep
  exact ⟨B⟩

end Basic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle
