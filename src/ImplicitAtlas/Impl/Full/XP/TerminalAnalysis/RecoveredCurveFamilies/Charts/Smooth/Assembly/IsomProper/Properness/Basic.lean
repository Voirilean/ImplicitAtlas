import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Gluing.Basic

/-!
# The isomorphism functor of a smooth family of stable curves is proper

Deligne–Mumford, *The irreducibility of the space of curves of given genus*, §1, Theorem (1.11),
for node-free families: isomorphisms between fibres near `b` are uniformly close to automorphisms
of the fibre over `b`.

The proof is by contradiction.  A sequence of isomorphisms between fibres over points tending to
`b` has a subsequence converging to an automorphism `γ` (`Gluing.isom_limit`).  Points violating
the neighbourhood of the graph of `γ` are then chosen, and compactness of the total space over a
compact neighbourhood of `b` gives a limit point of the graphs outside that neighbourhood, which
must lie on the graph of `γ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Properness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

/-- A manifold is first countable. -/
theorem firstCountable_of_charted (H M : Type*) [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FirstCountableTopology H] : FirstCountableTopology M := by
  refine ⟨fun x => ?_⟩
  rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
  infer_instance

theorem isom_proper :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
      ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
        (∀ γ, IsOpen (W γ)) →
        (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
        ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
          ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
            ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
              ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ := by
  intro g n hg F b hn W hW hgraph
  by_contra h
  push_neg at h
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  haveI : FirstCountableTopology F.B := firstCountable_of_charted (BaseModel g n) F.B
  haveI : FirstCountableTopology F.T := firstCountable_of_charted (TotalModel g n) F.T
  obtain ⟨V₀, m, Ψ, hV₀, hbV₀, hΨ, hA⟩ := uniform_disc_atlas g n hg F b hn
  obtain ⟨U, hU⟩ := (𝓝 b).exists_antitone_basis
  choose a ha c hc e he using fun k : ℕ => h (interior (U k) ∩ V₀) (isOpen_interior.inter hV₀)
    ⟨mem_interior_iff_mem_nhds.2 (hU.toHasBasis.mem_of_mem trivial), hbV₀⟩
  have haV : ∀ k, a k ∈ V₀ := fun k => (ha k).2
  have hcV : ∀ k, c k ∈ V₀ := fun k => (hc k).2
  have hab : Tendsto a atTop (𝓝 b) := hU.tendsto fun k => interior_subset (ha k).1
  have hcb : Tendsto c atTop (𝓝 b) := hU.tendsto fun k => interior_subset (hc k).1
  obtain ⟨φ, hφ, γ, hγ⟩ := Gluing.isom_limit g n hg F hn b hV₀ hbV₀ hΨ hA a c haV hcV hab hcb e
  -- Points violating the neighbourhood of the graph of the limit automorphism.
  choose x hx using fun k => he (φ k) γ
  obtain ⟨K, hK, hKb⟩ := exists_compact_mem_nhds b
  have hpr : ∀ (d : F.B) z, F.F.proj (F.realise d z).val = d := fun d z => (F.realise d z).property
  set y : ℕ → F.T × F.T := fun k =>
    ((F.realise (a (φ k)) (x k)).val, (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val) with hy
  have hac : Tendsto (fun k => a (φ k)) atTop (𝓝 b) := hab.comp hφ.tendsto_atTop
  have hcc : Tendsto (fun k => c (φ k)) atTop (𝓝 b) := hcb.comp hφ.tendsto_atTop
  have hC : IsCompact ((F.F.proj ⁻¹' K) ×ˢ (F.F.proj ⁻¹' K)) :=
    (F.proper K hK).prod (F.proper K hK)
  have hmem : ∀ᶠ k in atTop, y k ∈ (F.F.proj ⁻¹' K) ×ˢ (F.F.proj ⁻¹' K) := by
    filter_upwards [hac.eventually hKb, hcc.eventually hKb] with k h1 h2
    refine ⟨?_, ?_⟩
    · show F.F.proj (F.realise (a (φ k)) (x k)).val ∈ K
      rw [hpr]
      exact h1
    · show F.F.proj (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val ∈ K
      rw [hpr]
      exact h2
  obtain ⟨p, -, ψ, hψ, hlim⟩ := hC.tendsto_subseq' hmem.frequently
  have hlim1 : Tendsto (fun k => (F.realise (a (φ (ψ k))) (x (ψ k))).val) atTop (𝓝 p.1) :=
    hlim.fst_nhds
  have hlim2 : Tendsto (fun k =>
      (F.realise (c (φ (ψ k))) ((e (φ (ψ k))).hom (x (ψ k)))).val) atTop (𝓝 p.2) :=
    hlim.snd_nhds
  have hout : p ∈ (W γ)ᶜ :=
    (hW γ).isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun k => hx (ψ k))
  have hp1 : F.F.proj p.1 = b := by
    have h1 : Tendsto (fun k => a (φ (ψ k))) atTop (𝓝 (F.F.proj p.1)) :=
      ((F.F.proj_continuous.tendsto p.1).comp hlim1).congr fun k => hpr _ _
    exact tendsto_nhds_unique h1 (hac.comp hψ.tendsto_atTop)
  set x₀ : (F.obj b).val.curve.C := (F.realise b).symm ⟨p.1, hp1⟩ with hx₀
  have hx₀p : (F.realise b x₀).val = p.1 := by
    rw [hx₀, Homeomorph.apply_symm_apply]
  -- The limit of the subsequence is read by a second application of the gluing theorem.
  obtain ⟨φ₂, hφ₂, γ₂, hγ₂⟩ := Gluing.isom_limit g n hg F hn b hV₀ hbV₀ hΨ hA
    (fun k => a (φ (ψ k))) (fun k => c (φ (ψ k))) (fun k => haV _) (fun k => hcV _)
    (hac.comp hψ.tendsto_atTop) (hcc.comp hψ.tendsto_atTop) (fun k => e (φ (ψ k)))
  have h2 : p.2 = (F.realise b (γ₂.hom x₀)).val := by
    have h1 := hγ₂ x₀ (fun k => x (ψ (φ₂ k)))
      (by rw [hx₀p]; exact hlim1.comp hφ₂.tendsto_atTop)
    exact tendsto_nhds_unique (hlim2.comp hφ₂.tendsto_atTop) h1
  -- Both automorphisms are the limit along points converging to `x₀`.
  have h3 : (F.realise b (γ.hom x₀)).val = (F.realise b (γ₂.hom x₀)).val := by
    obtain ⟨A, σ, hAσ⟩ := hA b hbV₀
    obtain ⟨z, hz⟩ := exists_fibreMap_eq F b p.1 hp1
    obtain ⟨j₀, w₀, hw₀, hψ₀⟩ := A.cover z
    have hw₀4 : w₀ ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff]
      linarith [mem_ball_zero_iff.1 hw₀]
    have hpΨ : Ψ (σ j₀) w₀ b = p.1 := by
      rw [← hAσ j₀ w₀ hw₀4, hψ₀]
      exact hz
    have happ : ∀ d ∈ V₀, ∃ z : (F.obj d).val.curve.C,
        (F.realise d z).val = Ψ (σ j₀) w₀ d := by
      intro d hd
      obtain ⟨A', σ', hAσ'⟩ := hA d hd
      have e' := hAσ' (σ'.symm (σ j₀)) w₀ hw₀4
      rw [Equiv.apply_symm_apply] at e'
      exact ⟨_, e'⟩
    choose z' hz' using fun k => happ (a (φ k)) (haV _)
    have hz'lim : Tendsto (fun k => (F.realise (a (φ k)) (z' k)).val) atTop
        (𝓝 (F.realise b x₀).val) := by
      rw [hx₀p, ← hpΨ]
      have h1 : ContinuousAt (fun q : ℂ × F.B => Ψ (σ j₀) q.1 q.2) (w₀, b) :=
        (hΨ _).continuousAt ((isOpen_ball.prod hV₀).mem_nhds ⟨hw₀4, hbV₀⟩)
      have h4 : Tendsto (fun k => (w₀, a (φ k))) atTop (𝓝 (w₀, b)) :=
        tendsto_const_nhds.prod_mk_nhds hac
      exact (h1.tendsto.comp h4).congr fun k => (hz' k).symm
    have h5 := (hγ x₀ z' hz'lim).comp (hψ.comp hφ₂).tendsto_atTop
    have h6 := hγ₂ x₀ (fun k => z' (ψ (φ₂ k))) (hz'lim.comp (hψ.comp hφ₂).tendsto_atTop)
    exact tendsto_nhds_unique h5 h6
  apply hout
  have hp : p = ((F.realise b x₀).val, (F.realise b (γ.hom x₀)).val) :=
    Prod.ext hx₀p.symm (h2.trans h3.symm)
  rw [hp]
  exact hgraph γ x₀

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Properness

end
