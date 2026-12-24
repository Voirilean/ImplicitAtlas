import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas
import ImplicitAtlas.Specs.Full.WT.StableInput

/-! The classifying map of a versal holomorphic curve chart is open for the coarse topology of
the Deligne–Mumford space (Pardon arXiv:1309.2370v6, Def. 9.2.1; Deligne–Mumford 1969,
Prop. 1.5): two charts through isomorphic curves are locally identified. -/

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

open ImplicitAtlas.Full ImplicitAtlas.Full.DM
open scoped Manifold ContDiff Topology

/-- A set of isomorphism classes is open iff its preimage in every holomorphic chart is open. -/
theorem isOpen_dmTopology_iff (g n : ℕ) (U : Set (StableClasses g n)) :
    IsOpen[WT.dmTopology g n] U ↔
      ∀ Q : CurvePatch g n, WT.HolomorphicPatch Q → IsOpen[Q.topB] (Q.base ⁻¹' U) := by
  unfold WT.dmTopology
  rw [isOpen_iSup_iff]
  constructor
  · intro h Q hQ
    exact isOpen_coinduced.1 (h ⟨Q, hQ⟩)
  · intro h Q
    exact isOpen_coinduced.2 (h Q.1 Q.2)

/-- The classifying map of a holomorphic chart is continuous. -/
theorem continuous_dmTopology_base (g n : ℕ) (Q : CurvePatch g n) (hQ : WT.HolomorphicPatch Q) :
    @Continuous Q.B _ Q.topB (WT.dmTopology g n) Q.base := by
  letI := Q.topB
  letI := WT.dmTopology g n
  exact ⟨fun U hU => (isOpen_dmTopology_iff g n U).1 hU Q hQ⟩

/-- The classifying map of a versal chart is open. -/
theorem versalBase_isOpenMap (g n : ℕ) (P : CurvePatch g n) (hP : VersalPatch P) :
    @IsOpenMap P.B (StableClasses g n) P.topB (ImplicitAtlas.Full.WT.dmTopology g n) P.base := by
  letI := P.topB
  letI := WT.dmTopology g n
  intro U hU
  rw [isOpen_dmTopology_iff]
  intro Q hQ
  letI := Q.topB
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨b, hbU, hbc⟩
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.1 ((DMcoarsePoint_eq _ (P.obj b) (Q.obj c)).1 hbc)
  obtain ⟨f, u, hbf, hfb, -, -, -, hfs, -, -, -, hfib⟩ := hP.2 Q hQ b c e
  have hV : IsOpen (f.target ∩ f.symm ⁻¹' U) :=
    hfs.continuousOn.isOpen_inter_preimage f.open_target hU
  refine Filter.mem_of_superset (hV.mem_nhds ⟨?_, ?_⟩) ?_
  · rw [← hfb]
    exact f.map_source hbf
  · show f.symm c ∈ U
    rw [← hfb, f.left_inv hbf]
    exact hbU
  · rintro a ⟨ha, haU⟩
    obtain ⟨i, -⟩ := hfib (f.symm a) (f.map_target ha)
    refine ⟨f.symm a, haU, ?_⟩
    have h : P.base (f.symm a) = Q.base (f (f.symm a)) :=
      (DMcoarsePoint_eq _ (P.obj (f.symm a)) (Q.obj (f (f.symm a)))).2
        (markedIso_iff_nonemptyIso.2 ⟨i⟩)
    rwa [f.right_inv ha] at h

end ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
