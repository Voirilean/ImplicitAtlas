import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness.Basic

/-!
# Fullness of a faithful finite group action near a nodal centre

Deligne–Mumford 1969, Theorem (1.11) (properness and unramifiedness of the isomorphism functor);
Pardon, arXiv:1309.2370v6, Definition 9.2.1(iv).

The argument of `Charts.Smooth.Assembly.Fullness`, with `isom_rigid` and `isom_proper` replaced by
their nodal versions `isom_rigid_nodal` and `isom_proper_nodal`. No assumption is made on the nodes
of the fibres of the family.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Assembly.Fullness

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness

/-- **Fullness near the centre (local form of `CurvePatch.full`).**  Let `F` be a family of stable
curves whose Kodaira–Spencer map is injective at `b`, carrying a holomorphic equivariant action of a finite group `G` fixing `b`, with lifts `lift γ b'`
of the group elements to isomorphisms of the fibres realising the action on the total space
(`transport`).  If the action is faithful on the central fibre and full there (every automorphism
`α` of `F_b` is induced by some `γ : G`, so `G ≅ Aut F_b`), there is an invariant open
neighbourhood `V ∋ b` such that every isomorphism `e : F_{b'} ≅ F_c` of fibres over `V` is induced
by a unique `γ : G`. -/
theorem full_near_centre_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    KSInjective F b →
    ∀ (G : Type) [Group G] [Finite G] [MulAction G F.B] [MulAction G F.T],
      (∀ γ : G, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (fun b' : F.B => γ • b')) →
      (∀ γ : G, ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (fun z : F.T => γ • z)) →
      (∀ (γ : G) (z : F.T), F.F.proj (γ • z) = γ • F.F.proj z) →
      (∀ γ : G, γ • b = b) →
      ∀ (lift : ∀ (γ : G) (b' : F.B), MarkedCurve.Iso (F.obj b').val (F.obj (γ • b')).val),
      (∀ (γ : G) (b' : F.B) (x : (F.obj b').val.curve.C),
        γ • (F.realise b' x).val = (F.realise (γ • b') ((lift γ b').hom x)).val) →
      (∀ γ : G, (∀ x : (F.obj b).val.curve.C, γ • (F.realise b x).val = (F.realise b x).val) → γ = 1) →
      (∀ α : MarkedCurve.Iso (F.obj b).val (F.obj b).val, ∃ γ : G,
        ∀ x : (F.obj b).val.curve.C, γ • (F.realise b x).val = (F.realise b (α.hom x)).val) →
    ∃ (V : Set F.B) (hV : IsOpen V) (hVb : b ∈ V) (hinv : ∀ γ : G, ∀ x ∈ V, γ • x ∈ V),
      ∀ b' ∈ V, ∀ c ∈ V, ∀ e : MarkedCurve.Iso (F.obj b').val (F.obj c).val,
        ∃! γ : G, γ • b' = c ∧
          ∀ x : (F.obj b').val.curve.C, γ • (F.realise b' x).val = (F.realise c (e.hom x)).val := by
  intro g n hg F b hksb G instG instFin instMB instMT hholB hholT hequiv hfixb lift
    htransport hfaithful hfull
  have hcontB : ∀ γ : G, Continuous (fun x : F.B => γ • x) := fun γ => (hholB γ).continuous
  have hcontT : ∀ γ : G, Continuous (fun z : F.T => γ • z) := fun γ => (hholT γ).continuous
  haveI : T2Space F.T := F.geom.total_hausdorff
  -- the rigid neighbourhood of the identity
  obtain ⟨V₁, hV₁open, hbV₁, W_rig, hWopen, hWdiag, hrigid⟩ := Node.IsomRigid.isom_rigid_nodal g n hg F b hksb
  -- group elements realising the central automorphisms
  choose gα hgα using hfull
  -- properness: isomorphisms of nearby fibres are captured by the `W α`
  obtain ⟨V₂, hV₂open, hbV₂, hproper⟩ :=
    Node.IsomProper.isom_proper_nodal g n hg F b
      (fun α => (fun p : F.T × F.T => (p.1, (gα α)⁻¹ • p.2)) ⁻¹' W_rig)
      (fun α => hWopen.preimage (continuous_id.prodMap (hcontT ((gα α)⁻¹))))
      (fun α x => by
        show ((F.realise b x).val, (gα α)⁻¹ • (F.realise b (α.hom x)).val) ∈ W_rig
        rw [(hgα α x).symm, inv_smul_smul]
        exact hWdiag x)
  -- the effective locus is open and contains `b`
  have hR : ∃ R : Set F.B, IsOpen R ∧ b ∈ R ∧ ∀ x ∈ R, ∀ η : G,
      (∀ y : (F.obj x).val.curve.C, η • (F.realise x y).val = (F.realise x y).val) → η = 1 := by
    refine ⟨⋂ η : G, {x : F.B | ∀ y : (F.obj x).val.curve.C,
        η • (F.realise x y).val = (F.realise x y).val}ᶜ ∪ {x : F.B | η = 1}, ?_, ?_, ?_⟩
    · exact isOpen_iInter_of_finite fun η =>
        ((isClosed_fixedFibre F _ (hcontT η)).isOpen_compl).union (by
          by_cases h : η = 1
          · have : ({x : F.B | η = 1} : Set F.B) = Set.univ := Set.ext fun x => by simp [h]
            rw [this]; exact isOpen_univ
          · have : ({x : F.B | η = 1} : Set F.B) = ∅ := Set.ext fun x => by simp [h]
            rw [this]; exact isOpen_empty)
    · rw [Set.mem_iInter]
      intro η
      by_cases h : η = 1
      · exact Or.inr h
      · exact Or.inl fun hb => h (hfaithful η hb)
    · intro x hx η htriv
      rw [Set.mem_iInter] at hx
      rcases hx η with h | h
      · exact absurd htriv h
      · exact h
  obtain ⟨R, hRopen, hbR, hRspec⟩ := hR
  -- the invariant neighbourhood
  obtain ⟨V, hVdef⟩ : ∃ V : Set F.B,
      V = ⋂ γ : G, (fun x : F.B => γ • x) ⁻¹' (V₁ ∩ V₂ ∩ R) := ⟨_, rfl⟩
  have hVmem : ∀ x, x ∈ V ↔ ∀ γ : G, γ • x ∈ V₁ ∩ V₂ ∩ R := by
    intro x
    rw [hVdef, Set.mem_iInter]
    exact Iff.rfl
  have hVN₀ : ∀ x ∈ V, x ∈ V₁ ∩ V₂ ∩ R := by
    intro x hx
    rw [hVmem] at hx
    have h1 := hx 1
    rwa [one_smul] at h1
  have hVopen : IsOpen V := by
    rw [hVdef]
    exact isOpen_iInter_of_finite fun γ =>
      ((hV₁open.inter hV₂open).inter hRopen).preimage (hcontB γ)
  have hbV : b ∈ V := by
    rw [hVmem]
    intro γ
    rw [hfixb γ]
    exact ⟨⟨hbV₁, hbV₂⟩, hbR⟩
  have hinv : ∀ γ : G, ∀ x ∈ V, γ • x ∈ V := by
    intro γ x hx
    rw [hVmem] at hx ⊢
    intro δ
    rw [← mul_smul]
    exact hx (δ * γ)
  refine ⟨V, hVopen, hbV, hinv, ?_⟩
  intro b' hb' c hc e
  -- existence
  obtain ⟨α, hα⟩ := hproper b' (hVN₀ b' hb').1.2 c (hVN₀ c hc).1.2 e
  have hα' : ∀ x, ((F.realise b' x).val, (gα α)⁻¹ • (F.realise c (e.hom x)).val) ∈ W_rig := hα
  have hc'V : (gα α)⁻¹ • c ∈ V := hinv _ _ hc
  have hgraph : ∀ x, ((F.realise b' x).val,
      (F.realise ((gα α)⁻¹ • c) ((e.trans (lift (gα α)⁻¹ c)).hom x)).val) ∈ W_rig := by
    intro x
    show ((F.realise b' x).val,
      (F.realise ((gα α)⁻¹ • c) ((lift (gα α)⁻¹ c).hom (e.hom x))).val) ∈ W_rig
    rw [← htransport (gα α)⁻¹ c (e.hom x)]
    exact hα' x
  obtain ⟨hb'c', hid⟩ := hrigid b' (hVN₀ b' hb').1.1 _ (hVN₀ _ hc'V).1.1 _ hgraph
  subst hb'c'
  have hinv' : ∀ x, (lift (gα α)⁻¹ c).hom (e.hom x) = x := fun x => realise_injective F (hid x)
  have key : ∀ x, (gα α)⁻¹ • (F.realise c (e.hom x)).val = (F.realise ((gα α)⁻¹ • c) x).val := by
    intro x
    rw [htransport (gα α)⁻¹ c (e.hom x), hinv' x]
  have hex : (gα α) • (gα α)⁻¹ • c = c ∧ ∀ x : (F.obj ((gα α)⁻¹ • c)).val.curve.C,
      (gα α) • (F.realise ((gα α)⁻¹ • c) x).val = (F.realise c (e.hom x)).val := by
    refine ⟨smul_inv_smul _ _, fun x => ?_⟩
    rw [← key x, smul_inv_smul]
  refine ⟨gα α, hex, ?_⟩
  -- uniqueness
  intro δ hδ
  have hη : ∀ x : (F.obj ((gα α)⁻¹ • c)).val.curve.C,
      (δ⁻¹ * gα α) • (F.realise ((gα α)⁻¹ • c) x).val = (F.realise ((gα α)⁻¹ • c) x).val := by
    intro x
    rw [mul_smul, hex.2 x, ← hδ.2 x, ← mul_smul, inv_mul_cancel, one_smul]
  exact inv_mul_eq_one.mp (hRspec _ (hVN₀ _ hb').2 (δ⁻¹ * gα α) hη)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Assembly.Fullness
