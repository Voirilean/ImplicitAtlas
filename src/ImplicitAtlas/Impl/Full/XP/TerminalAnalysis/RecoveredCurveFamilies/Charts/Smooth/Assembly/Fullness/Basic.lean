import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-!
# Fullness of a faithful finite group action near the centre (assembly)

Let `F` be a holomorphic family of smooth stable curves (all fibres node-free, Kodaira–Spencer
injective) carrying a holomorphic equivariant action of a finite group `G` fixing the base point
`b`.  Assume the action is *faithful* on the central fibre and *full* there: every automorphism
`α` of `F_b` is induced by some `γ ∈ G`, so `G ≅ Aut F_b` (this is the Deligne–Mumford picture
`Γ_α = Aut C_α`, Pardon, Def. 9.2.1(iv)).  Then some invariant open neighbourhood `V ∋ b` is a
*full* chart in the sense of `CurvePatch.full`: every isomorphism `e : F_{b'} ≅ F_c` of fibres
over points of `V` is induced by exactly one element of `G`.

## Proof

*Existence.*  Fix the rigid neighbourhood `W_rig` of the diagonal and `V₁ ∋ b` supplied by
`isom_rigid`, and for each central automorphism `α` choose `gα : G` realising `α` (`hfull`).
For every `α` the set `W α := (id × gα⁻¹)⁻¹ (W_rig)` is open and contains the graph of `α`
(because `gα⁻¹ • realise b (α x) = realise b x`), so `isom_proper` yields `V₂ ∋ b` such that the
graph of every isomorphism `e : F_{b'} ≅ F_c` (`b', c ∈ V₂`) lies in some `W α`.  For such `e`
the composite `e' := e ∘ lift (gα⁻¹) c : F_{b'} ≅ F_{gα⁻¹ • c}` has graph in `W_rig` (by the
transport identity), so `isom_rigid` forces `b' = gα⁻¹ • c` and `e' = id`; composing back with
`gα` gives `gα • b' = c` and `gα • realise b' x = realise c (e x)`.

*Uniqueness.*  For `η ∈ G` the locus `D η` of base points whose fibre is fixed pointwise by `η`
is closed (`isClosed_fixedFibre`: if `η` moves a realised point, continuity, Hausdorffness of the
total space and openness of the projection exhibit a whole neighbourhood of moved fibres).  Since
`G` is finite, the *effective locus* `R := ⋂_η (D η)ᶜ ∪ {η = 1}` is open, and faithfulness at `b`
says `b ∈ R`.  The invariant neighbourhood `V := ⋂_γ γ⁻¹ (V₁ ∩ V₂ ∩ R)` contains `b`, and two
elements `γ, δ` inducing the same `e` differ by `η := δ⁻¹γ ∈ D` over `b' ∈ V ⊆ R`, hence `η = 1`.

The universality hypothesis of the target is not needed for this argument; it enters only through
the mainline results `isom_proper` and `isom_rigid`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Basic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-- Realising points of the abstract curve and forgetting the fibre coercion is injective. -/
theorem realise_injective {g n : ℕ} (F : CurveFamilyData g n) {b : F.B} {x y : (F.obj b).val.curve.C}
    (h : (F.realise b x).val = (F.realise b y).val) : x = y :=
  (F.realise b).injective (Subtype.ext h)

/-- The set of base points whose fibre is fixed pointwise by a continuous self-map `γ` of the total
space is closed: if `γ` moves a realised point of the fibre over `x`, then `γ` moves a realised
point of every fibre over a neighbourhood of `x`.  (Separate the point from its image by disjoint
open sets, use continuity of `γ`, and push the resulting open set down by the open projection.) -/
theorem isClosed_fixedFibre {g n : ℕ} (F : CurveFamilyData g n) [T2Space F.T] (γ : F.T → F.T)
    (hγ : Continuous γ) :
    IsClosed {x : F.B | ∀ y : (F.obj x).val.curve.C, γ (F.realise x y).val = (F.realise x y).val} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_setOf_eq] at hx
  obtain ⟨y₀, h₀⟩ : ∃ y, γ (F.realise x y).val ≠ (F.realise x y).val := by
    by_contra hcon
    exact hx fun y => by
      by_contra hy
      exact hcon ⟨y, hy⟩
  obtain ⟨U, U', hUopen, hU'open, hzU, hηzU', hdisj⟩ := t2_separation (Ne.symm h₀)
  have hU₀open : IsOpen (γ ⁻¹' U') := hγ.isOpen_preimage U' hU'open
  have hzU₀ : (F.realise x y₀).val ∈ γ ⁻¹' U' := hηzU'
  refine ⟨F.F.proj '' (γ ⁻¹' U' ∩ U), ?_, proj_isOpenMap g n F _ (hU₀open.inter hUopen),
    ⟨_, ⟨hzU₀, hzU⟩, (F.realise x y₀).2⟩⟩
  intro x' hx'
  obtain ⟨z', hz', rfl⟩ := hx'
  rw [Set.mem_compl_iff, Set.mem_setOf_eq]
  have h1 : γ z' ∈ U' := hz'.1
  have hne : γ z' ≠ z' := by
    intro h
    rw [h] at h1
    exact Set.disjoint_left.mp hdisj hz'.2 h1
  have hz'fib : z' ∈ F.F.fibre (F.F.proj z') := Set.mem_preimage.mpr rfl
  obtain ⟨y, hy⟩ := (F.realise (F.F.proj z')).surjective ⟨z', hz'fib⟩
  intro hall
  have h2 : γ (F.realise (F.F.proj z') y).val = (F.realise (F.F.proj z') y).val := hall y
  simp only [hy] at h2
  exact hne h2

/-- **Fullness near the centre (local form of `CurvePatch.full`).**  Let `F` be a family of smooth
stable curves which is universal (`KSInjective`, `LocalClassification` existence and uniqueness),
carrying a holomorphic equivariant action of a finite group `G` fixing `b`, with lifts `lift γ b'`
of the group elements to isomorphisms of the fibres realising the action on the total space
(`transport`).  If the action is faithful on the central fibre and full there (every automorphism
`α` of `F_b` is induced by some `γ : G`, so `G ≅ Aut F_b`), there is an invariant open
neighbourhood `V ∋ b` such that every isomorphism `e : F_{b'} ≅ F_c` of fibres over `V` is induced
by a unique `γ : G`. -/
theorem full_near_centre :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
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
  intro g n hg F b hsmooth _huniv G instG instFin instMB instMT hholB hholT hequiv hfixb lift
    htransport hfaithful hfull
  have hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅ := fun x => (hsmooth x).2
  have hksb : KSInjective F b := (hsmooth b).1
  have hcontB : ∀ γ : G, Continuous (fun x : F.B => γ • x) := fun γ => (hholB γ).continuous
  have hcontT : ∀ γ : G, Continuous (fun z : F.T => γ • z) := fun γ => (hholT γ).continuous
  haveI : T2Space F.T := F.geom.total_hausdorff
  -- the rigid neighbourhood of the identity
  obtain ⟨V₁, hV₁open, hbV₁, W_rig, hWopen, hWdiag, hrigid⟩ := isom_rigid g n hg F b hnodes hksb
  -- group elements realising the central automorphisms
  choose gα hgα using hfull
  -- properness: isomorphisms of nearby fibres are captured by the `W α`
  obtain ⟨V₂, hV₂open, hbV₂, hproper⟩ :=
    isom_proper g n hg F b hnodes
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

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness

