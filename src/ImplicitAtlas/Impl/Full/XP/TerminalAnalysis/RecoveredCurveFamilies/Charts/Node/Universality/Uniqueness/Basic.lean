import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Basic

/-!
# Germ uniqueness of local classifying maps at a nodal fibre

Deligne–Mumford 1969, Theorem (1.11): two local classifications of a family at a stable curve
with nodes agree near the central point.  The rigidity theorem `isom_rigid_nodal` gives
neighbourhoods `V` of `b` and `W` of the diagonal of the central fibre; on the central fibre the
two lifts agree, so by properness they are `W`-close over a neighbourhood of `c`, and rigidity
applied to the composed fibre isomorphisms gives the equality.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Uniqueness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid
  (isom_rigid_nodal)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic
  (fibre_tube)

/-- Germ uniqueness of local classifying maps at a nodal fibre. -/
theorem classification_germ_unique_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧
        V ⊆ L₁.U ∩ L₂.U ∧ Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V) := by
  intro g n hg F b _ hKS Q c e L₁ L₂
  obtain ⟨V, hVo, hbV, W, hWo, hWd, hrig⟩ := isom_rigid_nodal g n hg F b hKS
  -- base points on which both classifications are defined and land in `V`
  obtain ⟨Ub, hUb⟩ : ∃ s : Set Q.B, s = (L₁.U ∩ L₁.f ⁻¹' V) ∩ (L₂.U ∩ L₂.f ⁻¹' V) := ⟨_, rfl⟩
  have hUbo : IsOpen Ub := by
    rw [hUb]
    exact (L₁.holBase.continuousOn.isOpen_inter_preimage L₁.isOpen hVo).inter
      (L₂.holBase.continuousOn.isOpen_inter_preimage L₂.isOpen hVo)
  have hcUb : c ∈ Ub := by
    rw [hUb]
    refine ⟨⟨L₁.mem, ?_⟩, ⟨L₂.mem, ?_⟩⟩
    · show L₁.f c ∈ V
      rw [L₁.base_eq]; exact hbV
    · show L₂.f c ∈ V
      rw [L₂.base_eq]; exact hbV
  -- points of the total space where the two lifts are `W`-close
  obtain ⟨G, hG⟩ : ∃ s : Set Q.T,
      s = Q.F.proj ⁻¹' Ub ∩ (fun q => (L₁.u q, L₂.u q)) ⁻¹' W := ⟨_, rfl⟩
  have hGo : IsOpen G := by
    rw [hG]
    have h1 : ContinuousOn L₁.u (Q.F.proj ⁻¹' Ub) :=
      L₁.holTotal.continuousOn.mono fun q hq => by
        have h : Q.F.proj q ∈ Ub := hq
        rw [hUb] at h
        exact h.1.1
    have h2 : ContinuousOn L₂.u (Q.F.proj ⁻¹' Ub) :=
      L₂.holTotal.continuousOn.mono fun q hq => by
        have h : Q.F.proj q ∈ Ub := hq
        rw [hUb] at h
        exact h.2.1
    exact (h1.prod h2).isOpen_inter_preimage (hUbo.preimage Q.F.proj_continuous) hWo
  have hGc : ∀ q, Q.F.proj q = c → q ∈ G := by
    intro q hq
    obtain ⟨y, hy⟩ := (Q.realise c).surjective ⟨q, hq⟩
    have h1 : (Q.realise c (e.hom (e.hom.symm y))).val = q := by
      rw [Equiv.apply_symm_apply, hy]
    have h2 := L₁.central (e.hom.symm y)
    have h3 := L₂.central (e.hom.symm y)
    rw [h1] at h2 h3
    rw [hG]
    refine ⟨show Q.F.proj q ∈ Ub by rw [hq]; exact hcUb, ?_⟩
    show (L₁.u q, L₂.u q) ∈ W
    rw [h2, h3]
    exact hWd _
  obtain ⟨V', hV'o, hcV', hV'G⟩ := fibre_tube Q c G hGo hGc
  -- the pointwise statement over `V' ∩ Ub`
  have key : ∀ a ∈ V' ∩ Ub, L₁.f a = L₂.f a ∧ ∀ q, Q.F.proj q = a → L₁.u q = L₂.u q := by
    rintro a ⟨haV', haUb⟩
    have ha := haUb
    rw [hUb] at ha
    obtain ⟨⟨ha1, hf1⟩, ⟨ha2, hf2⟩⟩ := ha
    obtain ⟨i₁, hi₁⟩ := L₁.fibre a ha1
    obtain ⟨i₂, hi₂⟩ := L₂.fibre a ha2
    have hclose : ∀ x, ((F.realise (L₁.f a) x).val,
        (F.realise (L₂.f a) ((i₁.symm.trans i₂).hom x)).val) ∈ W := by
      intro x
      have h1 := hi₁ (i₁.hom.symm x)
      rw [Equiv.apply_symm_apply] at h1
      have h2 := hi₂ (i₁.hom.symm x)
      have h3 : (i₁.symm.trans i₂).hom x = i₂.hom (i₁.hom.symm x) := rfl
      rw [h3, ← h1, ← h2]
      have h4 : (Q.realise a (i₁.hom.symm x)).val ∈ G := by
        refine hV'G _ ?_
        have h5 : Q.F.proj (Q.realise a (i₁.hom.symm x)).val = a :=
          (Q.realise a (i₁.hom.symm x)).property
        rw [h5]; exact haV'
      rw [hG] at h4
      exact h4.2
    have h := hrig (L₁.f a) hf1 (L₂.f a) hf2 (i₁.symm.trans i₂) hclose
    refine ⟨h.1, fun q hq => ?_⟩
    obtain ⟨y, hy⟩ := (Q.realise a).surjective ⟨q, hq⟩
    have hyv : (Q.realise a y).val = q := by rw [hy]
    have h1 := hi₁ y
    have h2 := hi₂ y
    rw [hyv] at h1 h2
    have h6 := h.2 (i₁.hom y)
    have h3 : (i₁.symm.trans i₂).hom (i₁.hom y) = i₂.hom y := by
      show i₂.hom (i₁.hom.symm (i₁.hom y)) = i₂.hom y
      rw [Equiv.symm_apply_apply]
    rw [h3] at h6
    rw [h1, h2, h6]
  refine ⟨V' ∩ Ub, hV'o.inter hUbo, ⟨hcV', hcUb⟩, ?_, fun a ha => (key a ha).1,
    fun q hq => (key _ hq).2 q rfl⟩
  intro a ha
  have h := ha.2
  rw [hUb] at h
  exact ⟨h.1.1, h.2.1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Uniqueness
