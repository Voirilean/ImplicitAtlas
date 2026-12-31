import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Adapt
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Transport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Window

/-! Pardon, Appendix B.3. Assemble the two-sided tube with its common domains. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace Basic

/-- Shrink source and target together, enforcing symmetry on the target side. -/
lemma build (I : Context) (e : I.X → I.V → I.X)
    (h : letI := I.J.ac.manifold; Addition e) :
    ∃ T : AtlasFamily.Tube I, T.Good ∧ T.exp = e := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  letI := I.M.compact
  letI := I.M.hausdorff
  change Addition e at h
  let K := 𝓘(ℝ,I.V)
  let L := K.prod K
  let M := K.tangent
  obtain ⟨P,hP,hπ⟩ := transport h (fun x => I.J.ac.endo x) I.J.ac.sq I.J.smooth
  obtain ⟨g,hg⟩ := endpoints h (c := 0) zero_ne_one
  let E : I.TX → I.X := fun t => e t.1 t.2
  let F : I.TX → I.X × I.X := fun t => (t.1,E t)
  have hf : ends e 0 = F := by
    funext t
    simp only [ends,zero_smul,h.1,F,E]
  rw [hf] at hg
  let S₀ := interior {t : I.TX | ContMDiffAt M K ∞ E t ∧ g (F t) = t}
  have hs (x : I.X) : (⟨x,0⟩ : I.TX) ∈ S₀ :=
    mem_interior_iff_mem_nhds.mpr ((h.2.1 x).and (hg x).2.1)
  let R := fun q : I.X × I.X => smoothRatio P q ∧
    ∀ v, P q.2 q.1 (P q.1 q.2 v) = v ∧
      P q.1 q.2 (I.J.ac.endo q.1 v) = I.J.ac.endo q.2 (P q.1 q.2 v)
  let U := interior {q | ContMDiffAt L M ∞ g q ∧ F (g q) = q ∧ g q ∈ S₀ ∧ R q}
  have hu (x : I.X) : (x,x) ∈ U := by
    obtain ⟨hg',hl,hr⟩ := hg x
    have h0 : g (x,x) = ⟨x,0⟩ := by
      have H := hl.self_of_nhds
      simpa only [F,E,h.1] using H
    have hS : g (x,x) ∈ S₀ := by rw [h0]; exact hs x
    have hgr : ∀ᶠ z in 𝓝 (x,x), g z ∈ S₀ :=
      hg'.atPoint.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hS)
    exact mem_interior_iff_mem_nhds.mpr (hg'.and (hr.and (hgr.and (hπ x))))
  let O := U ∩ Prod.swap ⁻¹' U
  let S := S₀ ∩ F ⁻¹' O
  have hO : IsOpen O := isOpen_interior.inter (isOpen_interior.preimage continuous_swap)
  have hS₀ (t : I.TX) (ht : t ∈ S₀) : ContMDiffAt M K ∞ E t ∧ g (F t) = t :=
    by have H := interior_subset ht; exact H
  have hF : ContinuousOn F S₀ :=
    (FiberBundle.continuous_proj I.V (TangentSpace K)).continuousOn.prod
      (fun t ht => (hS₀ t ht).1.continuousAt.continuousWithinAt)
  have hT (q : I.X × I.X) (hq : q ∈ O) :
      ContMDiffAt L M ∞ g q ∧ F (g q) = q ∧ g q ∈ S₀ ∧ R q :=
    by have H := interior_subset hq.1; exact H
  let l := fun x y : I.X => (show I.V from (g (x,y)).2)
  have hlog (q : I.X × I.X) (hq : q ∈ O) : (⟨q.1,l q.1 q.2⟩ : I.TX) = g q := by
    have hp : (g q).1 = q.1 := congrArg Prod.fst (hT q hq).2.1
    exact congrArg (fun y : I.X => (⟨y,l q.1 q.2⟩ : I.TX)) hp.symm
  let T : AtlasFamily.Tube I := ⟨e,l,P,S,O⟩
  refine ⟨T,?_,rfl⟩
  refine ⟨hF.isOpen_inter_preimage isOpen_interior hO,hO,?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => (hS₀ t ht.1).1.contMDiffWithinAt
  · have h' : ContMDiffOn L M ∞ g O := fun q hq => (hT q hq).1.contMDiffWithinAt
    exact h'.congr hlog
  · intro p hp
    exact ((hT (pairOf p) hp).2.2.2.1 p rfl).contMDiffWithinAt
  · intro x
    refine ⟨⟨hs x,?_⟩,h.1 x,h.2.2 x,hP x⟩
    change (x,e x 0) ∈ O
    rw [h.1]
    exact ⟨hu x,hu x⟩
  · intro t ht
    refine ⟨ht.2,?_⟩
    exact congrArg (fun z : I.TX => (show I.V from z.2)) (hS₀ _ ht.1).2
  · intro x y hxy
    obtain ⟨_,he,hg',_,hr⟩ := hT (x,y) hxy
    refine ⟨⟨hxy.2,hxy.1⟩,?_,?_,hr⟩
    · change (⟨x,l x y⟩ : I.TX) ∈ S
      rw [show (⟨x,l x y⟩ : I.TX) = g (x,y) from hlog (x,y) hxy]
      exact ⟨hg',show F (g (x,y)) ∈ O by rw [he]; exact hxy⟩
    · change E ⟨x,l x y⟩ = y
      rw [show (⟨x,l x y⟩ : I.TX) = g (x,y) from hlog (x,y) hxy]
      exact congrArg Prod.snd he

/-- An adapted local addition, reversible complex transport, and common cutoff windows. -/
theorem proved : AtlasPlumbing.TubeProblem := by
  intro I a S h
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  letI := I.M.compact
  letI := I.M.hausdorff
  let f := fun i : Fin S.stab.ℓ =>
    S.center.map ⟨S.P.F.mark (Fin.natAdd I.n i) S.s,S.P.F.mark_section _ _⟩
  have hd : range f ⊆ S.stab.D.interior := by
    rintro _ ⟨i,rfl⟩
    exact h.choose_spec.2.2.1 i
  obtain ⟨e,he,ha⟩ := adapted (V := I.V) (X := I.X) S.stab.D.toCodimTwoSubmanifold (finite_range f) hd
  obtain ⟨T,hT,hTe⟩ := build I e he
  refine ⟨T,hT,?_,ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.windows hT⟩
  intro i
  change ∀ᶠ v in 𝓝 (0 : I.V), T.exp (f i) v ∈ S.stab.D.interior ↔ v ∈ S.stab.D.tangent (f i)
  rw [hTe]
  exact ha _ (mem_range_self i)

end Basic
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
