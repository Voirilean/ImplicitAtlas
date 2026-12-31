import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separated
import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts

/-! Comparison with a fixed target patch on the smooth locus, Pardon B.13.
Local classification is performed in a versal source patch. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g k : ℕ} (Q P : CurvePatch g k)

/-- The actual map on a fibre, before any passage to orbit spaces. -/
def CoversIso (a : Q.B) (b : P.B) (u : Q.T → P.T)
    (i : MarkedCurve.Iso (Q.obj a).val (P.obj b).val) : Prop :=
  ∀ x, u (Q.realise a x).val = (P.realise b (i.hom x)).val

/-- A finite family of holomorphic maps through the specified centre. In the
second clause the base is truncated, but no maps of fibres are identified. -/
def Classification (c : Q.B) (b : P.B) : Prop :=
  ∃ (B : Set P.B), B ∈ 𝓝 b ∧ ∃ (I : Type) (_ : Finite I)
      (f : I → Q.B → P.B) (u : I → Q.T → P.T) (w : I → P.T → Q.T),
    (∀ i, f i c = b ∧ ContMDiffAt 𝓘(ℂ, BaseModel g k) 𝓘(ℂ, BaseModel g k) ω (f i) c ∧
      (∀ t, Q.F.proj t = c →
        ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω (u i) t) ∧
      ∀ t, P.F.proj t = b →
        ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω (w i) t) ∧
    ∀ᶠ a in 𝓝 c,
      (∀ i, (∃ e, CoversIso Q P a (f i a) (u i) e) ∧
        ∀ x, w i (u i (Q.realise a x).val) = (Q.realise a x).val) ∧
      ∀ b' ∈ B, ∀ e : MarkedCurve.Iso (Q.obj a).val (P.obj b').val,
        ∃ i, f i a = b' ∧ CoversIso Q P a b' (u i) e

private theorem exclude (hg : stableRange g k) (hQ : VersalPatch Q)
    (hP : CurvePatchHolomorphic P) (c : Q.B) (b : P.B) (hne : Q.base c ≠ P.base b) :
    Classification Q P c b := by
  have hn := (Separation.isom_closed hg Q P hQ.1 hP).isOpen_compl.mem_nhds
    (show (c,b) ∈ {z : Q.B × P.B | Q.base z.1 = P.base z.2}ᶜ from hne)
  obtain ⟨U,hU,B,hB,hab⟩ := mem_nhds_prod_iff.mp hn
  refine ⟨B,hB,Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,fun i => i.elim, ?_⟩
  filter_upwards [hU] with a ha
  refine ⟨fun i => i.elim, ?_⟩
  intro y hy e
  apply False.elim
  apply hab (show (a,y) ∈ U ×ˢ B from ⟨ha,hy⟩)
  exact (DMcoarsePoint_eq (markedRelation g k) (Q.obj a) (P.obj y)).mpr
    (markedIso_iff_nonemptyIso.mpr ⟨e⟩)

/-- Shrinking on both sides discards precisely those group elements moving
our chosen centre. It does not discard ineffective stabilizers. -/
private theorem orbit_window (b : P.B) :
    ∃ B ∈ 𝓝 b, ∀ᶠ t in 𝓝 b, ∀ γ : P.G, γ • t ∈ B → γ • b = b := by
  letI := P.geom.base_hausdorff
  have single (γ : P.G) : ∃ B ∈ 𝓝 b, ∀ᶠ t in 𝓝 b, γ • t ∈ B → γ • b = b := by
    by_cases he : γ • b = b
    · exact ⟨univ,univ_mem,Eventually.of_forall fun _ _ => he⟩
    obtain ⟨A,B,hA,hB,hγ,hb,hd⟩ := t2_separation he
    refine ⟨B,hB.mem_nhds hb,?_⟩
    filter_upwards [(P.actB γ).continuous.continuousAt.eventually (hA.eventually_mem hγ)] with t ht
    exact fun h => (Set.disjoint_left.mp hd ht h).elim
  choose B hB hg using single
  refine ⟨⋂ γ, B γ, Filter.iInter_mem.mpr hB, ?_⟩
  filter_upwards [eventually_all.mpr hg] with t ht
  exact fun γ h => ht γ (mem_iInter.mp h γ)

set_option maxHeartbeats 800000 in
/-- Classify every isomorphism over a small target base by a finite family
of holomorphic maps, including their fibrewise inverses. -/
theorem classification (hg : stableRange g k) (hQ : VersalPatch Q)
    (hP : CurvePatchHolomorphic P) (c : Q.B) (b : P.B) : Classification Q P c b := by
  by_cases he : Q.base c = P.base b
  · obtain ⟨e⟩ : Nonempty (MarkedCurve.Iso (Q.obj c).val (P.obj b).val) :=
      markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (Q.obj c) (P.obj b)).mp he)
    obtain ⟨f,u,hc,hf,hs,ht,hfhol,_,huhol,hwhol,_,hiso⟩ := hQ.2 P hP c b e
    obtain ⟨B,hB,hwin⟩ := orbit_window P b
    let I := {γ : P.G // γ • b = b}
    refine ⟨B,hB,I,inferInstance,(fun i a => i.val • f a),(fun i t => i.val • u t),
      (fun i t => u.symm (i.val⁻¹ • t)),?_,?_⟩
    · intro i
      refine ⟨(congrArg (fun x : P.B => i.val • x) hf).trans i.property,
        (P.actB i.val _).comp c (hfhol.contMDiffAt (f.open_source.mem_nhds hc)),?_,?_⟩
      · intro t ht'
        have h : t ∈ u.source := by rw [hs]; exact show Q.F.proj t ∈ f.source from ht'.symm ▸ hc
        exact (P.actT i.val _).comp t (huhol.contMDiffAt (u.open_source.mem_nhds h))
      · intro t ht'
        have h : i.val⁻¹ • t ∈ u.target := by
          rw [ht, mem_preimage, P.equivariant, ht', inv_smul_eq_iff.mpr i.property.symm, ← hf]
          exact f.map_source hc
        exact (hwhol.contMDiffAt (u.open_target.mem_nhds h)).comp t (P.actT i.val⁻¹ t)
    · have hfc : Tendsto f (𝓝 c) (𝓝 b) := hf ▸ f.continuousAt hc
      filter_upwards [f.open_source.mem_nhds hc, hfc.eventually hwin] with a ha hγ
      obtain ⟨j,hj⟩ := hiso a ha
      constructor
      · intro i
        refine ⟨⟨j.trans (P.lift i.val (f a)), fun x => ?_⟩, fun x => ?_⟩
        · exact (congrArg (fun z : P.T => i.val • z) (hj x)).trans (P.transport i.val _ _)
        · rw [inv_smul_smul]
          apply u.left_inv
          rw [hs]; exact show Q.F.proj (Q.realise a x).val ∈ f.source from
            (Q.realise a x).property.symm ▸ ha
      · intro y hy l
        obtain ⟨γ,⟨hγy,hγl⟩,_⟩ := P.full (f a) y (j.symm.trans l)
        refine ⟨⟨γ,hγ γ (hγy.symm ▸ hy)⟩,hγy,fun x => ?_⟩
        change γ • u (Q.realise a x).val = _
        rw [hj, hγl]
        change (P.realise y (l.hom (j.hom.symm (j.hom x)))).val = _
        rw [j.hom.symm_apply_apply]
  · exact exclude Q P hg hQ hP c b he

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
