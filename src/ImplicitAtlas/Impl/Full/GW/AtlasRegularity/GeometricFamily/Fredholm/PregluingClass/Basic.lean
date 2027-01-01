import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass.Continuity
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic

/-! The preglued maps `g.u p` on nearby fibres represent the homology class `I.β`.
By `Continuity.exists_close_total_nhd`, the preglued family is continuous at the
central fibre; combining this with `ClassCollapse`, `ClassCloseMaps`, `ClassHomotopy`,
`ClassBiholo`, and uniqueness of the fundamental class from `ClassCollapseSurface`
shows that `(g.u p ∘ (g.D.norm p).ν)_* [C̃_p] = I.β` for `p` near `0`. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

private theorem homologyMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) (k : ℕ) (x : SingHom.Homology k A) :
    SingHom.homologyMap (g.comp f) k x =
      SingHom.homologyMap g k (SingHom.homologyMap f k x) := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rcases a with ⟨c, hc⟩
    change SingHom.relClass (SingHom.pushChain (g.comp f) k c) _ =
      SingHom.relClass (SingHom.pushChain g k (SingHom.pushChain f k c)) _
    congr 1
    have hcomp : (fun σ : SingHom.Simplex k A => (g.comp f).comp σ) =
        (fun τ => g.comp τ) ∘ (fun σ => f.comp σ) := by
      funext σ
      exact ContinuousMap.comp_assoc g f σ
    simp only [SingHom.pushChain, Finsupp.lmapDomain_apply, hcomp, Finsupp.mapDomain_comp]

/-- Every normalizing surface has a unique fundamental class. -/
private theorem isFundamentalClass_unique (S : NormalizingSurface)
    {c₁ c₂ : SingHom.Homology 2 S.carrier}
    (h₁ : IsFundamentalClass S c₁) (h₂ : IsFundamentalClass S c₂) : c₁ = c₂ := by
  have hSurf := ClassCollapseSurface.Basic.proved S
  have hsub : c₁ - c₂ = 0 := by
    apply hSurf.2.2 Set.univ (fun x => ⟨x, Set.mem_univ x, mem_connectedComponent⟩)
    intro p _
    have hEq : SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c₁ =
        SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c₂ :=
      hSurf.2.1 p (h₁ p) (h₂ p)
    rw [map_sub, hEq, sub_self]
  exact sub_eq_zero.mp hsub

/-- Continuity of `g.u p` on the fibre `g.D.C p`, descended from the normalization. -/
private theorem continuous_u {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) : Continuous (g.u p) := by
  have hreal : Continuous (fun z : (g.D.S.P.obj (g.D.base p)).val.curve.C =>
      g.u p (g.D.S.P.realise (g.D.base p) z)) := by
    refine (g.D.S.P.obj (g.D.base p)).val.curve.isQuotientMap.continuous_iff.mpr ?_
    have hUp : Continuous (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
      (hg.2.2.2.2.1.2.2 p hp).1.continuous
    have heq : (fun z => g.u p (g.D.S.P.realise (g.D.base p)
        ((g.D.S.P.obj (g.D.base p)).val.curve.ν z))) =
        fun z => g.u p ((g.D.norm p).ν (g.D.S.P.norm (g.D.base p) z)) := by
      funext z
      rw [g.D.S.P.descent (g.D.base p) z]
    change Continuous (fun z => g.u p (g.D.S.P.realise (g.D.base p)
        ((g.D.S.P.obj (g.D.base p)).val.curve.ν z)))
    rw [heq]
    exact hUp.comp (g.D.S.P.norm (g.D.base p)).continuous
  have heq : g.u p = (fun z => g.u p (g.D.S.P.realise (g.D.base p) z)) ∘
      (g.D.S.P.realise (g.D.base p)).symm := by
    funext q
    simp
  rw [heq]
  exact hreal.comp (g.D.S.P.realise (g.D.base p)).symm.continuous

/-- The central fibre `(P.obj s).val.curve` pushes its fundamental class to `I.β`
under `g.u 0 ∘ (P.realise s)`. -/
private theorem central_obj_pushes_class {I : Context} {g : G I} (hg : g.Good) :
    let P := g.D.S.P
    let b₀ := g.D.S.s
    have hb0 : g.D.base 0 = b₀ := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let f₀ : C((P.obj b₀).val.curve.C, I.X) :=
      ⟨fun z => g.u 0 ⟨(P.realise b₀ z).val, by
          show P.F.proj (P.realise b₀ z).val = g.D.base 0
          rw [hb0]; exact (P.realise b₀ z).property⟩, by
        have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact (continuous_u hg h0Ω).comp (Continuous.subtype_mk
          (continuous_subtype_val.comp (P.realise b₀).continuous) _)⟩
    ∀ c₀ : SingHom.Homology 2 (P.obj b₀).val.curve.surface.carrier,
      IsFundamentalClass (P.obj b₀).val.curve.surface c₀ →
      SingHom.homologyMap
        (f₀.comp ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩) 2 c₀ =
        I.β := by
  intro P b₀ hb0 f₀ c₀ hc₀
  have hrep : g.D.a.val.domain.curve.surface.PushesFundamentalClass
      (g.D.a.val.u ∘ g.D.a.val.domain.curve.ν) I.β := g.D.a.val.represents
  obtain ⟨hcontA, cA, hcA, hpushA⟩ := hrep
  -- `g.D.S.iso.lift` is a biholomorphism `addMarks.curve.N ≃ₘ^ω (P.obj b₀).val.curve.N`
  let φ : g.D.a.val.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (P.obj b₀).val.curve.surface.carrier := g.D.S.iso.lift
  let Φ : C(g.D.a.val.domain.curve.surface.carrier, (P.obj b₀).val.curve.surface.carrier) :=
    ⟨φ, φ.continuous⟩
  have hΦ_fund : IsFundamentalClass (P.obj b₀).val.curve.surface (SingHom.homologyMap Φ 2 cA) :=
    ClassBiholo.Basic.proved g.D.a.val.domain.curve.surface (P.obj b₀).val.curve.surface φ hcA
  have hc₀_eq : c₀ = SingHom.homologyMap Φ 2 cA :=
    isFundamentalClass_unique (P.obj b₀).val.curve.surface hc₀ hΦ_fund
  rw [hc₀_eq]
  trans SingHom.homologyMap
      ((f₀.comp ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩).comp Φ) 2 cA
  · exact (homologyMap_comp Φ
      (f₀.comp ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩) 2 cA).symm
  have hmap_eq :
      (f₀.comp ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩).comp Φ =
      ⟨g.D.a.val.u ∘ g.D.a.val.domain.curve.ν, hcontA⟩ := by
    ext z
    change g.u 0 ⟨(P.realise b₀ ((P.obj b₀).val.curve.ν (g.D.S.iso.lift z))).val, _⟩ =
      g.D.a.val.u (g.D.a.val.domain.curve.ν z)
    rw [hg.2.2.2.2.1.1 (P.realise b₀ ((P.obj b₀).val.curve.ν (g.D.S.iso.lift z))) _ rfl]
    change g.D.a.val.u (g.D.S.iso.hom.symm ((P.realise b₀).symm
      (P.realise b₀ ((P.obj b₀).val.curve.ν (g.D.S.iso.lift z))))) =
      g.D.a.val.u (g.D.a.val.domain.curve.ν z)
    rw [Homeomorph.symm_apply_apply, ← g.D.S.iso.hom_ν z, Equiv.symm_apply_apply]
    rfl
  rw [hmap_eq]
  exact hpushA

theorem proved : AtlasFamily.FredholmParts.PregluingClass := by
  intro I g hg
  set P := g.D.S.P
  set b₀ := g.D.S.s
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΩopen : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : g.D.base 0 = b₀ := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbaseCont : ContinuousOn g.D.base g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn
  -- Holomorphicity of `P` from `I.hol` and `g.D.S.fromAtlas`
  have hHolP : CurvePatchHolomorphic P := by
    obtain ⟨x, hx⟩ := g.D.S.fromAtlas
    change ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ω
      (fun z => ((P.geom.norm b).ν z).val)
    rw [show P = I.atlas.charts I.g (I.n + g.D.S.stab.ℓ) g.D.S.stab.range_ok x from hx]
    exact I.hol I.g (I.n + g.D.S.stab.ℓ) g.D.S.stab.range_ok x
  -- Open diagonal neighbourhood `N_X` in `I.X` guaranteeing homotopy
  obtain ⟨N_X, hN_open, hN_diag, hN_hom⟩ := ClassCloseMaps.Basic.proved I.M
  -- Open diagonal neighbourhood `U` in `P.T` guaranteeing `N_X`-closeness of `g.u`
  obtain ⟨U, hU_open, hU_diag, hU_close⟩ := exists_close_total_nhd hg hN_open hN_diag
  -- Open neighbourhood `V` of `b₀` in `P.B` with `U`-close collapse maps
  obtain ⟨V, hV_open, hb₀V, hV_coll⟩ :=
    ClassCollapse.Basic.proved P hHolP b₀ U hU_open hU_diag
  -- Pull back `V` along `g.D.base` into `𝓝 (0 : g.D.P)`
  have hnhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω ∧ g.D.base p ∈ V := by
    have h1 : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω := hΩopen.mem_nhds h0Ω
    have h2 : ∀ᶠ p in 𝓝 (0 : g.D.P), g.D.base p ∈ V :=
      (hbaseCont.continuousAt (hΩopen.mem_nhds h0Ω)) (hV_open.mem_nhds (hb0 ▸ hb₀V))
    exact h1.and h2
  -- Central continuous map `f₀` on `(P.obj b₀).val.curve.C`
  let f₀ : C((P.obj b₀).val.curve.C, I.X) :=
    ⟨fun z => g.u 0 ⟨(P.realise b₀ z).val, by
        show P.F.proj (P.realise b₀ z).val = g.D.base 0
        rw [hb0]; exact (P.realise b₀ z).property⟩,
      (continuous_u hg h0Ω).comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (P.realise b₀).continuous) fun z => by
          show P.F.proj (P.realise b₀ z).val = g.D.base 0
          rw [hb0]; exact (P.realise b₀ z).property)⟩
  filter_upwards [hnhds] with p ⟨hpΩ, hpV⟩
  set b := g.D.base p
  -- Continuity of `g.u p` on `g.D.C p`
  have hUp_cont : Continuous (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
    (hg.2.2.2.2.1.2.2 p hpΩ).1.continuous
  have hcont_p : Continuous (g.u p) := continuous_u hg hpΩ
  -- Collapse map `φ : (P.obj b).val.curve.C → (P.obj b₀).val.curve.C`
  obtain ⟨φ, hφ_close, hφ_fund⟩ := hV_coll b hpV
  -- Existence of fundamental class on `(P.obj b).val.curve.surface`
  obtain ⟨cb, hcb⟩ := (ClassCollapseSurface.Basic.proved (P.obj b).val.curve.surface).1
  obtain ⟨c₀, hc₀, hpush_eq⟩ := hφ_fund cb hcb
  -- Push `cb` along the biholomorphism `P.norm b` to `(g.D.norm p).surface`
  let ψ : (P.obj b).val.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (g.D.norm p).surface.carrier := P.norm b
  let Ψ : C((P.obj b).val.curve.surface.carrier, (g.D.norm p).surface.carrier) :=
    ⟨ψ, ψ.continuous⟩
  refine ⟨hUp_cont, SingHom.homologyMap Ψ 2 cb,
    ClassBiholo.Basic.proved (P.obj b).val.curve.surface (g.D.norm p).surface ψ hcb, ?_⟩
  -- Rewrite pushforward via `P.descent b`
  let νb : C((P.obj b).val.curve.surface.carrier, (P.obj b).val.curve.C) :=
    ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩
  let νb₀ : C((P.obj b₀).val.curve.surface.carrier, (P.obj b₀).val.curve.C) :=
    ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩
  let fp : C((P.obj b).val.curve.C, I.X) :=
    ⟨fun z => g.u p (P.realise b z), hcont_p.comp (P.realise b).continuous⟩
  have hcomp_eq :
      (⟨g.u p ∘ (g.D.norm p).ν, hUp_cont⟩ : C((g.D.norm p).surface.carrier, I.X)).comp Ψ =
      fp.comp νb := by
    ext z
    change g.u p ((g.D.norm p).ν (P.norm b z)) = g.u p (P.realise b ((P.obj b).val.curve.ν z))
    rw [P.descent b z]
  rw [← homologyMap_comp Ψ ⟨g.u p ∘ (g.D.norm p).ν, hUp_cont⟩ 2 cb, hcomp_eq]
  -- `fp.comp νb` and `(f₀.comp φ).comp νb` are pointwise `N_X`-close, hence homotopic
  have hhom_ν : ContinuousMap.Homotopic (fp.comp νb) ((f₀.comp φ).comp νb) := by
    refine hN_hom (fp.comp νb) ((f₀.comp φ).comp νb) fun z => ?_
    exact hU_close p hpΩ (P.realise b (νb z))
      ⟨(P.realise b₀ (φ (νb z))).val, by
        show P.F.proj (P.realise b₀ (φ (νb z))).val = g.D.base 0
        rw [hb0]; exact (P.realise b₀ (φ (νb z))).property⟩
      (hφ_close (νb z))
  trans SingHom.homologyMap ((f₀.comp φ).comp νb) 2 cb
  · exact ClassHomotopy.Basic.proved hhom_ν cb
  have hassoc : (f₀.comp φ).comp νb = f₀.comp (φ.comp νb) :=
    ContinuousMap.comp_assoc f₀ φ νb
  rw [hassoc, homologyMap_comp (φ.comp νb) f₀ 2 cb]
  trans SingHom.homologyMap f₀ 2 (SingHom.homologyMap νb₀ 2 c₀)
  · exact congrArg (SingHom.homologyMap f₀ 2) hpush_eq
  rw [← homologyMap_comp νb₀ f₀ 2 c₀]
  exact central_obj_pushes_class hg c₀ hc₀

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass.Basic
end
