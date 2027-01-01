import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic

/-!
# Small exact solutions are points of the local moduli space

The homology class of a solution on a nearby fibre agrees with that of the central map: the
nearby fibre collapses onto the central one preserving the fundamental class, and the two maps
into the target are then uniformly close, hence homotopic. The stabilizing marks stay in the
incidence divisor, and in its interior, because they are tangent to it at a fixed point of the
target.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.GromovBubbling
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli
open AN EL DM AtlasFamily

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem homologyMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) (k : ℕ) (x : AN.SingHom.Homology k A) :
    AN.SingHom.homologyMap (g.comp f) k x =
      AN.SingHom.homologyMap g k (AN.SingHom.homologyMap f k x) := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rcases a with ⟨c, hc⟩
    change AN.SingHom.relClass (AN.SingHom.pushChain (g.comp f) k c) _ =
      AN.SingHom.relClass (AN.SingHom.pushChain g k (AN.SingHom.pushChain f k c)) _
    congr 1
    have hcomp : (fun σ : AN.SingHom.Simplex k A => (g.comp f).comp σ) =
        (fun τ => g.comp τ) ∘ (fun σ => f.comp σ) := by
      funext σ
      exact ContinuousMap.comp_assoc g f σ
    simp only [AN.SingHom.pushChain, Finsupp.lmapDomain_apply, hcomp, Finsupp.mapDomain_comp]

theorem fundamentalClass_unique (S : AN.NormalizingSurface)
    {c c' : AN.SingHom.Homology 2 S.carrier} (h : AN.IsFundamentalClass S c)
    (h' : AN.IsFundamentalClass S c') : c = c' := by
  obtain ⟨-, hsub, hz⟩ := ClassCollapseSurface.Basic.proved S
  refine sub_eq_zero.1 (hz univ (fun x => ⟨x, mem_univ _, mem_connectedComponent⟩) _
    (fun p _ => ?_))
  rw [map_sub, hsub p (h p) (h' p), sub_self]

/-- The sets contained in an open neighbourhood of a compact set form a neighbourhood of it for
the Hausdorff distance. -/
theorem nhds_subset_open {C X : Type} [TopologicalSpace C] [TopologicalSpace X]
    (gm : GraphMetric C X) {G O : Set (C × X)} (hG : IsCompact G) (hO : IsOpen O) (hGO : G ⊆ O) :
    {A : Set (C × X) | A ⊆ O} ∈ @nhds (Set (C × X)) gm.hausdorffTopology G := by
  have hG' : @IsCompact (C × X)
      gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace G := by
    rw [gm.compatible]; exact hG
  have hO' : @IsOpen (C × X)
      gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace O := by
    rw [gm.compatible]; exact hO
  letI := gm.metric
  obtain ⟨δ, hδ, hsub⟩ := hG'.exists_thickening_subset_open hO' hGO
  letI := gm.setPseudoEMetric
  change {A : Set (C × X) | A ⊆ O} ∈
    @nhds (Set (C × X)) gm.setPseudoEMetric.toUniformSpace.toTopologicalSpace G
  refine mem_of_superset (EMetric.ball_mem_nhds G (ENNReal.ofReal_pos.2 hδ)) ?_
  intro A hA y hy
  apply hsub
  have h1 : EMetric.hausdorffEdist A G < ENNReal.ofReal δ := hA
  obtain ⟨z, hz, hyz⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hy h1
  exact Metric.mem_thickening_iff.2 ⟨z, hz, edist_lt_ofReal.1 hyz⟩

section Slices

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

theorem continuous_of_isSmooth (s : S.P.B) (u : S.P.F.fibre s → X)
    (h : (S.P.geom.norm s).IsSmooth 𝓘(ℝ,V) u) : Continuous u := by
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  have hq : IsQuotientMap (S.P.geom.norm s).ν :=
    ((S.P.geom.norm s).continuous.isClosedMap).isQuotientMap (S.P.geom.norm s).continuous
      (S.P.geom.norm s).onto
  exact hq.continuous_iff.2 (ContMDiff.continuous h)

/-- Near the centre, smooth maps on nearby fibres carry the class `β`. -/
theorem class_near (hol : atlas.Holomorphic) (hc : S.center.IsModuliPoint S.input) :
    ∃ N ∈ 𝓝 S.center, ∃ B₀ : Set S.P.B, IsOpen B₀ ∧ S.s ∈ B₀ ∧
      ∀ t ∈ N, t.base ∈ B₀ → (S.P.geom.norm t.base).IsSmooth 𝓘(ℝ,V) t.map →
        (S.P.geom.norm t.base).surface.PushesFundamentalClass
          (fun z => t.map ((S.P.geom.norm t.base).ν z)) β := by
  have hP : CurvePatchHolomorphic S.P := by
    obtain ⟨x, hx⟩ := S.fromAtlas
    rw [hx]
    exact fun b => hol g (n + S.stab.ℓ) S.stab.range_ok x b
  obtain ⟨-, hsm0, hpush, -⟩ := hc
  obtain ⟨hf0, c', hc', hβ⟩ := hpush
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  haveI : LocallyCompactSpace S.P.T :=
    ChartedSpace.locallyCompactSpace (TotalModel g (n + S.stab.ℓ)) S.P.T
  let u : S.P.F.fibre S.s → X := S.center.map
  have hu : Continuous u := continuous_of_isSmooth S _ _ hsm0
  haveI : CompactSpace (S.P.F.fibre S.s) :=
    isCompact_iff_compactSpace.1 (S.P.proper {S.s} isCompact_singleton)
  obtain ⟨NX, hNXo, hNXd, hNX⟩ := ClassCloseMaps.Basic.proved M
  let Z : Set (S.P.T × S.P.T) := Prod.map Subtype.val Subtype.val ''
    {q : S.P.F.fibre S.s × S.P.F.fibre S.s | (u q.1, u q.2) ∉ NX}
  have hZc : IsCompact Z :=
    ((hNXo.isClosed_compl.preimage
      ((hu.comp continuous_fst).prod_mk (hu.comp continuous_snd))).isCompact).image
      (continuous_subtype_val.prodMap continuous_subtype_val)
  have hZd : Z ⊆ (diagonal S.P.T)ᶜ := by
    rintro _ ⟨⟨c1, c2⟩, h, rfl⟩ hd
    obtain rfl : c1 = c2 := Subtype.ext hd
    exact h (hNXd (show (u c1, u c1) ∈ diagonal X from rfl))
  obtain ⟨L, hL, hZL, hLd⟩ := exists_compact_between hZc isClosed_diagonal.isOpen_compl hZd
  have hUd : diagonal S.P.T ⊆ Lᶜ := fun p hp hpL => hLd hpL hp
  have hcl : ∀ c1 c2 : S.P.F.fibre S.s, (c1.val, c2.val) ∈ closure Lᶜ → (u c1, u c2) ∈ NX := by
    intro c1 c2 h
    by_contra hne
    rw [closure_compl] at h
    exact h (hZL ⟨(c1, c2), hne, rfl⟩)
  obtain ⟨B₀, hB₀, hsB, hcol⟩ :=
    ClassCollapse.Basic.proved S.P hP S.s Lᶜ hL.isClosed.isOpen_compl hUd
  let O : Set (S.P.T × X) :=
    {p | ∀ c : S.P.F.fibre S.s, (p.1, c.val) ∈ closure Lᶜ → (p.2, u c) ∈ NX}
  have hO : IsOpen O := by
    have hK : IsClosed {q : (S.P.T × X) × S.P.F.fibre S.s |
        (q.1.1, q.2.val) ∈ closure Lᶜ ∧ (q.1.2, u q.2) ∉ NX} :=
      (isClosed_closure.preimage ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_subtype_val.comp continuous_snd))).inter
        (hNXo.isClosed_compl.preimage ((continuous_snd.comp continuous_fst).prod_mk
          (hu.comp continuous_snd)))
    have h := (isClosedMap_fst_of_compactSpace _ hK).isOpen_compl
    convert h using 1
    ext p
    constructor
    · rintro hp ⟨⟨q, c⟩, ⟨h1, h2⟩, rfl⟩
      exact h2 (hp c h1)
    · intro hp c h1
      by_contra h2
      exact hp ⟨(p, c), ⟨h1, h2⟩, rfl⟩
  have hGc : IsCompact S.center.graph :=
    show IsCompact (range fun c : S.P.F.fibre S.s => (c.val, u c)) from
      isCompact_range (continuous_subtype_val.prod_mk hu)
  have hGO : S.center.graph ⊆ O := by
    rintro _ ⟨c, rfl⟩ c'' h
    exact hcl c c'' h
  have hN : {t : GWTuple S.input | t.graph ⊆ O} ∈ 𝓝 S.center := by
    letI := S.metric.hausdorffTopology
    exact (GWTuple.continuous_graph S.input).continuousAt.preimage_mem_nhds
      (nhds_subset_open S.metric hGc hO hGO)
  refine ⟨_, hN, B₀, hB₀, hsB, fun t ht htB hsm => ?_⟩
  obtain ⟨φ, hφU, hφc⟩ := hcol t.base htB
  let v : S.P.F.fibre t.base → X := t.map
  have hv : Continuous v := continuous_of_isSmooth S _ _ hsm
  let Ob := (S.P.obj t.base).val.curve
  let Os := (S.P.obj S.s).val.curve
  obtain ⟨cb, hcb⟩ := ClassCollapseSurfaceExist.Basic.proved Ob.surface
  obtain ⟨c0, hc0, hpush0⟩ := hφc cb hcb
  let db : C(Ob.N, (S.P.geom.norm t.base).surface.carrier) :=
    ⟨S.P.norm t.base, (S.P.norm t.base).continuous⟩
  let ds : C(Os.N, (S.P.geom.norm S.s).surface.carrier) :=
    ⟨S.P.norm S.s, (S.P.norm S.s).continuous⟩
  have hfb : AN.IsFundamentalClass (S.P.geom.norm t.base).surface
      (AN.SingHom.homologyMap db 2 cb) :=
    ClassBiholo.Basic.proved Ob.surface (S.P.geom.norm t.base).surface (S.P.norm t.base) hcb
  have hfs : AN.IsFundamentalClass (S.P.geom.norm S.s).surface
      (AN.SingHom.homologyMap ds 2 c0) :=
    ClassBiholo.Basic.proved Os.surface (S.P.geom.norm S.s).surface (S.P.norm S.s) hc0
  have huniq : AN.SingHom.homologyMap ds 2 c0 = c' := fundamentalClass_unique _ hfs hc'
  let vν : C((S.P.geom.norm t.base).surface.carrier, X) :=
    ⟨fun z => v ((S.P.geom.norm t.base).ν z), hv.comp (S.P.geom.norm t.base).continuous⟩
  let uν : C((S.P.geom.norm S.s).surface.carrier, X) :=
    ⟨fun z => u ((S.P.geom.norm S.s).ν z), hu.comp (S.P.geom.norm S.s).continuous⟩
  have huβ : AN.SingHom.homologyMap uν 2 c' = β := hβ
  let νb : C(Ob.N, Ob.C) := ⟨Ob.ν, Ob.isQuotientMap.continuous⟩
  let νs : C(Os.N, Os.C) := ⟨Os.ν, Os.isQuotientMap.continuous⟩
  let g1 : C(Ob.C, X) :=
    ⟨fun y => v (S.P.realise t.base y), hv.comp (S.P.realise t.base).continuous⟩
  let g2 : C(Os.C, X) :=
    ⟨fun y => u (S.P.realise S.s y), hu.comp (S.P.realise S.s).continuous⟩
  have hclose : ∀ z : Ob.N, ((g1.comp νb) z, (g2.comp (φ.comp νb)) z) ∈ NX := by
    intro z
    have h : ((S.P.realise t.base (Ob.ν z)).val, v (S.P.realise t.base (Ob.ν z))) ∈ O :=
      ht ⟨S.P.realise t.base (Ob.ν z), rfl⟩
    exact h _ (subset_closure (hφU (Ob.ν z)))
  have hhom : AN.SingHom.homologyMap (g1.comp νb) 2 cb =
      AN.SingHom.homologyMap (g2.comp (φ.comp νb)) 2 cb :=
    ClassHomotopy.Basic.proved (hNX (g1.comp νb) (g2.comp (φ.comp νb)) hclose) cb
  have e1 : vν.comp db = g1.comp νb := by
    ext z
    change v ((S.P.geom.norm t.base).ν (S.P.norm t.base z)) = v (S.P.realise t.base (Ob.ν z))
    rw [S.P.descent]
  have e2 : uν.comp ds = g2.comp νs := by
    ext z
    change u ((S.P.geom.norm S.s).ν (S.P.norm S.s z)) = u (S.P.realise S.s (Os.ν z))
    rw [S.P.descent]
  have hpush1 : AN.SingHom.homologyMap (φ.comp νb) 2 cb = AN.SingHom.homologyMap νs 2 c0 :=
    hpush0
  refine ⟨vν.continuous, AN.SingHom.homologyMap db 2 cb, hfb, ?_⟩
  change AN.SingHom.homologyMap vν 2 (AN.SingHom.homologyMap db 2 cb) = β
  calc AN.SingHom.homologyMap vν 2 (AN.SingHom.homologyMap db 2 cb)
      = AN.SingHom.homologyMap (vν.comp db) 2 cb := (homologyMap_comp db vν 2 cb).symm
    _ = AN.SingHom.homologyMap (g2.comp (φ.comp νb)) 2 cb := by rw [e1]; exact hhom
    _ = AN.SingHom.homologyMap g2 2 (AN.SingHom.homologyMap (φ.comp νb) 2 cb) :=
        homologyMap_comp (φ.comp νb) g2 2 cb
    _ = AN.SingHom.homologyMap g2 2 (AN.SingHom.homologyMap νs 2 c0) :=
        congrArg (AN.SingHom.homologyMap g2 2) hpush1
    _ = AN.SingHom.homologyMap (g2.comp νs) 2 c0 := (homologyMap_comp νs g2 2 c0).symm
    _ = AN.SingHom.homologyMap uν 2 (AN.SingHom.homologyMap ds 2 c0) := by
        rw [← e2]; exact homologyMap_comp ds uν 2 c0
    _ = β := (congrArg (AN.SingHom.homologyMap uν 2) huniq).trans huβ

end Slices

variable {I : Context} {g : G I} (w : W g)

/-- The stabilizing marks of a small solution stay in the interior of the incidence divisor. -/
theorem tips (hg : g.Good) (hw : w.Good) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r → ξ ∈ w.dom p →
      ∀ i : Fin g.D.S.stab.ℓ, (w.tuple p ξ).map (g.tip p i) ∈ g.D.S.stab.D.interior := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨hD, hcore, -, -, hpre, -⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, hk, -, -, -, hΩ, h0, -⟩ := hD
  obtain ⟨-, -, -, -, ⟨C, r0, hC, -, hE⟩, hev⟩ := hw
  have key : ∀ i : Fin g.D.S.stab.ℓ, ∃ ρ > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      ‖ξ‖ ≤ ρ → ξ ∈ w.dom p → (w.tuple p ξ).map (g.tip p i) ∈ g.D.S.stab.D.interior := by
    intro i
    have hmem : g.tip 0 i ∈ g.c.disks 0 1 := by
      refine (hcore.2 0 h0).2.1 ?_
      rintro ⟨j, z, ⟨h1, h2, h3⟩, hz⟩
      have he : Real.exp (-1/4 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      exact (hcore.2 0 h0).2.2.2.2.2.2.2 (Fin.natAdd I.n i)
        ⟨j, z, ⟨h1, h2.trans_le he, h3.trans_le he⟩, hz⟩
    obtain ⟨k, z, hz, hzi⟩ := hmem
    have hz2 : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz
    have htip : ∀ p ∈ g.D.Ω, g.c.pos p k z = g.tip p i := by
      intro p hp
      apply Subtype.ext
      exact ((hcore.2 p hp).2.2.2.2.2.2.1 k z hz2 (Fin.natAdd I.n i)).2
        (congrArg Subtype.val hzi)
    have hx : ∀ p ∈ g.D.Ω, g.u p (g.tip p i) = g.u 0 (g.tip 0 i) := by
      intro p hp
      have h1 := (hpre.2.2 p hp).2.1 k z hz2
      rwa [htip p hp, hzi] at h1
    have hv : ∀ᶠ v : I.V in 𝓝 0,
        (g.tube.exp (g.u 0 (g.tip 0 i)) v ∈ g.D.S.stab.D.interior ↔
          v ∈ g.D.S.stab.D.tangent (g.u 0 (g.tip 0 i))) := (hpre.2.2 0 h0).2.2.1 i
    obtain ⟨δ, hδ, hv⟩ := Metric.eventually_nhds_iff.1 hv
    let Lk : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.frame k z).symm.toLinearMap
    refine ⟨δ / (‖Lk‖ * C + 1), div_pos hδ (by positivity), ?_⟩
    filter_upwards [hE, hev, hΩ.mem_nhds h0] with p hEp hsp hp ξ hξ hdom
    have hbd := (hEp ξ).2.2.1 k z hz 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at hbd
    have hfld : w.fld p ξ (g.tip p i) = Lk (g.coreField p (w.fld p ξ) k z) := by
      rw [← htip p hp]
      exact ((g.frame k z).symm_apply_apply _).symm
    have hsmall : ‖w.fld p ξ (g.tip p i)‖ < δ := by
      rw [hfld]
      calc ‖Lk (g.coreField p (w.fld p ξ) k z)‖ ≤ ‖Lk‖ * (C * ‖ξ‖) :=
            (Lk.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbd (norm_nonneg _))
        _ ≤ (‖Lk‖ * C) * (δ / (‖Lk‖ * C + 1)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hξ (by positivity)
        _ < δ := by
            have h : 0 < ‖Lk‖ * C + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ h]
            nlinarith
    have htan := (hsp.1.2.2.1 ξ).1 i
    change g.tube.exp (g.u p (g.tip p i)) (w.fld p ξ (g.tip p i)) ∈ g.D.S.stab.D.interior
    rw [hx p hp] at htan ⊢
    exact (hv (by rwa [dist_zero_right])).2 htan
  choose ρ hρ hρev using key
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, r ≤ ρ i :=
    eventually_all.2 fun i => Eventually.filter_mono nhdsWithin_le_nhds (Iic_mem_nhds (hρ i))
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, ?_⟩
  filter_upwards [eventually_all.2 hρev] with p hp ξ hξ hdom i
  exact hp i ξ (hξ.trans (hr i)) hdom

/-- Small exact solutions are moduli points close to the centre, given that they are smooth
solutions of the equation and that their tuples converge to the central one. -/
theorem moduli (hg : g.Good) (hw : w.Good)
    (hR : ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ξ ∈ w.dom p → (w.f p).F ξ = 0 →
        letI := I.J.ac.manifold
        (g.D.norm p).IsSmooth 𝓘(ℝ,I.V) (w.tuple p ξ).map ∧
          ∀ hx, (w.tuple p ξ).Equation g.D.S.input hx)
    (hC : ∀ N ∈ 𝓝 g.D.S.center, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      ‖ξ‖ ≤ r → ξ ∈ w.dom p → (w.f p).F ξ = 0 → w.tuple p ξ ∈ N)
    (hc : g.D.S.center.IsModuliPoint g.D.S.input)
    (N : Set (GWTuple g.D.S.input)) (hN : N ∈ 𝓝 g.D.S.center) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r → ξ ∈ w.dom p →
      (w.f p).F ξ = 0 → (w.tuple p ξ).IsModuliPoint g.D.S.input ∧ w.tuple p ξ ∈ N := by
  obtain ⟨N1, hN1, B₀, hB₀, hsB, hcls⟩ := class_near g.D.S I.hol hc
  obtain ⟨rC, hrC, hCev⟩ := hC (N ∩ N1) (inter_mem hN hN1)
  obtain ⟨rR, hrR, hRev⟩ := hR
  obtain ⟨rT, hrT, hTev⟩ := tips w hg hw
  have hbase : ∀ᶠ p in 𝓝 (0 : g.D.P), g.D.base p ∈ B₀ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩ, h0, hb0, -, -, hb, -⟩ := hg.1
    exact (hb.continuousOn.continuousAt (hΩ.mem_nhds h0)).preimage_mem_nhds
      (hB₀.mem_nhds (by rw [hb0]; exact hsB))
  have hev := hw.2.2.2.2.2
  refine ⟨min rC (min rR rT), lt_min hrC (lt_min hrR hrT), ?_⟩
  filter_upwards [hCev, hRev, hTev, hbase, hev] with p hCp hRp hTp hbp hsp ξ hξ hdom hF
  have h1 := hCp ξ (hξ.trans (min_le_left _ _)) hdom hF
  have h2 := hRp ξ (hξ.trans ((min_le_right _ _).trans (min_le_left _ _))) hdom hF
  have h3 := hTp ξ (hξ.trans ((min_le_right _ _).trans (min_le_right _ _))) hdom
  obtain ⟨hx, hpts, -⟩ := hsp.2.1.1 ξ hdom
  exact ⟨⟨hx, h2.1, hcls _ h1.2 hbp h2.1, h3, fun i => (hpts i).2.1,
    fun i => (hpts i).2.2, h2.2 hx⟩, h1.1⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli
