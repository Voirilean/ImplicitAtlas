import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Metrize
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Center
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Comparison

/-!
# Assembly of the decoding statement

The decoding statement follows from two facts about small exact solutions: their tuples are smooth
solutions of the equation, and they converge to the central one. Both are hypotheses here. The
remaining points are topological (metrizability of the slice, lifting a solution to the chosen
open set of moduli points) and algebraic (the trace inverts the reading of a solution, the section
is read off the obstruction coordinate, nodes of the glued curve are the unsmoothed parameters).

Regularity is concluded from surjectivity of the linearisation together with the absence of
automorphisms after the auxiliary marks have been forgotten.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Assemble
open AN EL DM AtlasFamily

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem nodes_empty_iff {g n : ℕ} {A B : MarkedCurve g n} (e : MarkedCurve.Iso A B) :
    A.curve.nodes = ∅ ↔ B.curve.nodes = ∅ := by
  simp only [Set.eq_empty_iff_forall_not_mem]
  constructor
  · intro h c hc
    obtain ⟨c', rfl⟩ := e.hom.surjective c
    exact h c' ((e.mem_nodes_iff c').1 hc)
  · intro h c hc
    exact h _ ((e.mem_nodes_iff c).2 hc)

/-- A fibre of the slice has no node exactly when every point of it is a smooth point of the
projection. -/
theorem obj_nodes_iff {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (S : Slice a) (b : S.P.B) :
    (S.P.obj b).val.curve.nodes = ∅ ↔
      ∀ q : S.P.F.fibre b, q.val ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
  constructor
  · intro h q
    by_contra hq
    obtain ⟨z, z', hne, h2⟩ := (S.P.geom.norm b).two_lifts q hq
    have key : ∀ y, (S.P.geom.norm b).ν y = q →
        S.P.realise b ((S.P.obj b).val.curve.ν ((S.P.norm b).symm y)) = q := by
      intro y hy
      rw [S.P.descent, (S.P.norm b).apply_symm_apply]
      exact hy
    have h1 := key z ((h2 z).2 (Or.inl rfl))
    have h3 := key z' ((h2 z').2 (Or.inr rfl))
    have hν := (S.P.realise b).injective (h1.trans h3.symm)
    have hmem : (S.P.obj b).val.curve.ν ((S.P.norm b).symm z) ∈ (S.P.obj b).val.curve.nodes :=
      ⟨_, _, fun he => hne ((S.P.norm b).symm.injective he), rfl, hν.symm⟩
    rw [h] at hmem
    exact hmem
  · intro h
    rw [Set.eq_empty_iff_forall_not_mem]
    rintro c ⟨y, y', hne, hy, hy'⟩
    have hν : (S.P.geom.norm b).ν (S.P.norm b y) = (S.P.geom.norm b).ν (S.P.norm b y') := by
      rw [← S.P.descent, ← S.P.descent, hy, hy']
    exact hne ((S.P.norm b).injective ((S.P.geom.norm b).unique_lift _ _ (h _) hν))

variable {I : Context} {g : G I} {w : W g}

theorem smooth_iff (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (t : g.D.S.Solutions)
    (ht : t.val.base = g.D.base p) (x : I.Mod) (h : g.D.S.Same t x) :
    x ∈ I.smooth ↔ ∀ i, p.1 i ≠ 0 := by
  obtain ⟨r, hr, e, -⟩ := h
  have hsm : x ∈ I.smooth ↔ r.val.domain.curve.nodes = ∅ := by
    constructor
    · rintro ⟨a, ha, hn⟩
      obtain ⟨f⟩ : Nonempty (ThickenedMap.Iso a.val r.val) := Quotient.exact (ha.trans hr.symm)
      exact (nodes_empty_iff f.hom).1 hn
    · exact fun hn => ⟨r, hr, hn⟩
  have hn := nodes_empty_iff e
  rw [ht] at hn
  have hreg : ∀ q : g.D.C p, q.val ∉ g.D.reg ↔ ∃ j, p.1 j = 0 ∧ q = g.c.pair p j 0 :=
    (hg.2.2.1.2 p hp).1
  rw [hsm, hn]
  refine (obj_nodes_iff g.D.S (g.D.base p)).trans ⟨fun h i hi => ?_, fun h q => ?_⟩
  · exact (hreg (g.c.pair p i 0)).2 ⟨i, hi, rfl⟩ (h _)
  · by_contra hq
    obtain ⟨j, hj, -⟩ := (hreg q).1 hq
    exact h j hj

open Classical in
/-- The trace of a tuple seen in the coordinates of the parameter `p`. -/
def traceCore (σ : Sites w) (p : g.D.P) (t : GWTuple g.D.S.input) : g.D.P × w.K :=
  if h : g.D.base p = t.base ∧ p ∈ g.D.Ω then
    let v := fun i =>
      let z := (σ.s.q i).val
      let q := g.c.pos p z.1 z.2
      let r : g.D.S.P.F.fibre t.base := ⟨q.val, Eq.trans q.property h.1⟩
      (σ.s.sub i).mkQ (g.tube.log (g.u p q) (t.map r))
    (p, σ.unpack (v, σ.s.small.mkQ (t.param - g.D.S.center.param)))
  else 0

theorem trace_eq (σ : Sites w) (y : ↥g.D.U) :
    σ.trace y = traceCore σ (g.D.inv y.val.val.base) y.val.val := by
  unfold Sites.trace traceCore
  rfl

theorem traceCore_tuple (hg : g.Good) (σ : Sites w) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (hev : ∀ z ξ, σ.ev p z ξ = w.fld p ξ (g.c.pos p z.val.1 z.val.2)) :
    traceCore σ p (w.tuple p ξ) = (p, σ.unpack (σ.obs p ξ)) := by
  have h : g.D.base p = (w.tuple p ξ).base ∧ p ∈ g.D.Ω := ⟨rfl, hp⟩
  unfold traceCore
  rw [dif_pos h]
  refine congrArg (fun z => (p, σ.unpack z)) (Prod.ext ?_ ?_)
  · funext i
    have htube : g.tube.Good := hg.2.2.2.1
    let q : g.D.C p := g.c.pos p (σ.s.q i).val.1 (σ.s.q i).val.2
    have hlog : g.tube.log (g.u p q) (g.tube.exp (g.u p q) (w.fld p ξ q)) = w.fld p ξ q :=
      (htube.2.2.2.2.2.2.1 ⟨g.u p q, w.fld p ξ q⟩ (hdom.2.2.1 q)).2
    exact congrArg (σ.s.sub i).mkQ (hlog.trans (hev (σ.s.q i) ξ).symm)
  · change σ.s.small.mkQ (g.D.S.center.param + w.coeff p ξ - g.D.S.center.param) =
      σ.s.small.mkQ (w.coeff p ξ)
    rw [add_sub_cancel_left]

/-- The centre of the slice has no automorphism: the marks of the incidence divisors may be
forgotten, and the forgotten map is regular by assumption. -/
theorem aut_trivial (hg : g.Good) : ∀ τ ∈ thickAut g.D.a.val, τ = Equiv.refl _ := by
  intro τ hτa
  have hcls : g.D.a.classOf = I.x := hg.1.1
  have hz : ∀ k : ↥I.B, k.1 ∉ I.A → g.D.a.val.param k = 0 := by
    intro k hk
    have h := I.zero k hk
    rw [← hcls] at h
    exact h
  have key : ∀ (x : I.Mod) (hx : x ∈ zeroLocus I.data I.β I.A I.B), g.D.a.classOf = x →
      forget I.stable x hx = StableThickened.classOf
        ⟨g.D.a.val.restrict I.ab hz, I.stable _ hz g.D.a.property⟩ := by
    rintro x hx rfl
    exact forget_mk I.stable g.D.a hz hx
  obtain ⟨a', ha', k, p, M, b, hb⟩ := I.lower
  obtain ⟨e⟩ : Nonempty (ThickenedMap.Iso a'.val (g.D.a.val.restrict I.ab hz)) :=
    Quotient.exact (ha'.trans (key I.x I.zero hcls))
  let f : MarkedCurve.Iso a'.val.domain g.D.a.val.domain := e.hom
  obtain ⟨⟨φ, hφ⟩, hmark, hu, hφφ⟩ := hτa
  let τ' : Equiv.Perm a'.val.domain.curve.C := (f.hom.trans τ).trans f.hom.symm
  have hback : ∀ z, f.hom (τ' z) = τ (f.hom z) := fun z => f.hom.apply_symm_apply _
  have hinv : ∀ y, f.hom.symm (g.D.a.val.domain.curve.ν y) =
      a'.val.domain.curve.ν (f.lift.symm y) := by
    intro y
    rw [Equiv.symm_apply_eq, f.hom_ν, f.lift.apply_symm_apply]
  have hτ' : τ' ∈ thickAut a'.val := by
    refine ⟨⟨(f.lift.trans φ).trans f.lift.symm, fun z => ?_⟩, fun j => ?_, fun z => ?_,
      fun i z => ?_⟩
    · change f.hom.symm (τ (f.hom (a'.val.domain.curve.ν z))) =
        a'.val.domain.curve.ν (f.lift.symm (φ (f.lift z)))
      rw [f.hom_ν, hφ, hinv]
    · change f.hom.symm (τ (f.hom (a'.val.domain.mark j))) = a'.val.domain.mark j
      rw [f.hom_mark, hmark, Equiv.symm_apply_eq, f.hom_mark]
    · exact (e.u_eq (τ' z)).trans ((congrArg g.D.a.val.u (hback z)).trans
        ((hu _).trans (e.u_eq z).symm))
    · exact (e.φ_eq i (τ' z)).trans ((congrArg (g.D.a.val.φ (inclEmb I.ab i)) (hback z)).trans
        ((hφφ (inclEmb I.ab i) _).trans (e.φ_eq i z).symm))
  have hrefl : τ' = Equiv.refl _ := (b.criterion.1 hb).2 τ' hτ'
  apply Equiv.ext
  intro x
  have h := hback (f.hom.symm x)
  rw [hrefl, Equiv.refl_apply, f.hom.apply_symm_apply] at h
  exact h.symm

set_option synthInstance.maxHeartbeats 400000 in
/-- The decoding statement, given regularity and convergence of small exact solutions. -/
theorem main
    (hR : ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
        ξ ∈ w.dom p → (w.f p).F ξ = 0 →
          letI := I.J.ac.manifold
          (g.D.norm p).IsSmooth 𝓘(ℝ,I.V) (w.tuple p ξ).map ∧
            ∀ hx, (w.tuple p ξ).Equation g.D.S.input hx)
    (hC : ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ N ∈ 𝓝 g.D.S.center, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
        ‖ξ‖ ≤ r → ξ ∈ w.dom p → (w.f p).F ξ = 0 → w.tuple p ξ ∈ N) :
    AtlasFamily.Decode := by
  intro I g w σ hg hw hI
  obtain ⟨-, hass, -, hUo, hOo, horig, heorig, hsame, -, -, -, -, hΩ, h0, -, -, hleft, -, -⟩ :=
    hg.1
  have hc : g.D.S.center.IsModuliPoint g.D.S.input := horig ▸ g.D.origin.val.property
  have hmemo : (⟨g.D.S.center, hc⟩ : g.D.S.Solutions) ∈ g.D.U := by
    have he : (⟨g.D.S.center, hc⟩ : g.D.S.Solutions) = g.D.origin.val := Subtype.ext horig.symm
    rw [he]
    exact g.D.origin.property
  have hW : {t : g.D.S.Solutions | t ∈ g.D.U ∧ ∀ b : StableThickened I.J I.β (FinFam I.data I.B),
      g.D.S.Same t b.classOf → ∀ e ∈ thickAut b.val, e = Equiv.refl _} ∈
        𝓝 (⟨g.D.S.center, hc⟩ : g.D.S.Solutions) :=
    Filter.inter_mem (hUo.mem_nhds hmemo)
      (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main.proved g.D.a g.D.S I.hol
        hass (aut_trivial hg) hc)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hW
  obtain ⟨N, hN, hNW⟩ := hW
  obtain ⟨r₁, hr₁, hev₁⟩ := Moduli.moduli w hg hw (hR I g w hg hw) (hC I g w hg hw) hc N hN
  have hlift : ∀ (p : g.D.P) (ξ : (w.f p).X), (w.tuple p ξ).IsModuliPoint g.D.S.input →
      w.tuple p ξ ∈ N → (w.read p ξ).val.val = w.tuple p ξ := by
    intro p ξ h1 h2
    have hmem := hNW (show (⟨w.tuple p ξ, h1⟩ : g.D.S.Solutions) ∈ Subtype.val ⁻¹' N from h2)
    have hex : ∃ y : ↥g.D.U, y.val.val = w.tuple p ξ := ⟨⟨_, hmem.1⟩, rfl⟩
    unfold W.read
    rw [dif_pos hex]
    exact hex.choose_spec
  have hmetr : TopologicalSpace.MetrizableSpace ↥g.D.U := by
    haveI : @T2Space I.Mod (I.τ I.B) := I.sep I.B
    letI : TopologicalSpace I.Mod := I.τ I.B
    haveI : T2Space ↥g.D.U := g.D.e.symm.t2Space
    haveI := g.D.a.val.domain.curve.connected
    obtain ⟨c⟩ := (inferInstance : Nonempty g.D.a.val.domain.curve.C)
    haveI : Nonempty I.X := ⟨g.D.a.val.u c⟩
    have hne : ∀ s, (g.D.S.input.family.fibre s).Nonempty := fun s => by
      haveI := (g.D.S.P.obj s).val.curve.connected
      obtain ⟨c'⟩ := (inferInstance : Nonempty (g.D.S.P.obj s).val.curve.C)
      exact ⟨(g.D.S.P.realise s c').val, (g.D.S.P.realise s c').property⟩
    exact Metrize.metrizable_solutions g.D.S.input g.D.S.P.hol.continuous hne g.D.U
  unfold Identified
  dsimp only
  refine ⟨hmetr, ⟨r₁, hr₁, ?_⟩, ?_⟩
  · filter_upwards [hev₁] with p h1 ξ hξ hn
    change ξ ∈ w.dom p ∧ (w.f p).F ξ = 0 at hn
    obtain ⟨hmod, hN'⟩ := h1 ξ hξ hn.1 hn.2
    exact hlift p ξ hmod hN'
  · obtain ⟨hσ, ⟨-, -, -, r₂, hr₂, hev₂⟩, -⟩ := hI
    obtain ⟨-, hright, hev₃⟩ := hσ
    haveI : TopologicalSpace.MetrizableSpace ↥g.D.U := hmetr
    have hread : (g.D.e (w.read 0 0)).val = I.x := by
      rw [Center.read_zero w hg hw]
      exact heorig
    have ht2 : T2Space ↥g.D.U := by
      haveI : @T2Space I.Mod (I.τ I.B) := I.sep I.B
      letI : TopologicalSpace I.Mod := I.τ I.B
      exact g.D.e.symm.t2Space
    have hfc : FirstCountableTopology ↥g.D.U := by
      letI := TopologicalSpace.metrizableSpaceMetric ↥g.D.U
      infer_instance
    refine ⟨hOo, hread, ht2, hfc, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
    filter_upwards [hev₁, hev₂, hev₃, hΩ.mem_nhds h0] with p h1 h2 h3 hp ξ hξ hn
    change ξ ∈ w.dom p ∧ (w.f p).F ξ = 0 at hn
    obtain ⟨hdom, hF⟩ := hn
    obtain ⟨hmod, hN'⟩ := h1 ξ (hξ.trans (min_le_left _ _)) hdom hF
    have hval : (w.read p ξ).val.val = w.tuple p ξ := hlift p ξ hmod hN'
    have hbase : (w.read p ξ).val.val.base = g.D.base p := by
      rw [hval]
      rfl
    change σ.trace (w.read p ξ) = (p, σ.L p ξ) ∧
      I.projection (g.D.e (w.read p ξ)).val = g.q (w.coeff 0 (σ.L p ξ).val) ∧
      ((g.D.e (w.read p ξ)).val ∈ I.smooth ↔ ∀ i, p.1 i ≠ 0) ∧
      (Function.Surjective (fderiv ℝ (w.f p).F ξ) → (g.D.e (w.read p ξ)).val ∈ I.regular)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [trace_eq, hbase, hleft hp, hval, traceCore_tuple hg σ hp hdom h3.1, h3.2 ξ]
    · have hadd : ∀ a b : g.D.S.E, g.q (a + b) = g.q a + g.q b := fun a b => by
        simp only [G.q, map_add]
      have hcenter : g.q g.D.S.center.param = 0 := by
        have h' := sectionDiff_from_slice I.data I.A I.B g.D.S (hsame g.D.origin)
        rw [horig, heorig] at h'
        have hx0 : sectionDiff (β := I.β) I.data I.A I.B I.x = 0 :=
          (Vertical.zero_iff I.data I.A I.B I.x).1 I.zero
        exact h'.trans hx0
      have hobs : σ.obs 0 (σ.L p ξ).val = σ.obs p ξ := by
        rw [h3.2 ξ]
        exact hright (mem_univ _)
      have hsm : w.coeff 0 (σ.L p ξ).val - w.coeff p ξ ∈ σ.s.small := by
        have h' := congrArg Prod.snd hobs
        change σ.s.small.mkQ (w.coeff 0 (σ.L p ξ).val) = σ.s.small.mkQ (w.coeff p ξ) at h'
        exact (Submodule.Quotient.eq _).1 h'
      have hq0 : g.q (w.coeff 0 (σ.L p ξ).val - w.coeff p ξ) = 0 := by
        have hm : g.D.S.coeff (w.coeff 0 (σ.L p ξ).val - w.coeff p ξ) ∈
            supported I.data I.A I.B := σ.s.le hsm
        unfold G.q
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hm, map_zero]
      have hL : g.q (w.coeff 0 (σ.L p ξ).val) = g.q (w.coeff p ξ) := by
        have h' := hadd (w.coeff 0 (σ.L p ξ).val - w.coeff p ξ) (w.coeff p ξ)
        rwa [sub_add_cancel, hq0, zero_add] at h'
      have h' := sectionDiff_from_slice I.data I.A I.B g.D.S (hsame (w.read p ξ))
      refine h'.symm.trans ?_
      change g.q (w.read p ξ).val.val.param = _
      rw [hval, hL]
      change g.q (g.D.S.center.param + w.coeff p ξ) = _
      rw [hadd, hcenter, zero_add]
    · exact smooth_iff hg hp (w.read p ξ).val hbase _ (hsame _)
    · intro hsurj
      obtain ⟨a₁, ha₁, k, p', M, b, hb⟩ :=
        h2 ξ (hξ.trans (min_le_right _ _)) hdom hF (w.read p ξ) hval hsurj
      have hmem := hNW (show (⟨w.tuple p ξ, hmod⟩ : g.D.S.Solutions) ∈ Subtype.val ⁻¹' N from hN')
      have heq : (w.read p ξ).val = ⟨w.tuple p ξ, hmod⟩ := Subtype.ext hval
      have haut : ∀ e ∈ thickAut a₁.val, e = Equiv.refl _ := by
        apply hmem.2 a₁
        rw [ha₁, ← heq]
        exact hsame _
      show ∃ a : StableThickened I.J I.β (FinFam I.data I.B),
        a.classOf = (g.D.e (w.read p ξ)).val ∧ Vertical.Regular a.val
      exact ⟨a₁, ha₁, k, p', M, b, b.criterion.2 ⟨hb, haut⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Assemble
