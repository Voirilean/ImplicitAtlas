import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Straighten

/-! Compatible local product structures of the thickened equations (5.3.1) at an interior regular
point of the cylinder. -/

noncomputable section
open Bundle TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO glueO_old glueO_new resO_glueO nrmO_glueO glueO_res_nrm)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends
  (triv_famEq)

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
variable {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-! ### Product structures -/

/-- The product structure cut out of a straightening, for an abstract chart and equation. -/
theorem product_abstract {X Q A P N V : Type} [TopologicalSpace X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : PartialHomeomorph X Q) (W : Set X) (Z : Set (X × A)) (Reg : Set ↥Z) (F : Q × A → V)
    (T : PartialHomeomorph (Q × P) (V × N)) (jn : A →L[ℝ] P) (pn : P →L[ℝ] A)
    (hpj : ∀ a, pn (jn a) = a)
    (hdom : ∀ p ∈ T.source, p.1 ∈ c.target ∧ c.symm p.1 ∈ W)
    (hT : ∀ u a, (u, jn a) ∈ T.source → (T (u, jn a)).1 = F (u, a))
    (hF : ∀ u a, u ∈ c.target → c.symm u ∈ W → (F (u, a) = 0 ↔ (c.symm u, a) ∈ Z))
    (hsat : ∀ q ∈ T.source, ∀ t ∈ T.source, (T t).2 = (T q).2 → jn (pn q.2) = q.2 →
      jn (pn t.2) = t.2)
    (hopen : IsOpen Reg) (y : ↥Reg) (hys : y.val.val.1 ∈ c.source)
    (hy0 : (c y.val.val.1, jn y.val.val.2) = (0, 0)) (h0 : ((0 : Q), (0 : P)) ∈ T.source) :
    ∃ (M : Opens (V × ↥Reg)) (_ : ((0 : V), y) ∈ M) (ψ : C(M, X × A)),
      Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, (ψ z).1 ∈ W ∧ (ψ z).1 ∈ c.source) ∧
      (∀ z : M, F (c (ψ z).1, (ψ z).2) = z.val.1) ∧
      (∀ z : M, z.val.2.val.val.1 ∈ c.source ∧
        (c z.val.2.val.val.1, jn z.val.2.val.val.2) ∈ T.source ∧
        (c (ψ z).1, jn (ψ z).2) ∈ T.source ∧
        T (c (ψ z).1, jn (ψ z).2) =
          (z.val.1, (T (c z.val.2.val.val.1, jn z.val.2.val.val.2)).2)) := by
  classical
  let g : ↥Reg → Q × P :=
    fun w => (c w.val.val.1, jn w.val.val.2)
  have hw1 : Continuous fun w : ↥Reg => w.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hw2 : Continuous fun w : ↥Reg => w.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hgc : ContinuousOn g ((fun w : ↥Reg => w.val.val.1) ⁻¹' c.source) :=
    (c.continuousOn.comp hw1.continuousOn fun _ h => h).prod
      (jn.continuous.comp hw2).continuousOn
  let Sg : Set ↥Reg :=
    (fun w => w.val.val.1) ⁻¹' c.source ∩ g ⁻¹' T.source
  have hS : IsOpen Sg := hgc.isOpen_inter_preimage (c.open_source.preimage hw1) T.open_source
  let κ : ↥Reg → N := fun w => (T (g w)).2
  have hκ : ContinuousOn κ Sg :=
    continuous_snd.comp_continuousOn
      (T.continuousOn.comp (hgc.mono Set.inter_subset_left) fun _ h => h.2)
  have hgz : ∀ w ∈ Sg, T (g w) = (0, κ w) := by
    intro w hw
    refine Prod.ext ?_ rfl
    show (T (c w.val.val.1, jn w.val.val.2)).1 = 0
    rw [hT _ _ hw.2]
    have h1 : c.symm (c w.val.val.1) = w.val.val.1 := c.left_inv hw.1
    have h2 : c.symm (c w.val.val.1) ∈ W := (hdom _ hw.2).2
    refine (hF _ _ (c.map_source hw.1) h2).2 ?_
    rw [h1]
    exact w.val.property
  let K : Set (V × ↥Reg) := {z | z.2 ∈ Sg}
  have hK : IsOpen K := hS.preimage continuous_snd
  let h : V × ↥Reg → V × N := fun z => (z.1, κ z.2)
  have hh : ContinuousOn h K :=
    continuous_fst.continuousOn.prod (hκ.comp continuous_snd.continuousOn fun _ hz => hz)
  let M : Opens (V × ↥Reg) :=
    ⟨K ∩ h ⁻¹' T.target, hh.isOpen_inter_preimage hK T.open_target⟩
  let q : M → Q × P := fun z => T.symm (h z.val)
  have hqs : ∀ z : M, q z ∈ T.source := fun z => T.map_target z.2.2
  have hTq : ∀ z : M, T (q z) = (z.val.1, κ z.val.2) := fun z => T.right_inv z.2.2
  have hqc : Continuous q :=
    T.continuousOn_symm.comp_continuous (hh.comp_continuous continuous_subtype_val
      fun z => z.2.1) fun z => z.2.2
  have hgR : ∀ w : ↥Reg, jn (pn (g w).2) = (g w).2 := fun w => by
    show jn (pn (jn w.val.val.2)) = jn w.val.val.2
    rw [hpj]
  have hqR : ∀ z : M, jn (pn (q z).2) = (q z).2 := fun z =>
    hsat (g z.val.2) z.2.1.2 (q z) (hqs z) (by rw [hTq]) (hgR _)
  have hψc : Continuous fun z : M => (c.symm (q z).1, pn (q z).2) :=
    (c.continuousOn_symm.comp_continuous (continuous_fst.comp hqc)
      fun z => (hdom _ (hqs z)).1).prod_mk (pn.continuous.comp (continuous_snd.comp hqc))
  let ψ : C(M, X × A) := ⟨_, hψc⟩
  have hψq : ∀ z : M, (c (ψ z).1, jn (ψ z).2) = q z := by
    intro z
    refine Prod.ext ?_ (hqR z)
    exact c.right_inv (hdom _ (hqs z)).1
  have hψsrc : ∀ z : M, (ψ z).1 ∈ c.source := fun z => c.map_target (hdom _ (hqs z)).1
  have hrec : ∀ w ∈ Sg, (c.symm (g w).1, pn (g w).2) = w.val.val := by
    intro w hw
    exact Prod.ext (c.left_inv hw.1) (hpj _)
  have h0y : ((0 : V), y) ∈ M := by
    have hgy : g y = (0, 0) := hy0
    have hyS : y ∈ Sg := by
      refine ⟨hys, ?_⟩
      show g y ∈ T.source
      rw [hgy]
      exact h0
    refine ⟨hyS, ?_⟩
    show (0, κ y) ∈ T.target
    rw [← hgz y hyS]
    exact T.map_source hyS.2
  have hψinj : Function.Injective ψ := by
    intro z z' hz
    have h1 : q z = q z' := by rw [← hψq z, ← hψq z', hz]
    have h2 : (z.val.1, κ z.val.2) = (z'.val.1, κ z'.val.2) := by rw [← hTq, ← hTq, h1]
    have h3 : κ z.val.2 = κ z'.val.2 := (Prod.ext_iff.1 h2).2
    have h4 : g z.val.2 = g z'.val.2 := by
      apply T.injOn z.2.1.2 z'.2.1.2
      rw [hgz _ z.2.1, hgz _ z'.2.1, h3]
    have h5 : z.val.2 = z'.val.2 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← hrec _ z.2.1, ← hrec _ z'.2.1, h4]
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h2).1 h5)
  have hψo : IsOpenMap ψ := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    let gp : X × A → Q × P :=
      fun p => (c p.1, jn p.2)
    have hgp : ContinuousOn gp (Prod.fst ⁻¹' c.source) :=
      (c.continuousOn.comp continuous_fst.continuousOn fun _ h => h).prod
        (jn.continuous.comp continuous_snd).continuousOn
    let W1 : Set (X × A) :=
      Prod.fst ⁻¹' c.source ∩ gp ⁻¹' T.source
    have hW1 : IsOpen W1 :=
      hgp.isOpen_inter_preimage (c.open_source.preimage continuous_fst) T.open_source
    let h1 : X × A → V × N :=
      fun p => (0, (T (gp p)).2)
    have hh1 : ContinuousOn h1 W1 :=
      continuousOn_const.prod (continuous_snd.comp_continuousOn
        (T.continuousOn.comp (hgp.mono Set.inter_subset_left) fun _ h => h.2))
    let W2 : Set (X × A) := W1 ∩ h1 ⁻¹' T.target
    have hW2 : IsOpen W2 := hh1.isOpen_inter_preimage hW1 T.open_target
    let t : W2 → Q × P := fun p => T.symm (h1 p.val)
    have hts : ∀ p : W2, t p ∈ T.source := fun p => T.map_target p.2.2
    have hTt : ∀ p : W2, T (t p) = (0, (T (gp p.val)).2) := fun p => T.right_inv p.2.2
    have htR : ∀ p : W2, jn (pn (t p).2) = (t p).2 := fun p =>
      hsat (gp p.val) p.2.1.2 (t p) (hts p) (by rw [hTt]) (by
        show jn (pn (jn p.val.2)) = jn p.val.2
        rw [hpj])
    have htc : Continuous t :=
      T.continuousOn_symm.comp_continuous (hh1.comp_continuous continuous_subtype_val
        fun p => p.2.1) fun p => p.2.2
    have hz : ∀ p : W2, (c.symm (t p).1, pn (t p).2) ∈ Z := by
      intro p
      have h2 : F ((t p).1, pn (t p).2) = 0 := by
        have h3 : ((t p).1, jn (pn (t p).2)) = t p := Prod.ext rfl (htR p)
        rw [← hT _ _ (by rw [h3]; exact hts p), h3, hTt]
      exact (hF _ _ (hdom _ (hts p)).1 (hdom _ (hts p)).2).1 h2
    let wp : W2 → ↥Z := fun p => ⟨(c.symm (t p).1, pn (t p).2), hz p⟩
    have hwc : Continuous wp :=
      Continuous.subtype_mk
        ((c.continuousOn_symm.comp_continuous (continuous_fst.comp htc)
          fun p => (hdom _ (hts p)).1).prod_mk (pn.continuous.comp (continuous_snd.comp htc))) _
    let W3 : Set W2 := wp ⁻¹' Reg
    have hW3 : IsOpen W3 := hopen.preimage hwc
    let zp : W3 → V × ↥Reg := fun p =>
      ((T (gp p.val.val)).1, ⟨wp p.val, p.2⟩)
    have hzc : Continuous zp := by
      refine Continuous.prod_mk ?_ (Continuous.subtype_mk (hwc.comp continuous_subtype_val) _)
      exact continuous_fst.comp (T.continuousOn.comp_continuous
        (hgp.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun p => p.val.2.1.1) fun p => p.val.2.1.2)
    have hW4 : IsOpen
        (Subtype.val '' (Subtype.val '' (zp ⁻¹' ((M : Set _) ∩ O')) : Set W2)) :=
      hW2.isOpenMap_subtype_val _
        (hW3.isOpenMap_subtype_val _ ((M.2.inter hO').preimage hzc))
    have e : ψ '' (Subtype.val ⁻¹' O') =
        Subtype.val '' (Subtype.val '' (zp ⁻¹' ((M : Set _) ∩ O')) : Set W2) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hgψ : gp (ψ z) = q z := hψq z
        have hpW1 : ψ z ∈ W1 := by
          refine ⟨hψsrc z, ?_⟩
          show gp (ψ z) ∈ T.source
          rw [hgψ]
          exact hqs z
        have hh1ψ : h1 (ψ z) = T (g z.val.2) := by
          show (0, (T (gp (ψ z))).2) = T (g z.val.2)
          rw [hgψ, hTq, hgz _ z.2.1]
        have hpW2 : ψ z ∈ W2 := by
          refine ⟨hpW1, ?_⟩
          show h1 (ψ z) ∈ T.target
          rw [hh1ψ]
          exact T.map_source z.2.1.2
        let p2 : W2 := ⟨ψ z, hpW2⟩
        have ht : t p2 = g z.val.2 := by
          show T.symm (h1 (ψ z)) = g z.val.2
          rw [hh1ψ, T.left_inv z.2.1.2]
        have hwp : (wp p2).val = z.val.2.val.val := by
          show (c.symm (t p2).1, pn (t p2).2) = z.val.2.val.val
          rw [ht]
          exact hrec _ z.2.1
        have hreg : p2 ∈ W3 := by
          show wp p2 ∈ Reg
          rw [show wp p2 = z.val.2.val from Subtype.ext hwp]
          exact z.val.2.property
        have hzp : zp ⟨p2, hreg⟩ = z.val := by
          refine Prod.ext ?_ (Subtype.ext (Subtype.ext hwp))
          show (T (gp (ψ z))).1 = z.val.1
          rw [hgψ, hTq]
        refine ⟨p2, ⟨⟨p2, hreg⟩, ?_, rfl⟩, rfl⟩
        show zp ⟨p2, hreg⟩ ∈ (M : Set _) ∩ O'
        rw [hzp]
        exact ⟨z.2, hz⟩
      · rintro _ ⟨p2, ⟨p3, hp3, rfl⟩, rfl⟩
        obtain ⟨hM', hO''⟩ := hp3
        let z : M := ⟨zp p3, hM'⟩
        have hgw : g z.val.2 = t p3.val := by
          show (c (c.symm (t p3.val).1), jn (pn (t p3.val).2)) = t p3.val
          exact Prod.ext (c.right_inv (hdom _ (hts _)).1) (htR _)
        have hq : q z = gp p3.val.val := by
          have h2 : h z.val = T (gp p3.val.val) := by
            show ((T (gp p3.val.val)).1, (T (g z.val.2)).2) = T (gp p3.val.val)
            rw [hgw, hTt]
          show T.symm (h z.val) = gp p3.val.val
          rw [h2, T.left_inv p3.val.2.1.2]
        refine ⟨z, hO'', ?_⟩
        show (c.symm (q z).1, pn (q z).2) = p3.val.val
        rw [hq]
        exact Prod.ext (c.left_inv p3.val.2.1.1) (hpj _)
    rw [e]
    exact hW4
  refine ⟨M, h0y, ψ, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ψ.continuous
    hψinj hψo, fun z hz => ?_, fun z => ⟨(hdom _ (hqs z)).2, hψsrc z⟩, fun z => ?_,
    fun z => ⟨z.2.1.1, z.2.1.2, ?_, ?_⟩⟩
  · have h1 : q z = g z.val.2 := by
      have h2 : h z.val = T (g z.val.2) := by
        show (z.val.1, κ z.val.2) = T (g z.val.2)
        rw [hz, hgz _ z.2.1]
      show T.symm (h z.val) = g z.val.2
      rw [h2, T.left_inv z.2.1.2]
    show (c.symm (q z).1, pn (q z).2) = z.val.2.val.val
    rw [h1]
    exact hrec _ z.2.1
  · have h2 := hψq z
    rw [← hT _ _ (by rw [h2]; exact hqs z), h2, hTq]
  · rw [hψq]
    exact hqs z
  · rw [hψq, hTq]

theorem cylEq_apply (H : Finset ι) (x p : B × Set.Icc (0 : ℝ) 1) (a : Obs (famDim φ) H)
    (hp : p ∈ (cylChart (n := n) x).source) :
    cylEq S φ H x (cylChart (n := n) x p, a) =
      (trivializationAt (VFC.Rn r) E x.1
        (TotalSpace.mk' (VFC.Rn r) p.1 (famEq S φ H p a : E p.1))).2 := by
  unfold cylEq
  dsimp only
  rw [(cylChart (n := n) x).left_inv hp]

theorem cylEq_zero_famSpace (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (u : VFC.Rn n × VFC.Rn 1) (a : Obs (famDim φ) H) (hu : u ∈ (cylChart (n := n) x).target)
    (hW : (cylChart (n := n) x).symm u ∈ {p : B × Set.Icc (0 : ℝ) 1 |
      p.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧ ∀ a ∈ H, p ∈ (φ a).V}) :
    cylEq S φ H x (u, a) = 0 ↔ ((cylChart (n := n) x).symm u, a) ∈ famSpace S φ H := by
  have h1 := cylEq_eq_zero_iff S φ H x ((cylChart (n := n) x).symm u) a
    ((cylChart (n := n) x).map_target hu) hW.1
  rw [(cylChart (n := n) x).right_inv hu] at h1
  rw [h1]
  exact ⟨fun h => ⟨hW.2, h⟩, fun h => h.2⟩

attribute [local irreducible] cylEq cylChart

set_option maxHeartbeats 1600000 in
/-- The product structure cut out of a straightening on the parameters of `H`. -/
theorem product_of_straightening {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (x : B × Set.Icc (0 : ℝ) 1) (H : Finset ι)
    (T : PartialHomeomorph ((VFC.Rn n × VFC.Rn 1) × P) (VFC.Rn r × N))
    (jn : Obs (famDim φ) H →L[ℝ] P)
    (pn : P →L[ℝ] Obs (famDim φ) H) (hpj : ∀ a, pn (jn a) = a)
    (hdom : ∀ p ∈ T.source, p.1 ∈ (cylChart (n := n) x).target ∧
      ((cylChart (n := n) x).symm p.1).1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
      ∀ a ∈ H, (cylChart (n := n) x).symm p.1 ∈ (φ a).V)
    (hT : ∀ u a, (u, jn a) ∈ T.source → (T (u, jn a)).1 = cylEq S φ H x (u, a))
    (hsat : ∀ q ∈ T.source, ∀ t ∈ T.source, (T t).2 = (T q).2 → jn (pn q.2) = q.2 →
      jn (pn t.2) = t.2)
    (hopen : IsOpen (famRegular S φ H)) (y : ↥(famRegular S φ H)) (hy : y.val.val = (x, 0))
    (hx0 : 0 < (x.2 : ℝ)) (hx1 : (x.2 : ℝ) < 1)
    (h0 : ((0 : VFC.Rn n × VFC.Rn 1), (0 : P)) ∈ T.source) :
    ∃ (M : Opens (VFC.Rn r × ↥(famRegular S φ H))) (_ : ((0 : VFC.Rn r), y) ∈ M)
      (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)), Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, (ψ z).1.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
        (ψ z).1 ∈ (cylChart (n := n) x).source) ∧
      (∀ z : M, cylEq S φ H x (cylChart (n := n) x (ψ z).1, (ψ z).2) = z.val.1) ∧
      (∀ z : M, z.val.2.val.val.1 ∈ (cylChart (n := n) x).source ∧
        (cylChart (n := n) x z.val.2.val.val.1, jn z.val.2.val.val.2) ∈ T.source ∧
        (cylChart (n := n) x (ψ z).1, jn (ψ z).2) ∈ T.source ∧
        T (cylChart (n := n) x (ψ z).1, jn (ψ z).2) =
          (z.val.1, (T (cylChart (n := n) x z.val.2.val.val.1, jn z.val.2.val.val.2)).2)) := by
  have hys : y.val.val.1 ∈ (cylChart (n := n) x).source := by
    rw [hy]
    exact mem_cylChart_source x hx0 hx1
  have hy0 : (cylChart (n := n) x y.val.val.1, jn y.val.val.2) = (0, 0) := by
    rw [hy]
    exact Prod.ext (cylChart_self x) (map_zero jn)
  obtain ⟨M, hyM, ψ, h1, h2, h3, h4, h5⟩ := product_abstract (cylChart (n := n) x)
    {p : B × Set.Icc (0 : ℝ) 1 |
      p.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧ ∀ a ∈ H, p ∈ (φ a).V}
    (famSpace S φ H) (famRegular S φ H) (cylEq S φ H x) T jn pn hpj
    (fun q hq => ⟨(hdom q hq).1, (hdom q hq).2.1, (hdom q hq).2.2⟩) hT (cylEq_zero_famSpace S φ H x) hsat hopen y hys
    hy0 h0
  exact ⟨M, hyM, ψ, h1, h2, fun z => ⟨(h3 z).1.1, (h3 z).2⟩, h4, h5⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
