import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChangeLabels
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Hausdorff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli

/-!
# Continuity of GW Footprint Maps (`I = ∅`, `K ≠ ∅`)

For `I = ∅` and `k₀ ∈ K`, `τ ∅` presents the Gromov topology via `emptyEquiv`, while `τ K` is
`thickenedTopology gmK`. Given `y₀ ∈ zeroLocus ∅ K`, pick a rigidification `ρ` of `m₀` and an
atlas chart `Q` covering the fibre of `φ_{k₀}(y₀)` via `(data k₀).presentation` (`localPullback`).
Lifting `ρ.y` to local sections on `Q` via `Move.get_disc`, applying `Move.change_labels` to
obtain a holomorphic curve patch `R` of type `(g, n + ρ.ℓ)`, and composing with `R.total`
yields a continuous map `Φ` on an open neighborhood `Ω` of `imageOf y₀` in `(∏_K C_k) × X`.
Hausdorff proximity of graphs keeps nearby graphs inside `Ω` and pushes their `Φ`-images
into `forgottenBall D m₀ ρ ε`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Cont

set_option maxHeartbeats 1600000

section EmptyHelpers

lemma smooth_of_not_node_patch {g m : ℕ} (Q : CurvePatch g m)
    {b : Q.B} {x : (Q.obj b).val.curve.C}
    (hx : x ∉ (Q.obj b).val.curve.nodes) :
    (Q.realise b x).val ∈
      Q.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
  by_contra hns
  obtain ⟨q₁, q₂, hne, hlifts⟩ := (Q.geom.norm b).two_lifts (Q.realise b x) hns
  let u₁ := (Q.norm b).symm q₁
  let u₂ := (Q.norm b).symm q₂
  have hu_ne : u₁ ≠ u₂ := fun h => hne (by simpa [u₁, u₂] using congrArg (Q.norm b) h)
  have hν₁ : (Q.obj b).val.curve.ν u₁ = x := by
    apply (Q.realise b).injective
    rw [Q.descent b u₁]
    simpa [u₁] using (hlifts q₁).mpr (Or.inl rfl)
  have hν₂ : (Q.obj b).val.curve.ν u₂ = x := by
    apply (Q.realise b).injective
    rw [Q.descent b u₂]
    simpa [u₂] using (hlifts q₂).mpr (Or.inr rfl)
  exact hx ⟨u₁, u₂, hu_ne, hν₁, hν₂⟩

/-- Drop the `r` auxiliary markings from an isomorphism
`α.withIntersections h e ≃ reindex (P.obj m) σ` composed with `AuxiliaryIso (P.obj m) (Q.obj b) τ`. -/
def dropAuxIsoOfLocal {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {g n : ℕ}
    (α : ThickeningDatum g n atlas J)
    {A : MarkedCurve g n} {u : A.curve.C → X} (h : α.incident A u)
    (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r)
    {m : α.M} {σ : Equiv.Perm (Fin α.r)}
    (ι : MarkedCurve.Iso (α.withIntersections h e) (reindex (n := n) (α.family.obj m).val σ))
    {Q : CurvePatch g (n + α.r)} {b : Q.B} {τ : Equiv.Perm (Fin α.r)}
    (i : AuxiliaryIso (n := n) (α.family.obj m) (Q.obj b) τ) :
    MarkedCurve.Iso A (dropAux (n := n) (r := α.r) (Q.obj b).val) where
  lift := ι.lift.trans i.lift
  hom := ι.hom.trans i.hom
  hom_ν z := (congrArg i.hom (ι.hom_ν z)).trans (i.hom_ν (ι.lift z))
  hom_mark j := by
    change i.hom (ι.hom (A.mark j)) = (Q.obj b).val.mark (Fin.castAdd α.r j)
    have h1 : A.mark j = (α.withIntersections h e).mark (Fin.castAdd α.r j) := by
      simp [ThickeningDatum.withIntersections]
    rw [h1, ι.hom_mark (Fin.castAdd α.r j)]
    have h2 : (reindex (n := n) (α.family.obj m).val σ).mark (Fin.castAdd α.r j) =
        (α.family.obj m).val.mark (Fin.castAdd α.r j) := by
      have := congrFun (reindex_marks (n := n) (α.family.obj m).val σ) (Sum.inl j)
      simpa using this
    rw [h2, i.hom_mark (Fin.castAdd α.r j)]
    have h3 : (reindex (n := n) (Q.obj b).val τ).mark (Fin.castAdd α.r j) =
        (Q.obj b).val.mark (Fin.castAdd α.r j) := by
      have := congrFun (reindex_marks (n := n) (Q.obj b).val τ) (Sum.inl j)
      simpa using this
    exact h3

lemma hom_comp_addMarks_eq_newLabels {g n r₀ r : ℕ}
    {A : MarkedCurve g n} {B : MarkedCurve g (n + r₀)}
    (κ : MarkedCurve.Iso A (dropAux (n := n) (r := r₀) B))
    (pts : Fin r → A.curve.C) (i : Fin (n + r)) :
    κ.hom ((Sum.elim A.mark pts ∘ finSumFinEquiv.symm) i) =
      newLabels (n := n) (ℓ := r₀) B (fun j => κ.hom (pts j)) i := by
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  cases z with
  | inl k =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, newLabels]
    exact κ.hom_mark k
  | inr j =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, newLabels]

lemma legalMarks_fwd_of_dropAuxIso {g n r₀ r : ℕ}
    {A : MarkedCurve g n} {B : MarkedCurve g (n + r₀)}
    (κ : MarkedCurve.Iso A (dropAux (n := n) (r := r₀) B))
    (pts : Fin r → A.curve.C)
    (hleg : legalMarks A.curve.ν (Sum.elim A.mark pts ∘ finSumFinEquiv.symm)) :
    legalMarks B.curve.ν (newLabels (n := n) (ℓ := r₀) B (fun j => κ.hom (pts j))) := by
  constructor
  · intro i j hij
    rw [← hom_comp_addMarks_eq_newLabels κ pts i, ← hom_comp_addMarks_eq_newLabels κ pts j] at hij
    exact hleg.1 (κ.hom.injective hij)
  · intro i
    rw [← hom_comp_addMarks_eq_newLabels κ pts i]
    rintro ⟨u₁, u₂, hne, hν₁, hν₂⟩
    refine hleg.2 i ⟨κ.lift.symm u₁, κ.lift.symm u₂, fun h => hne (κ.lift.symm.injective h), ?_, ?_⟩
    · apply κ.hom.injective
      exact (κ.hom_ν (κ.lift.symm u₁)).trans (by rw [κ.lift.apply_symm_apply]; exact hν₁)
    · apply κ.hom.injective
      exact (κ.hom_ν (κ.lift.symm u₂)).trans (by rw [κ.lift.apply_symm_apply]; exact hν₂)

lemma legalMarks_bwd_of_dropAuxIso {g n r₀ r : ℕ}
    {A : MarkedCurve g n} {B : MarkedCurve g (n + r₀)}
    (κ : MarkedCurve.Iso A (dropAux (n := n) (r := r₀) B))
    (pts : Fin r → B.curve.C)
    (hleg : legalMarks B.curve.ν (newLabels (n := n) (ℓ := r₀) B pts)) :
    legalMarks A.curve.ν (Sum.elim A.mark (fun j => κ.hom.symm (pts j)) ∘ finSumFinEquiv.symm) := by
  have hmap : ∀ i, κ.hom ((Sum.elim A.mark (fun j => κ.hom.symm (pts j)) ∘ finSumFinEquiv.symm) i) =
      newLabels (n := n) (ℓ := r₀) B pts i := fun i => by
    rw [hom_comp_addMarks_eq_newLabels κ (fun j => κ.hom.symm (pts j)) i]
    congr 1; funext j; exact Equiv.apply_symm_apply _ _
  constructor
  · intro i j hij
    exact hleg.1 (by rw [← hmap i, ← hmap j, hij])
  · intro i
    rintro ⟨u₁, u₂, hne, hν₁, hν₂⟩
    refine hleg.2 i ⟨κ.lift u₁, κ.lift u₂, fun h => hne (κ.lift.injective h), ?_, ?_⟩
    · exact (κ.hom_ν u₁).symm.trans (by rw [hν₁, hmap i])
    · exact (κ.hom_ν u₂).symm.trans (by rw [hν₂, hmap i])

end EmptyHelpers

section ForgetEmpty

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {D : GraphMetrics X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ} {Idx : Type} [DecidableEq Idx]
  {data : Idx → ThickeningDatum g n atlas J}
  {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}

omit [DecidableEq Idx] in
theorem continuous_forget_empty (hD : D.DMCompatible) (hatlas : atlas.Holomorphic)
    (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    {I K : Finset Idx} (hIK : I ⊆ K) (hI : IsEmpty ↥I) (hK : K.Nonempty)
    (hst : ForgetStable (data := data) β I K hIK) :
    @Continuous ↥(zeroLocus data β I K) (GWSpace data β I)
      (@instTopologicalSpaceSubtype _ _ (τ K)) (τ I)
      (fun y => forget hst y.val y.property) := by
  classical
  obtain ⟨k₀_val, hk₀_mem⟩ := hK
  let k₀ : ↥K := ⟨k₀_val, hk₀_mem⟩
  let α₀ := FinFam data K k₀
  let r₀ := α₀.r
  let P := α₀.family
  have hr₀ : stableRange g (n + r₀) := markedRange_iff.mp α₀.range_ok
  obtain ⟨gmK, hgmK⟩ := (hτ K).1 ⟨k₀⟩
  have hGromov : PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := FinFam data I)) (τ I)) :=
    (hτ I).2 hI
  letI : TopologicalSpace (GWSpace data β I) := τ I
  letI : TopologicalSpace (GWSpace data β K) := τ K
  letI : TopologicalSpace (StableMapSpace J β g n) :=
    TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := FinFam data I)) (τ I)
  have hcont_symm : Continuous (emptyEquiv (J := J) (β := β) (α := FinFam data I)).symm := by
    refine continuous_def.mpr fun U hU => ?_
    change @IsOpen _ (τ I) ((emptyEquiv (J := J) (β := β) (α := FinFam data I)) ⁻¹'
      ((emptyEquiv (J := J) (β := β) (α := FinFam data I)).symm ⁻¹' U))
    have hpre : (emptyEquiv (J := J) (β := β) (α := FinFam data I)) ⁻¹'
        ((emptyEquiv (J := J) (β := β) (α := FinFam data I)).symm ⁻¹' U) = U := by
      ext x; simp
    rw [hpre]; exact hU
  let fwd : ↥(zeroLocus data β I K) → GWSpace data β I := fun y => forget hst y.val y.property
  let gmap : ↥(zeroLocus data β I K) → StableMapSpace J β g n :=
    emptyEquiv (J := J) (β := β) (α := FinFam data I) ∘ fwd
  have hcomp_eq : fwd = (emptyEquiv (J := J) (β := β) (α := FinFam data I)).symm ∘ gmap := by
    funext y; simp [gmap]
  rw [show (fun y : ↥(zeroLocus data β I K) => forget hst y.val y.property) = fwd from rfl,
    hcomp_eq]
  refine hcont_symm.comp (continuous_iff_continuousAt.mpr fun y₀ => ?_)
  rw [ContinuousAt]
  intro U_W hUW
  -- Pick representative a₀ for y₀
  let a₀ : StableThickened J β (FinFam data K) := y₀.val.out
  have ha₀_eq : a₀.classOf = y₀.val := Quotient.out_eq y₀.val
  have hz₀ : ∀ k : ↥K, k.1 ∉ I → a₀.1.param k = 0 := fun k hk => by
    have h := y₀.property k hk
    rwa [← ha₀_eq] at h
  let m₀ : StableMap J β g n :=
    emptyToStable ⟨a₀.1.restrict hIK hz₀, hst a₀.1 hz₀ a₀.2⟩
  have hg₀ : gmap y₀ = m₀.classOf := by
    change emptyEquiv (forget hst y₀.val y₀.property) = m₀.classOf
    have h1 : forget hst y₀.val y₀.property =
        StableThickened.classOf ⟨a₀.1.restrict hIK hz₀, hst a₀.1 hz₀ a₀.2⟩ := by
      have hy₀' : a₀.classOf ∈ zeroLocus data β I K := ha₀_eq.symm ▸ y₀.property
      exact (forget_congr data β hst ha₀_eq.symm y₀.property hy₀').trans
        (forget_mk hst a₀ hz₀ hy₀')
    rw [h1]
    rfl
  have hUW_int : m₀.classOf ∈ interior U_W := hg₀ ▸ mem_interior_iff_mem_nhds.mpr hUW
  obtain ⟨ρ⟩ := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid.proved W D hD J β g n m₀
  obtain ⟨ε, hε, hball_sub⟩ := (hGromov m₀ ρ U_W).mp hUW_int
  let r := ρ.ℓ
  have hr_range : stableRange g (n + r) :=
    stableRange_of_isStable (addMarks m₀.domain r ρ.y ρ.hy) ρ.stable
  -- Unpack fibre identification at k₀ and pass to atlas chart Q via localPullback
  obtain ⟨e₀, m_P, σ₀, ι₀, hφ₀⟩ := a₀.1.identifies k₀
  let x_cls : StableClasses g (n + r₀) := DMcoarsePoint (markedRelation g (n + r₀)) (P.obj m_P)
  let Q : CurvePatch g (n + r₀) := atlas.charts g (n + r₀) hr₀ x_cls
  have hQ : WT.HolomorphicPatch Q := hatlas g (n + r₀) hr₀ x_cls
  obtain ⟨b₀, hb₀⟩ := atlas.covers g (n + r₀) hr₀ x_cls
  have hPQ_iso_nonempty : Nonempty (MarkedCurve.Iso (P.obj m_P).val (Q.obj b₀).val) :=
    markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (P.obj m_P) (Q.obj b₀)).mp hb₀.symm)
  obtain ⟨e_PQ_raw⟩ := hPQ_iso_nonempty
  let e_PQ : AuxiliaryIso (n := n) (P.obj m_P) (Q.obj b₀) 1 := {
    lift := e_PQ_raw.lift
    hom := e_PQ_raw.hom
    hom_ν := e_PQ_raw.hom_ν
    hom_mark := fun i =>
      (e_PQ_raw.hom_mark i).trans (by
        have hh : HEq ((reindex (n := n) (Q.obj b₀).val 1).mark i) ((Q.obj b₀).val.mark i) :=
          congr_arg_heq (fun M : MarkedCurve g (n + r₀) => M.mark i)
            (reindex_one (n := n) (Q.obj b₀).val)
        exact (eq_of_heq hh).symm) }
  obtain ⟨f_M, u_PQ, hmP_src, hfM_mP, hu_src, hu_tgt, _, _, hu_cont, _, hu_at, hu_fib⟩ :=
    (α₀.presentation x_cls).1 m_P b₀ 1 e_PQ
  let κ₀ : MarkedCurve.Iso m₀.domain (dropAux (n := n) (r := r₀) (Q.obj b₀).val) :=
    dropAuxIsoOfLocal α₀ (a₀.1.incident k₀) e₀ ι₀ e_PQ
  -- Transport rigidification ρ to Q.obj b₀
  let y_Q : PatchLabels Q r := ⟨b₀, fun j => κ₀.hom (ρ.y j)⟩
  have hyQ_valid : Label.valid (n := n) (ℓ := r₀) y_Q :=
    legalMarks_fwd_of_dropAuxIso κ₀ ρ.y ρ.hy
  let κ₀_add : MarkedCurve.Iso (addMarks m₀.domain r ρ.y ρ.hy) (Label.marked y_Q hyQ_valid) := {
    lift := κ₀.lift
    hom := κ₀.hom
    hom_ν := κ₀.hom_ν
    hom_mark := fun i => hom_comp_addMarks_eq_newLabels κ₀ ρ.y i }
  have hyQ_stab : IsStable (markedRelation g (n + r)) (Label.marked y_Q hyQ_valid) :=
    (IsStable.congr_iff (markedRelation g (n + r))
      (markedIso_iff_nonemptyIso.mpr ⟨κ₀_add⟩)).mp ρ.stable
  -- Apply Move.change_labels on Q
  obtain ⟨R, hR, U_Y, c_Y, f_Y, hUY_open, hyQ_UY, _, hfY_cont, hUY_iso⟩ :=
    Move.change_labels hr₀ hr_range Q hQ y_Q hyQ_valid hyQ_stab
  -- Construct local continuous sections σj on Q.B near b₀
  have hsec_ex : ∀ j : Fin r,
      ∃ (Vj : Set Q.B) (σj : Q.B → Q.T),
        IsOpen Vj ∧ b₀ ∈ Vj ∧ ContinuousOn σj Vj ∧
        σj b₀ = (Q.realise b₀ (y_Q.2 j)).val ∧
        ∀ b ∈ Vj, Q.F.proj (σj b) = b := by
    intro j
    have hj_not_node : y_Q.2 j ∉ (Q.obj b₀).val.curve.nodes := by
      have h := hyQ_valid.2 (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin r))
      have hlbl : newLabels (n := n) (ℓ := r₀) (Q.obj b₀).val y_Q.2
          (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin r)) = y_Q.2 j := by simp [newLabels]
      rwa [hlbl] at h
    obtain ⟨φ, hφ⟩ := Move.get_disc (Q.toData hQ) b₀
      (Q.realise b₀ (y_Q.2 j)).val (Q.realise _ _).property
      (smooth_of_not_node_patch Q hj_not_node)
    have hnear := Move.ok_near (Q.toData hQ) hφ
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnear
    obtain ⟨pB, hpB, pC, hpC, hok⟩ := hnear
    obtain ⟨Vj, hVj_sub, hVj_open, hb₀_Vj⟩ := mem_nhds_iff.mp hpB
    have h0_mem : pC 0 := mem_of_mem_nhds hpC
    let σj : Q.B → Q.T := fun b => Move.point (Q.toData hQ) b₀ φ b 0
    refine ⟨Vj, σj, hVj_open, hb₀_Vj, ?_, Move.at_zero (Q.toData hQ) hφ,
      fun b hb => Move.point_proj (Q.toData hQ) hφ (hok (hVj_sub hb) h0_mem)⟩
    have hch : ContinuousOn (fun b => (chartAt (BaseModel g (n + r₀)) b₀ b, (0 : ℂ))) Vj :=
      ((chartAt (BaseModel g (n + r₀)) b₀).continuousOn.mono
        fun b hb => (hok (hVj_sub hb) h0_mem).1).prod continuousOn_const
    exact φ.continuousOn_symm.comp hch fun b hb => (hok (hVj_sub hb) h0_mem).2
  choose Vj σj hVj_open hb₀_Vj hσj_cont hσj_at hσj_proj using hsec_ex
  let V_B : Set Q.B := ⋂ j : Fin r, Vj j
  have hVB_open : IsOpen V_B := isOpen_iInter_of_finite hVj_open
  have hb₀_VB : b₀ ∈ V_B := Set.mem_iInter.mpr hb₀_Vj
  let sec : Q.B → PatchLabels Q r := fun b =>
    if hb : b ∈ V_B then
      ⟨b, fun j => (Q.realise b).symm ⟨σj j b, hσj_proj j b (Set.mem_iInter.mp hb j)⟩⟩
    else y_Q
  have hsec_at : sec b₀ = y_Q := by
    simp only [sec, dif_pos hb₀_VB, y_Q]
    congr 1; funext j
    exact (Q.realise b₀).symm_apply_eq.mpr (Subtype.ext (hσj_at j))
  have hsec_cont : @ContinuousOn _ _ _ (Label.labelTop Q r) sec V_B := by
    letI := Label.labelTop Q r
    rw [continuousOn_iff_continuous_restrict]
    have hcomp_fun : (fun y : PatchLabels Q r => (y.1, fun j => (Q.realise y.1 (y.2 j)).val)) ∘
        V_B.restrict sec = fun b : V_B => (b.1, fun j => σj j b.1) := by
      funext ⟨b, hb⟩
      ext
      · simp [sec, dif_pos hb]
      · simp [sec, dif_pos hb, Homeomorph.apply_symm_apply]
    rw [continuous_induced_rng, hcomp_fun]
    exact continuous_subtype_val.prod_mk (continuous_pi fun j =>
      (hσj_cont j).restrict.comp (Continuous.subtype_mk continuous_subtype_val
        fun b => Set.mem_iInter.mp b.2 j))
  have hUY_nhds : sec ⁻¹' U_Y ∈ 𝓝 b₀ := by
    letI := Label.labelTop Q r
    exact (hsec_cont.continuousAt (hVB_open.mem_nhds hb₀_VB))
      (hUY_open.mem_nhds (hsec_at.symm ▸ hyQ_UY))
  obtain ⟨V'_B, hV'B_sub, hV'B_open, hb₀_V'B⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hVB_open.mem_nhds hb₀_VB) hUY_nhds)
  -- Pull back V'_B along f_M to P.M and P.C
  let U_M : Set P.M := f_M.source ∩ f_M ⁻¹' V'_B
  have hUM_open : IsOpen U_M := f_M.continuousOn.isOpen_inter_preimage f_M.open_source hV'B_open
  have hmP_UM : m_P ∈ U_M := ⟨hmP_src, by change f_M m_P ∈ V'_B; rw [hfM_mP]; exact hb₀_V'B⟩
  let U_C : Set P.C := P.F.proj ⁻¹' U_M
  have hUC_open : IsOpen U_C := hUM_open.preimage P.F.proj_continuous
  have hUC_sub_src : U_C ⊆ u_PQ.source := by
    intro q hq
    rw [hu_src]
    exact hq.1
  have hu_proj : ∀ q ∈ u_PQ.source, Q.F.proj (u_PQ q) = f_M (P.F.proj q) := by
    intro q hq
    have hproj_mem : P.F.proj q ∈ f_M.source := by
      change q ∈ P.F.proj ⁻¹' f_M.source
      rwa [← hu_src]
    obtain ⟨τ_q, i_q, hi_q⟩ := hu_fib (P.F.proj q) hproj_mem
    let x_q := (P.realise (P.F.proj q)).symm ⟨q, rfl⟩
    have hxq : (P.realise (P.F.proj q) x_q).val = q := by simp [x_q]
    have huq : u_PQ q = (Q.realise (f_M (P.F.proj q)) (i_q.hom x_q)).val :=
      (congrArg u_PQ hxq.symm).trans (hi_q x_q)
    rw [huq]
    exact (Q.realise (f_M (P.F.proj q)) (i_q.hom x_q)).property
  -- Define open neighborhood Ω in (∏_K C_k) × X and map Φ
  let Ω : Set ((∀ k : ↥K, (FinFam data K k).C) × X) := {p | p.1 k₀ ∈ U_C}
  have hΩ_open : IsOpen Ω :=
    hUC_open.preimage ((continuous_apply k₀).comp continuous_fst)
  have hG₀_sub : imageOf y₀.val ⊆ Ω := by
    rw [← ha₀_eq]
    rintro _ ⟨z, rfl⟩
    change P.F.proj (a₀.1.φ k₀ z) ∈ U_M
    rw [hφ₀ z, (P.realise m_P (ι₀.hom z)).property]
    exact hmP_UM
  have hR_cont : letI := D.curves.points g (n + r); Continuous R.total :=
    ((ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved D hD).1 g (n + r) R hR).2
  let Ψ : P.C → PointedClasses g (n + r) :=
    fun q => R.total (f_Y (sec (Q.F.proj (u_PQ q)), u_PQ q))
  let Φ : ((∀ k : ↥K, (FinFam data K k).C) × X) → X × PointedClasses g (n + r) :=
    fun p => (p.2, Ψ (p.1 k₀))
  have hΦ_cont : @ContinuousOn _ _ _ (D.product g (n + r)).toUniformSpace.toTopologicalSpace
      Φ Ω := by
    change @ContinuousOn _ _ _ (graphMetricTopology (D.product g (n + r))) _ _
    rw [D.compatible g (n + r)]
    letI := D.curves.points g (n + r)
    refine continuousOn_snd.prod ?_
    refine hR_cont.comp_continuousOn ?_
    letI : TopologicalSpace (PatchLabels Q r) := Label.labelTop Q r
    have hu_k0 : ContinuousOn (fun p : (∀ k : ↥K, (FinFam data K k).C) × X => u_PQ (p.1 k₀)) Ω :=
      u_PQ.continuousOn.comp ((continuous_apply k₀).comp continuous_fst).continuousOn
        fun p hp => hUC_sub_src hp
    have hproj_k0 : ContinuousOn
        (fun p : (∀ k : ↥K, (FinFam data K k).C) × X => Q.F.proj (u_PQ (p.1 k₀))) Ω :=
      Q.F.proj_continuous.comp_continuousOn hu_k0
    have hproj_mem : ∀ p ∈ Ω, Q.F.proj (u_PQ (p.1 k₀)) ∈ V'_B := by
      intro p hp
      rw [hu_proj (p.1 k₀) (hUC_sub_src hp)]
      exact hp.2
    have hsec_k0 : ContinuousOn
        (fun p : (∀ k : ↥K, (FinFam data K k).C) × X => sec (Q.F.proj (u_PQ (p.1 k₀)))) Ω :=
      hsec_cont.comp hproj_k0 fun p hp => (hV'B_sub (hproj_mem p hp)).1
    have hpair_cont : ContinuousOn
        (fun p : (∀ k : ↥K, (FinFam data K k).C) × X =>
          (sec (Q.F.proj (u_PQ (p.1 k₀))), u_PQ (p.1 k₀))) Ω :=
      hsec_k0.prod hu_k0
    refine hfY_cont.comp hpair_cont fun p hp => ?_
    refine ⟨(hV'B_sub (hproj_mem p hp)).2, ?_⟩
    change Q.F.proj (u_PQ (p.1 k₀)) = (sec (Q.F.proj (u_PQ (p.1 k₀)))).1
    simp only [sec, dif_pos (hV'B_sub (hproj_mem p hp)).1]
  -- Apply Hausdorff continuity and nhds_subset_open on gmK
  letI : MetricSpace (X × PointedClasses g (n + r)) := D.product g (n + r)
  have hG₀_compact : IsCompact (imageOf y₀.val) := ChartSeparated.Basic.isCompact_imageOf y₀.val
  obtain ⟨δ, hδ0, hδ_bound⟩ := exists_delta_hausdorff_image_lt (gm := gmK)
    hG₀_compact hΩ_open hG₀_sub Φ hΦ_cont hε
  letI : TopologicalSpace (Set ((∀ k : ↥K, (FinFam data K k).C) × X)) := gmK.hausdorffTopology
  have hsub_nhds : {A : Set ((∀ k : ↥K, (FinFam data K k).C) × X) | A ⊆ Ω} ∈
      𝓝 (imageOf y₀.val) :=
    nhds_subset_open gmK hG₀_compact hΩ_open hG₀_sub
  have hball_nhds : @EMetric.ball _ gmK.setPseudoEMetric (imageOf y₀.val) δ ∈
      𝓝 (imageOf y₀.val) :=
    @EMetric.ball_mem_nhds _ gmK.setPseudoEMetric (imageOf y₀.val) δ hδ0
  have himg_cont : Continuous (fun y : ↥(zeroLocus data β I K) => imageOf y.val) := by
    have h1 : @Continuous _ _ (τ K) gmK.hausdorffTopology imageOf := by
      rw [continuous_iff_le_induced, hgmK]
      exact inf_le_left
    exact h1.comp continuous_subtype_val
  have hO_nhds : (fun y : ↥(zeroLocus data β I K) => imageOf y.val) ⁻¹'
      ({A | A ⊆ Ω} ∩ @EMetric.ball _ gmK.setPseudoEMetric (imageOf y₀.val) δ) ∈ 𝓝 y₀ :=
    himg_cont.continuousAt (Filter.inter_mem hsub_nhds hball_nhds)
  -- Helper: Φ '' imageOf a.classOf = Lw.image
  have himg_eq : ∀ (a : StableThickened J β (FinFam data K))
      (hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0)
      (b_Q : Q.B) (hb_Q : b_Q ∈ V'_B)
      (κ : MarkedCurve.Iso a.1.domain (dropAux (n := n) (r := r₀) (Q.obj b_Q).val))
      (_ : ∀ x, u_PQ (a.1.φ k₀ x) = (Q.realise b_Q (κ.hom x)).val)
      (b_R : R.B)
      (Lw : ExtraMarks (emptyToStable ⟨a.1.restrict hIK hz, hst a.1 hz a.2⟩) r)
      (iw : MarkedCurve.Iso Lw.curve.val (R.obj b_R).val)
      (_ : ∀ x, f_Y (sec b_Q, (Q.realise b_Q (κ.hom x)).val) = (R.realise b_R (iw.hom x)).val),
      Φ '' imageOf a.classOf = Lw.image := by
    intro a hz b_Q _ κ hκ b_R Lw iw hiw
    ext p
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      refine Prod.ext rfl ?_
      change intoUniversal Lw.curve x =
        R.total (f_Y (sec (Q.F.proj (u_PQ (a.1.φ k₀ x))), u_PQ (a.1.φ k₀ x)))
      rw [hκ x, (Q.realise b_Q (κ.hom x)).property, hiw x, total_realise_eq]
      exact Quotient.sound ⟨iw.hom, ⟨iw, rfl⟩, iw.hom_mark, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨((fun k => a.1.φ k x), a.1.u x), ⟨x, rfl⟩, ?_⟩
      refine Prod.ext rfl ?_
      change R.total (f_Y (sec (Q.F.proj (u_PQ (a.1.φ k₀ x))), u_PQ (a.1.φ k₀ x))) =
        intoUniversal Lw.curve x
      rw [hκ x, (Q.realise b_Q (κ.hom x)).property, hiw x, total_realise_eq]
      symm
      exact Quotient.sound ⟨iw.hom, ⟨iw, rfl⟩, iw.hom_mark, rfl⟩
  -- Compute Φ '' imageOf y₀.val = (rigidCentre m₀ ρ).image
  obtain ⟨_, iz₀, hiz₀⟩ := hUY_iso y_Q hyQ_UY
  have hκ₀_u : ∀ x, u_PQ (a₀.1.φ k₀ x) = (Q.realise b₀ (κ₀.hom x)).val := fun x => by
    rw [hφ₀ x, hu_at (ι₀.hom x)]; rfl
  have hL₀_img : Φ '' imageOf y₀.val = (rigidCentre m₀ ρ).image := by
    rw [← ha₀_eq]
    exact himg_eq a₀ hz₀ b₀ hb₀_V'B κ₀ hκ₀_u (c_Y y_Q) (rigidCentre m₀ ρ)
      (κ₀_add.trans iz₀) fun x => by
        rw [hsec_at]
        exact hiz₀ (κ₀.hom x)
  -- Now prove gmap y ∈ U_W for y in the neighborhood
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hO_nhds fun y ⟨hy_sub, hy_dist⟩ => hball_sub ?_
  let a : StableThickened J β (FinFam data K) := y.val.out
  have ha_eq : a.classOf = y.val := Quotient.out_eq y.val
  have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := fun k hk => by
    have h := y.property k hk
    rwa [← ha_eq] at h
  let mz : StableMap J β g n := emptyToStable ⟨a.1.restrict hIK hz, hst a.1 hz a.2⟩
  have hgz : gmap y = mz.classOf := by
    change emptyEquiv (forget hst y.val y.property) = mz.classOf
    have h1 : forget hst y.val y.property =
        StableThickened.classOf ⟨a.1.restrict hIK hz, hst a.1 hz a.2⟩ := by
      have hy' : a.classOf ∈ zeroLocus data β I K := ha_eq.symm ▸ y.property
      exact (forget_congr data β hst ha_eq.symm y.property hy').trans
        (forget_mk hst a hz hy')
    rw [h1]
    rfl
  obtain ⟨e_z, m_z, σ_z, ι_z, hφ_z⟩ := a.1.identifies k₀
  have hm_z_UM : m_z ∈ U_M := by
    letI := a.1.domain.curve.connected
    obtain ⟨x_pt⟩ := (inferInstance : Nonempty a.1.domain.curve.C)
    have hmem : ((fun k => a.1.φ k x_pt), a.1.u x_pt) ∈ imageOf y.val := by
      rw [← ha_eq]; exact ⟨x_pt, rfl⟩
    have hΩ_pt : a.1.φ k₀ x_pt ∈ U_C := hy_sub hmem
    change P.F.proj (a.1.φ k₀ x_pt) ∈ U_M at hΩ_pt
    rwa [hφ_z x_pt, (P.realise m_z (ι_z.hom x_pt)).property] at hΩ_pt
  let b_z : Q.B := f_M m_z
  have hb_z_V'B : b_z ∈ V'_B := hm_z_UM.2
  obtain ⟨τ_z, i_z, hi_z⟩ := hu_fib m_z hm_z_UM.1
  let κ_z : MarkedCurve.Iso mz.domain (dropAux (n := n) (r := r₀) (Q.obj b_z).val) :=
    dropAuxIsoOfLocal α₀ (a.1.incident k₀) e_z ι_z i_z
  have hκ_z_u : ∀ x, u_PQ (a.1.φ k₀ x) = (Q.realise b_z (κ_z.hom x)).val := fun x => by
    rw [hφ_z x, hi_z (ι_z.hom x)]; rfl
  let yz : PatchLabels Q r :=
    ⟨b_z, fun j => (Q.realise b_z).symm
      ⟨σj j b_z, hσj_proj j b_z (Set.mem_iInter.mp (hV'B_sub hb_z_V'B).1 j)⟩⟩
  have hyz_eq : sec b_z = yz := dif_pos (hV'B_sub hb_z_V'B).1
  have hyz_UY : yz ∈ U_Y := hyz_eq ▸ (hV'B_sub hb_z_V'B).2
  obtain ⟨hval_z, iz, hiz⟩ := hUY_iso yz hyz_UY
  -- Pull back yz.2 along κ_z.hom.symm to mz.domain
  let pts_z : Fin r → mz.domain.curve.C := fun j => κ_z.hom.symm (yz.2 j)
  have hpts_z_leg : legalMarks mz.domain.curve.ν
      (Sum.elim mz.domain.mark pts_z ∘ finSumFinEquiv.symm) :=
    legalMarks_bwd_of_dropAuxIso κ_z yz.2 hval_z
  let κ_z_add : MarkedCurve.Iso (addMarks mz.domain r pts_z hpts_z_leg)
      (Label.marked yz hval_z) := {
    lift := κ_z.lift
    hom := κ_z.hom
    hom_ν := κ_z.hom_ν
    hom_mark := fun i => by
      change κ_z.hom ((Sum.elim mz.domain.mark pts_z ∘ finSumFinEquiv.symm) i) =
        newLabels (n := n) (ℓ := r₀) (Q.obj b_z).val yz.2 i
      rw [hom_comp_addMarks_eq_newLabels κ_z pts_z i]
      congr 1; funext j; exact Equiv.apply_symm_apply _ _ }
  have hstab_z : IsStable (markedRelation g (n + r)) (addMarks mz.domain r pts_z hpts_z_leg) :=
    (IsStable.congr_iff (markedRelation g (n + r))
      (markedIso_iff_nonemptyIso.mpr ⟨κ_z_add.trans iz⟩)).mpr (R.obj (c_Y yz)).property
  let Lz : ExtraMarks mz r := ⟨pts_z, hpts_z_leg, hstab_z⟩
  have hLz_img : Φ '' imageOf y.val = Lz.image := by
    rw [← ha_eq]
    exact himg_eq a hz b_z hb_z_V'B κ_z hκ_z_u (c_Y yz) Lz (κ_z_add.trans iz) fun x => by
      rw [hyz_eq]
      exact hiz (κ_z.hom x)
  refine ⟨mz, hgz.symm, Lz, (ExtraMarks.close_iff D hD.2 Lz (rigidCentre m₀ ρ) ε).mpr ?_⟩
  rw [← hLz_img, ← hL₀_img]
  have hne1 : (imageOf y.val).Nonempty := by
    obtain ⟨p, hp⟩ := Lz.image_nonempty
    rw [← hLz_img] at hp
    exact ⟨hp.choose, hp.choose_spec.1⟩
  have hne2 : (imageOf y₀.val).Nonempty := by
    obtain ⟨p, hp⟩ := (rigidCentre m₀ ρ).image_nonempty
    rw [← hL₀_img] at hp
    exact ⟨hp.choose, hp.choose_spec.1⟩
  exact hδ_bound (imageOf y.val) hne1 hne2 hy_dist

end ForgetEmpty

end ImplicitAtlas.Impl.Full.GW.FootLaws.Cont
