import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Basic

noncomputable section
open Filter
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Class.Basic

private theorem homologyMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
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

private theorem patch_total_realise_aux {g m : ℕ} (P : DM.CurvePatch g m) {b : P.B}
    {w : P.T} (hw : P.F.proj w = b) (z : (P.obj b).val.curve.C)
    (hz : (P.realise b z).val = w) :
    P.total w = intoUniversal (P.obj b) z := by
  subst hw
  change Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation g m))
      ⟨P.obj (P.F.proj w), (P.realise (P.F.proj w)).symm ⟨w, rfl⟩⟩ =
    Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation g m))
      ⟨P.obj (P.F.proj w), z⟩
  congr 1
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h1 : (⟨w, rfl⟩ : ↥(P.F.fibre (P.F.proj w))) = P.realise (P.F.proj w) z :=
    Subtype.ext hz.symm
  rw [h1, Homeomorph.symm_apply_apply]

private theorem patch_total_realise {g m : ℕ} (P : DM.CurvePatch g m) (b : P.B)
    (z : (P.obj b).val.curve.C) :
    P.total (P.realise b z).val = intoUniversal (P.obj b) z :=
  patch_total_realise_aux P (P.realise b z).property z rfl

private theorem intoUniversal_iso {g m : ℕ} {A B : DM.StableMarked g m}
    (e : MarkedCurve.Iso A.val B.val) (x : A.val.curve.C) :
    intoUniversal A x = intoUniversal B (e.hom x) :=
  Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g m))
    (a := ⟨A, x⟩) (b := ⟨B, e.hom x⟩) ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩

theorem proved
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X) (hDM : D.DMCompatible)
    (_hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (J : TameJ M) (β : H₂ X) (g n : ℕ) (_hE : EnergyFacts J) (_hL : LocalFacts J)
    (a : ℕ → StableMap J β g n)
    (S : Bubbling.Marked D a) (hR : S.Rigid) (T : Bubbling.LimitMap S) :
    PushesCurveClass S.C.val.curve.surface S.C.val.curve.ν T.u β := by
  letI : CompactSpace X := M.compact
  letI : T2Space X := M.hausdorff
  let m : ℕ := n + S.ℓ
  have hStable : DM.stableRange g m := ClassStableRange.Basic.proved S.C hR
  obtain ⟨⟨A, hA⟩, hCF⟩ := hDM
  obtain ⟨hHol, hAtlas, _, _⟩ := hA g m hStable
  obtain ⟨N_X, hN_open, hN_diag, hN_hom⟩ := ClassCloseMaps.Basic.proved M
  let x₀ : DM.StableClasses g m := DM.DMcoarsePoint (DM.markedRelation g m) S.C
  let P : DM.CurvePatch g m := A g m hStable x₀
  letI : MetricSpace (DM.PointedClasses g m) := D.curves.points g m
  have hCompPts : CompactSpace (DM.PointedClasses g m) := hAtlas.2.2.1
  have hRange_b₀ : x₀ ∈ Set.range P.base := (hAtlas.2.2.2.2.2.1 x₀).1
  have hPatchTop : DM.patchTopology D.curves P := (hAtlas.2.2.2.2.2.1 x₀).2
  obtain ⟨b₀, hb₀⟩ := hRange_b₀
  have hIso₀_nonempty : Nonempty (MarkedCurve.Iso (P.obj b₀).val S.C.val) :=
    (DM.markedIso_iff_nonemptyIso).mp (Quotient.exact hb₀)
  obtain ⟨e₀⟩ := hIso₀_nonempty
  have hInj : Function.Injective (intoUniversal S.C) := by
    intro x y hxy
    obtain ⟨e, he, hm, h⟩ := Quotient.exact hxy
    let σ : DM.automorphismGroup (DM.markedRelation g m) S.C.val := ⟨e, he, hm⟩
    have hσ : σ = 1 := hR.elim _ _
    have hx := congrArg
      (fun f : DM.automorphismGroup (DM.markedRelation g m) S.C.val => f.val x) hσ
    exact (show e x = x from hx).symm.trans h
  -- Compactness step: find ε > 0 guaranteeing (x, T.u c₂) ∈ N_X
  have hEps : ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : X) (p : DM.PointedClasses g m) (c₁ c₂ : S.C.val.curve.C),
        @dist _ (D.product g m).toDist (x, p) (T.u c₁, intoUniversal S.C c₁) < ε →
        dist p (intoUniversal S.C c₂) < ε →
        (x, T.u c₂) ∈ N_X := by
    letI : CompactSpace S.C.val.curve.C := S.C.val.curve.compactSpace_C
    let Z : Set (X × DM.PointedClasses g m × S.C.val.curve.C × S.C.val.curve.C) :=
      {q | (q.1, T.u q.2.2.2) ∉ N_X}
    have hZ_closed : IsClosed Z := by
      have hcont : Continuous
          (fun q : X × DM.PointedClasses g m × S.C.val.curve.C × S.C.val.curve.C =>
            (q.1, T.u q.2.2.2)) :=
        continuous_fst.prod_mk (T.cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      exact hN_open.isClosed_compl.preimage hcont
    have hZ_compact : IsCompact Z := hZ_closed.isCompact
    let F : X × DM.PointedClasses g m × S.C.val.curve.C × S.C.val.curve.C → ℝ :=
      fun q =>
        max (@dist _ (D.product g m).toDist (q.1, q.2.1)
              (T.u q.2.2.1, intoUniversal S.C q.2.2.1))
            (dist q.2.1 (intoUniversal S.C q.2.2.2))
    have hF_cont : Continuous F := by
      have hDistProd : Continuous (fun p : (X × DM.PointedClasses g m) × (X × DM.PointedClasses g m) =>
          @dist _ (D.product g m).toDist p.1 p.2) := by
        have hEq : graphMetricTopology (D.product g m) =
            (inferInstance : TopologicalSpace (X × DM.PointedClasses g m)) := D.compatible g m
        have h1 : @Continuous _ _
            (@instTopologicalSpaceProd _ _ (graphMetricTopology (D.product g m))
              (graphMetricTopology (D.product g m))) _
            (fun p : (X × DM.PointedClasses g m) × (X × DM.PointedClasses g m) =>
              @dist _ (D.product g m).toDist p.1 p.2) := by
          letI := D.product g m
          exact continuous_dist
        rwa [hEq] at h1
      have hLeft : Continuous (fun q : X × DM.PointedClasses g m × S.C.val.curve.C × S.C.val.curve.C =>
          @dist _ (D.product g m).toDist (q.1, q.2.1)
            (T.u q.2.2.1, intoUniversal S.C q.2.2.1)) := by
        refine hDistProd.comp (Continuous.prod_mk ?_ ?_)
        · exact continuous_fst.prod_mk (continuous_fst.comp continuous_snd)
        · exact (T.cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prod_mk
            ((hCF g m S.C).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      have hRight : Continuous (fun q : X × DM.PointedClasses g m × S.C.val.curve.C × S.C.val.curve.C =>
          dist q.2.1 (intoUniversal S.C q.2.2.2)) := by
        refine continuous_dist.comp (Continuous.prod_mk ?_ ?_)
        · exact continuous_fst.comp continuous_snd
        · exact (hCF g m S.C).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      exact hLeft.max hRight
    have hF_pos : ∀ q ∈ Z, 0 < F q := by
      rintro ⟨x, p, c₁, c₂⟩ hq
      by_contra hle
      push_neg at hle
      have h1 : @dist _ (D.product g m).toDist (x, p) (T.u c₁, intoUniversal S.C c₁) ≤ 0 :=
        le_trans (le_max_left _ _) hle
      have h2 : dist p (intoUniversal S.C c₂) ≤ 0 :=
        le_trans (le_max_right _ _) hle
      have h1' : (x, p) = (T.u c₁, intoUniversal S.C c₁) := by
        letI := D.product g m
        exact dist_le_zero.mp h1
      have h2' : p = intoUniversal S.C c₂ := dist_le_zero.mp h2
      have hx : x = T.u c₁ := congrArg Prod.fst h1'
      have hp : p = intoUniversal S.C c₁ := congrArg Prod.snd h1'
      have hc : c₁ = c₂ := hInj (hp.symm.trans h2')
      subst hc
      subst hx
      exact hq (hN_diag rfl)
    by_cases hZne : Z.Nonempty
    · obtain ⟨q₀, hq₀Z, hq₀Min⟩ := hZ_compact.exists_isMinOn hZne hF_cont.continuousOn
      refine ⟨F q₀, hF_pos q₀ hq₀Z, fun x p c₁ c₂ h1 h2 => ?_⟩
      by_contra hnot
      have hlt : F (x, p, c₁, c₂) < F q₀ := max_lt h1 h2
      have hle : F q₀ ≤ F (x, p, c₁, c₂) := hq₀Min hnot
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hZne
      refine ⟨1, zero_lt_one, fun x p c₁ c₂ _ _ => ?_⟩
      by_contra hnot
      have hmem : (x, p, c₁, c₂) ∈ Z := hnot
      rw [hZne] at hmem
      exact hmem
  obtain ⟨ε, hε, hEpsProp⟩ := hEps
  -- Collapse neighborhood in P.T × P.T
  let U : Set (P.T × P.T) := {w | dist (P.total w.1) (P.total w.2) < ε}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun w : P.T × P.T => dist (P.total w.1) (P.total w.2)) :=
      continuous_dist.comp ((hPatchTop.2.2.1.comp continuous_fst).prod_mk
        (hPatchTop.2.2.1.comp continuous_snd))
    exact isOpen_Iio.preimage hcont
  have hU_diag : Set.diagonal P.T ⊆ U := by
    rintro ⟨z, w⟩ hzw
    change dist (P.total z) (P.total w) < ε
    rw [show z = w from hzw, dist_self]
    exact hε
  obtain ⟨V, hV_open, hb₀V, hCollapse⟩ := ClassCollapse.Basic.proved P (hHol x₀) b₀ U hU_open hU_diag
  -- Use convergence of S.L (T.ψ k) to pick k with domain in P.base '' V and graph ε-close
  letI : MetricSpace (DM.StableClasses g m) := D.curves.curves g m
  have hBaseOpen : IsOpen (P.base '' V) := hPatchTop.2.1 V hV_open
  have hBaseMem : x₀ ∈ P.base '' V := ⟨b₀, hb₀V, hb₀⟩
  have hNhds : P.base '' V ∈ 𝓝 x₀ := hBaseOpen.mem_nhds hBaseMem
  have hEvBase : ∀ᶠ k in atTop, DM.DMcoarsePoint (DM.markedRelation g m) (S.L (T.ψ k)).curve ∈ P.base '' V :=
    (S.conv.comp T.ψmono.tendsto_atTop).eventually hNhds
  have hEvGraph : ∀ᶠ k in atTop,
      @graphClose _ (D.product g m) (S.L (T.ψ k)).image (graph T.u (intoUniversal S.C)) ε :=
    T.graph_tendsto ε hε
  obtain ⟨k, hkBase, hkGraph⟩ := (hEvBase.and hEvGraph).exists
  obtain ⟨b, hbV, hbase_b⟩ := hkBase
  have hIso_k_nonempty : Nonempty (MarkedCurve.Iso (S.L (T.ψ k)).curve.val (P.obj b).val) :=
    (DM.markedIso_iff_nonemptyIso).mp (Quotient.exact hbase_b.symm)
  obtain ⟨e_k⟩ := hIso_k_nonempty
  obtain ⟨φ, hφU, hφFund⟩ := hCollapse b hbV
  -- Build the two maps f₁, f₂ : C(ak.domain.curve.C, X) and show they are pointwise N_X-close
  let ak := a (S.idx (T.ψ k))
  let f₁ : C(ak.domain.curve.C, X) := ⟨ak.u, ak.continuous⟩
  let ekC : C(ak.domain.curve.C, (P.obj b).val.curve.C) := ⟨e_k.hom, e_k.continuous_hom⟩
  let e₀C : C((P.obj b₀).val.curve.C, S.C.val.curve.C) := ⟨e₀.hom, e₀.continuous_hom⟩
  let uC : C(S.C.val.curve.C, X) := ⟨T.u, T.cont⟩
  let f₂ : C(ak.domain.curve.C, X) := uC.comp (e₀C.comp (φ.comp ekC))
  have hCloseMaps : ∀ w : ak.domain.curve.C, (f₁ w, f₂ w) ∈ N_X := by
    intro w
    have hwMem : (ak.u w, intoUniversal (S.L (T.ψ k)).curve w) ∈ (S.L (T.ψ k)).image := ⟨w, rfl⟩
    obtain ⟨q, hqGraph, hqDist⟩ := hkGraph.1 _ hwMem
    obtain ⟨c₁, rfl⟩ := hqGraph
    let c₂ : S.C.val.curve.C := e₀.hom (φ (e_k.hom w))
    have hDistPts : dist (intoUniversal (S.L (T.ψ k)).curve w) (intoUniversal S.C c₂) < ε := by
      have h1 : intoUniversal (S.L (T.ψ k)).curve w = P.total (P.realise b (e_k.hom w)).val := by
        rw [patch_total_realise, ← intoUniversal_iso e_k w]
      have h2 : intoUniversal S.C c₂ = P.total (P.realise b₀ (φ (e_k.hom w))).val := by
        rw [patch_total_realise, ← intoUniversal_iso e₀ (φ (e_k.hom w))]
      rw [h1, h2]
      exact hφU (e_k.hom w)
    exact hEpsProp (ak.u w) (intoUniversal (S.L (T.ψ k)).curve w) c₁ c₂ hqDist hDistPts
  have hHom : ContinuousMap.Homotopic f₁ f₂ := hN_hom f₁ f₂ hCloseMaps
  -- Push the fundamental class from ak to S.C
  obtain ⟨hcont_k, c_k, hc_k_fund, hc_k_eq⟩ := ak.represents
  let νk : C(ak.domain.curve.surface.carrier, ak.domain.curve.C) :=
    ⟨ak.domain.curve.ν, ak.domain.curve.isQuotientMap.continuous⟩
  let νb : C((P.obj b).val.curve.surface.carrier, (P.obj b).val.curve.C) :=
    ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩
  let νb₀ : C((P.obj b₀).val.curve.surface.carrier, (P.obj b₀).val.curve.C) :=
    ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩
  let νS : C(S.C.val.curve.surface.carrier, S.C.val.curve.C) :=
    ⟨S.C.val.curve.ν, S.C.val.curve.isQuotientMap.continuous⟩
  let ekN : C(ak.domain.curve.surface.carrier, (P.obj b).val.curve.surface.carrier) :=
    ⟨e_k.lift, e_k.lift.continuous⟩
  let e₀N : C((P.obj b₀).val.curve.surface.carrier, S.C.val.curve.surface.carrier) :=
    ⟨e₀.lift, e₀.lift.continuous⟩
  let c_b : AN.SingHom.Homology 2 (P.obj b).val.curve.surface.carrier :=
    AN.SingHom.homologyMap ekN 2 c_k
  have hc_b_fund : AN.IsFundamentalClass (P.obj b).val.curve.surface c_b :=
    ClassBiholo.Basic.proved ak.domain.curve.surface (P.obj b).val.curve.surface e_k.lift hc_k_fund
  obtain ⟨c_b₀, hc_b₀_fund, hc_b₀_eq⟩ := hφFund c_b hc_b_fund
  let c_S : AN.SingHom.Homology 2 S.C.val.curve.surface.carrier :=
    AN.SingHom.homologyMap e₀N 2 c_b₀
  have hc_S_fund : AN.IsFundamentalClass S.C.val.curve.surface c_S :=
    ClassBiholo.Basic.proved (P.obj b₀).val.curve.surface S.C.val.curve.surface e₀.lift hc_b₀_fund
  have hcont_S : Continuous (T.u ∘ S.C.val.curve.ν) :=
    T.cont.comp S.C.val.curve.isQuotientMap.continuous
  refine ⟨hcont_S, c_S, hc_S_fund, ?_⟩
  have hek_comm : ekC.comp νk = νb.comp ekN := by
    ext x
    exact e_k.hom_ν x
  have he₀_comm : e₀C.comp νb₀ = νS.comp e₀N := by
    ext x
    exact e₀.hom_ν x
  have h1 : (⟨ak.u ∘ ak.domain.curve.ν, hcont_k⟩ : C(ak.domain.curve.surface.carrier, X)) =
      f₁.comp νk := rfl
  have h2 : (⟨T.u ∘ S.C.val.curve.ν, hcont_S⟩ : C(S.C.val.curve.surface.carrier, X)) =
      uC.comp νS := rfl
  rw [h2, homologyMap_comp]
  have hstep1 : AN.SingHom.homologyMap νS 2 c_S =
      AN.SingHom.homologyMap e₀C 2 (AN.SingHom.homologyMap νb₀ 2 c_b₀) := by
    dsimp only [c_S]
    rw [← homologyMap_comp, ← he₀_comm, homologyMap_comp]
  change AN.SingHom.homologyMap (φ.comp νb) 2 c_b =
    AN.SingHom.homologyMap νb₀ 2 c_b₀ at hc_b₀_eq
  rw [hstep1, ← hc_b₀_eq]
  have hstep2 : AN.SingHom.homologyMap (φ.comp νb) 2 c_b =
      AN.SingHom.homologyMap (φ.comp ekC) 2 (AN.SingHom.homologyMap νk 2 c_k) := by
    dsimp only [c_b]
    rw [← homologyMap_comp, ContinuousMap.comp_assoc, ← hek_comm,
        ← ContinuousMap.comp_assoc, homologyMap_comp]
  rw [hstep2, ← homologyMap_comp, ← homologyMap_comp]
  change AN.SingHom.homologyMap f₂ 2 (AN.SingHom.homologyMap νk 2 c_k) = β
  rw [← ClassHomotopy.Basic.proved hHom, ← homologyMap_comp, ← h1]
  exact hc_k_eq

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Class.Basic
