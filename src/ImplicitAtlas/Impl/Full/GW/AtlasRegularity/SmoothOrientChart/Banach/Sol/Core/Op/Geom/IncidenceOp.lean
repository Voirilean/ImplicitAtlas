import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.GeomFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.BumpSection

/-!
# Codimension-Two Incidence Operator `F_inc` for `SmoothBanachCoreOpGeom`

Constructs the `C¹` incidence operator
`F_inc : ParamSpace setup → (Fin setup.S.stab.ℓ → Fin 2 → ℝ)`
and open neighborhood `U_inc ⊆ R₁` of `0` in `setup.M.U`, proving:
- `F_inc 0 = 0`,
- `ContDiffOn ℝ 1 F_inc (triv.Ω_B ×ˢ U_inc ×ˢ Set.univ)`,
- `F_inc_vert_indep`, `F_inc_vert_ker`, `F_inc_vert_surj` (via `exists_bump_section`),
- `F_inc_eq_zero_iff` using `triv.π_N_mark`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)}

/-- Continuous linear equivalence identifying `ℝ × ℝ` with `Fin 2 → ℝ`. -/
def prodToFin2 : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun q := ![q.1, q.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := (v 0, v 1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prod_mk (continuous_apply 1)

/-- Local codimension-two defining data for `setup.S.stab.D` at `setup.a.val.u (setup.S.stab.y j)`. -/
structure LocalIncidenceChart (setup : SmoothSliceSetup x) (j : Fin setup.S.stab.ℓ) where
  chart : PartialHomeomorph X V
  mem_atlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X
  mem_source : setup.a.val.u (setup.S.stab.y j) ∈ chart.source
  proj : V →L[ℝ] ℝ × ℝ
  surj_normal : Function.Surjective
    (proj.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chart (setup.a.val.u (setup.S.stab.y j))))
  ker_normal : setup.S.stab.D.tangent (setup.a.val.u (setup.S.stab.y j)) =
    LinearMap.ker
      (proj.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chart (setup.a.val.u (setup.S.stab.y j)))).toLinearMap
  mem_interior_iff : ∀ q ∈ chart.source,
    q ∈ setup.S.stab.D.interior ↔ proj (chart q) = 0

/-- Extract a `LocalIncidenceChart` at each auxiliary stabilizing point `y j`. -/
def getLocalIncidenceChart (setup : SmoothSliceSetup x) (j : Fin setup.S.stab.ℓ) :
    LocalIncidenceChart setup j := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  have hj := setup.S.stab.hits j
  have hex := setup.S.stab.D.localModel (setup.a.val.u (setup.S.stab.y j)) hj.1
  let c := hex.choose
  have hc_spec := hex.choose_spec
  let p := hc_spec.2.2.choose
  have hp_spec := hc_spec.2.2.choose_spec
  have hmem : ∀ q ∈ c.source, q ∈ setup.S.stab.D.interior ↔ p (c q) = 0 := by
    rcases hp_spec.2.2.2 with ⟨_, hq⟩ | ⟨hb, _⟩
    · intro q hqs
      exact ⟨fun h => (hq q hqs).1.mp h.1, fun h => ⟨(hq q hqs).1.mpr h, (hq q hqs).2⟩⟩
    · exact (hj.2 hb).elim
  exact {
    chart := c
    mem_atlas := hc_spec.1
    mem_source := hc_spec.2.1
    proj := p
    surj_normal := hp_spec.2.1
    ker_normal := hp_spec.2.2.1
    mem_interior_iff := hmem
  }

/-- Bundled incidence operator data on an open neighborhood `U_inc ⊆ R₁` of `0`. -/
structure IncidenceOpData (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    (R₁ : Set setup.M.U) where
  U_inc : Set setup.M.U
  isOpen_U_inc : IsOpen U_inc
  zero_mem_U_inc : (0 : setup.M.U) ∈ U_inc
  U_inc_sub : U_inc ⊆ R₁
  F_inc : ParamSpace setup → (Fin setup.S.stab.ℓ → Fin 2 → ℝ)
  F_inc_zero : F_inc 0 = 0
  contDiffOn_F_inc : ContDiffOn ℝ 1 F_inc (triv.Ω_B ×ˢ U_inc ×ˢ Set.univ)
  F_inc_vert_indep : ∀ (u : setup.M.U) (e : setup.M.E),
    fderiv ℝ F_inc 0 (0, u, e) = fderiv ℝ F_inc 0 (0, u, 0)
  F_inc_vert_ker : ∀ (u : setup.M.U),
    fderiv ℝ F_inc 0 (0, u, 0) = 0 ↔
      ∀ i, setup.M.ξ u (setup.S.stab.y i) ∈
        setup.S.stab.D.tangent (setup.a.val.u (setup.S.stab.y i))
  F_inc_vert_surj :
    Function.Surjective (fun u : setup.M.U => fderiv ℝ F_inc 0 (0, u, 0))
  F_inc_eq_zero_iff : ∀ w ∈ triv.Ω_B ×ˢ U_inc ×ˢ Set.univ,
    F_inc w = 0 ↔ ∀ j : Fin setup.S.stab.ℓ,
      vary setup.ch.toCoordinates w.2.1
        (setup.a.val.domain.curve.ν (triv.π_N (setup.S.P.F.mark (Fin.natAdd n j) (triv.b₀ w.1)))) ∈
        setup.S.stab.D.interior

/-- Construct `IncidenceOpData` from joint `C¹` regularity of `vary` on `Set.univ ×ˢ R₁`. -/
def buildIncidenceOp (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    {R₁ : Set setup.M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : setup.M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : setup.a.val.domain.curve.N × setup.M.U =>
          vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁)) :
    IncidenceOpData setup triv R₁ := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.smooth
  let loc : ∀ j : Fin setup.S.stab.ℓ, LocalIncidenceChart setup j :=
    fun j => getLocalIncidenceChart setup j
  -- For each `j`, `u ↦ vary c u (y j)` is `C¹` on `R₁`.
  have hvary_y : ∀ j : Fin setup.S.stab.ℓ,
      ContMDiffOn 𝓘(ℝ, setup.M.U) 𝓘(ℝ, V) 1
        (fun u : setup.M.U => vary setup.ch.toCoordinates u (setup.S.stab.y j)) R₁ := fun j => by
    let zj := branchAt setup.a.val.domain (setup.S.stab.y j)
    have hν : setup.a.val.domain.curve.ν zj = setup.S.stab.y j :=
      branchAt_spec setup.a.val.domain (setup.S.stab.y j)
    have hvary' : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1
        (fun q : setup.a.val.domain.curve.N × setup.M.U =>
          vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁) := by exact_mod_cast hvary
    have hpair : ContMDiffOn 𝓘(ℝ, setup.M.U) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 1
        (fun u : setup.M.U => (zj, u)) R₁ :=
      contMDiffOn_const.prod_mk contMDiffOn_id
    have hcomp := hvary'.comp hpair (fun u hu => ⟨mem_univ _, hu⟩)
    simpa only [Function.comp_def, hν] using hcomp
  let U_inc : Set setup.M.U :=
    R₁ ∩ ⋂ j : Fin setup.S.stab.ℓ,
      (fun u : setup.M.U => vary setup.ch.toCoordinates u (setup.S.stab.y j)) ⁻¹' (loc j).chart.source
  have hU_inc_open : IsOpen U_inc := by
    have heq : U_inc = R₁ ∩ ⋂ j : Fin setup.S.stab.ℓ,
        (R₁ ∩ (fun u : setup.M.U => vary setup.ch.toCoordinates u (setup.S.stab.y j)) ⁻¹'
          (loc j).chart.source) := by
      ext u; simp only [U_inc, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => ⟨h1, h2 j⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j => (h2 j).2⟩⟩
    rw [heq]
    exact hR₁_open.inter (isOpen_iInter_of_finite fun j =>
      (hvary_y j).continuousOn.isOpen_inter_preimage hR₁_open (loc j).chart.open_source)
  have h0U_inc : (0 : setup.M.U) ∈ U_inc := by
    refine ⟨h0R₁, mem_iInter.2 fun j => ?_⟩
    simp only [mem_preimage, vary_zero]
    exact (loc j).mem_source
  let F_inc : ParamSpace setup → (Fin setup.S.stab.ℓ → Fin 2 → ℝ) :=
    fun w j => prodToFin2 ((loc j).proj ((loc j).chart
      (vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j))))
  let B_set : Set (ParamSpace setup) := triv.Ω_B ×ˢ U_inc ×ˢ Set.univ
  have hB_open : IsOpen B_set := triv.isOpen_Ω_B.prod (hU_inc_open.prod isOpen_univ)
  have h0B : (0 : ParamSpace setup) ∈ B_set := ⟨triv.zero_mem_Ω_B, h0U_inc, mem_univ _⟩
  have hF_zero : F_inc 0 = 0 := by
    funext j
    have h0 : (loc j).proj ((loc j).chart (setup.a.val.u (setup.S.stab.y j))) = 0 :=
      ((loc j).mem_interior_iff _ (loc j).mem_source).mp (setup.S.stab.hits j)
    simp only [F_inc, Prod.snd_zero, Prod.fst_zero, vary_zero, h0, map_zero, Pi.zero_apply]
  have hF_cd : ContDiffOn ℝ 1 F_inc B_set := by
    refine contDiffOn_pi.2 fun j => ?_
    have hv_w : ContMDiffOn 𝓘(ℝ, ParamSpace setup) 𝓘(ℝ, V) 1
        (fun w : ParamSpace setup => vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j)) B_set :=
      (hvary_y j).comp ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn.of_le le_top)
        (fun w hw => hw.2.1.1)
    have hc_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) 1 (loc j).chart (loc j).chart.source :=
      (contMDiffOn_of_mem_maximalAtlas (loc j).mem_atlas).of_le (by simp)
    have hcomp1 : ContMDiffOn 𝓘(ℝ, ParamSpace setup) 𝓘(ℝ, V) 1
        (fun w : ParamSpace setup =>
          (loc j).chart (vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j))) B_set :=
      hc_sm.comp hv_w (fun w hw => mem_iInter.1 hw.2.1.2 j)
    have hlin : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin 2 → ℝ) 1 (prodToFin2.toContinuousLinearMap.comp (loc j).proj) :=
      ((prodToFin2.toContinuousLinearMap.comp (loc j).proj).contDiff.of_le le_top).contMDiff
    exact (hlin.comp_contMDiffOn hcomp1).contDiffOn
  have hF_diff0 : DifferentiableAt ℝ F_inc 0 :=
    (hF_cd.contDiffAt (hB_open.mem_nhds h0B)).differentiableAt (by simp)
  have hfderiv_eval : ∀ (u : setup.M.U) (e : setup.M.E) (j : Fin setup.S.stab.ℓ),
      fderiv ℝ F_inc 0 (0, u, e) j =
        prodToFin2 ((loc j).proj
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))
            (setup.M.ξ u (setup.S.stab.y j)))) := by
    intro u e j
    let Fj : ParamSpace setup → (Fin 2 → ℝ) := fun w => F_inc w j
    let pr : (Fin setup.S.stab.ℓ → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin setup.S.stab.ℓ => Fin 2 → ℝ) j
    have hFj_has : HasFDerivAt Fj (pr.comp (fderiv ℝ F_inc 0)) 0 :=
      pr.hasFDerivAt.comp (0 : ParamSpace setup) hF_diff0.hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ => t • ((0, u, e) : ParamSpace setup)) (0, u, e) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((0, u, e) : ParamSpace setup)
    have h1 : HasDerivAt (fun t : ℝ => Fj (t • ((0, u, e) : ParamSpace setup)))
        (fderiv ℝ F_inc 0 (0, u, e) j) 0 := by
      have hFj0 : HasFDerivAt Fj (pr.comp (fderiv ℝ F_inc 0))
          ((0 : ℝ) • ((0, u, e) : ParamSpace setup)) := by
        rw [zero_smul]; exact hFj_has
      exact hFj0.comp_hasDerivAt (0 : ℝ) hray
    -- On the other hand, `Fj (t • (0, u, e)) = prodToFin2 (proj (chart (exp (a.u (y j)) (t • M.ξ u (y j)))))`.
    have hEq_ray : (fun t : ℝ => Fj (t • ((0, u, e) : ParamSpace setup))) =
        fun t : ℝ => prodToFin2 ((loc j).proj ((loc j).chart
          (setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) (t • setup.M.ξ u (setup.S.stab.y j))))) := by
      funext t
      simp only [Fj, F_inc, vary, Prod.smul_snd, Prod.smul_fst, _root_.map_smul, Pi.smul_apply]
    have hexp_d : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V)
        (fun v : V => setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) v) (0 : V) :=
      mdifferentiableAt_exp_zero setup.ch.toCoordinates (setup.a.val.u (setup.S.stab.y j))
    have hchart_d : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart
        (setup.a.val.u (setup.S.stab.y j)) :=
      ((contMDiffOn_of_mem_maximalAtlas (loc j).mem_atlas).contMDiffAt
        ((loc j).chart.open_source.mem_nhds (loc j).mem_source)).mdifferentiableAt (by simp)
    let vj : V := setup.M.ξ u (setup.S.stab.y j)
    have hrayV : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ => t • vj) 0
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) vj) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const vj).hasMFDerivAt
    have hexp_has : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V)
        (fun v : V => setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) v) ((0 : ℝ) • vj)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
          (fun v : V => setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) v) (0 : V)) := by
      rw [zero_smul]; exact hexp_d.hasMFDerivAt
    have hstep1 := hexp_has.comp (0 : ℝ) hrayV
    have hchart_has : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart
        (setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) ((0 : ℝ) • vj))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))) := by
      rw [zero_smul, setup.ch.based]; exact hchart_d.hasMFDerivAt
    have hstep2 := hchart_has.comp (0 : ℝ) hstep1
    have hstep3 := ((prodToFin2.toContinuousLinearMap.comp (loc j).proj).hasFDerivAt.hasMFDerivAt).comp
      (0 : ℝ) hstep2
    have h2 : HasDerivAt (fun t : ℝ => Fj (t • ((0, u, e) : ParamSpace setup)))
        (prodToFin2 ((loc j).proj
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j)) vj))) 0 := by
      rw [hEq_ray]
      have hfd := hstep3.hasFDerivAt.hasDerivAt
      have hval : ((((prodToFin2.toContinuousLinearMap.comp (loc j).proj).comp
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))).comp
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
              (fun v : V => setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) v) (0 : V)).comp
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) vj))))) (1 : ℝ)) =
          prodToFin2 ((loc j).proj
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j)) vj)) := by
        change prodToFin2 ((loc j).proj
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
              (fun v : V => setup.ch.exp (setup.a.val.u (setup.S.stab.y j)) v) (0 : V)
              ((1 : ℝ) • vj)))) = _
        rw [one_smul, setup.ch.linearization]
      rwa [hval] at hfd
    exact h1.unique h2
  have hsurj : Function.Surjective (fun u : setup.M.U => fderiv ℝ F_inc 0 (0, u, 0)) := by
    intro v
    have hν_inj : Function.Injective setup.a.val.domain.curve.ν := by
      intro z₁ z₂ heq; by_contra hne
      have hnode : setup.a.val.domain.curve.ν z₁ ∈ setup.a.val.domain.curve.nodes :=
        ⟨z₁, z₂, hne, rfl, heq.symm⟩
      rw [setup.a_smooth] at hnode; exact hnode
    have hy_inj : Function.Injective setup.S.stab.y := by
      intro j₁ j₂ heq
      have h2 := setup.S.stab.legal.1 (a₁ := Fin.natAdd n j₁) (a₂ := Fin.natAdd n j₂)
        (by simpa [finSumFinEquiv_symm_apply_natAdd] using heq)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h2))
    have hpiece : ∀ j : Fin setup.S.stab.ℓ, ∃ u_j : setup.M.U,
        fderiv ℝ F_inc 0 (0, u_j, 0) j = v j ∧
        ∀ k : Fin setup.S.stab.ℓ, k ≠ j → fderiv ℝ F_inc 0 (0, u_j, 0) k = 0 := by
      intro j
      obtain ⟨vec_j, hvec_j⟩ := (loc j).surj_normal (prodToFin2.symm (v j))
      have hy_ns : setup.S.stab.y j ∉ specialPoints setup.a.val.domain :=
        (setup.S.stab.transverse.2.2 (setup.S.stab.y j) (setup.S.stab.hits j).1).1
      let W_N : Set setup.a.val.domain.curve.N :=
        (⋃ (k : Fin setup.S.stab.ℓ) (_ : k ≠ j), {branchAt setup.a.val.domain (setup.S.stab.y k)})ᶜ
      have hW_open : IsOpen W_N :=
        (Set.Finite.isClosed (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
          Set.finite_singleton _)).isOpen_compl
      have hz_mem : branchAt setup.a.val.domain (setup.S.stab.y j) ∈ W_N := by
        simp only [W_N, mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
        intro k hkj heq
        have hyeq : setup.S.stab.y j = setup.S.stab.y k := by
          rw [← branchAt_spec setup.a.val.domain (setup.S.stab.y j),
              ← branchAt_spec setup.a.val.domain (setup.S.stab.y k), heq]
        exact hkj (hy_inj hyeq).symm
      obtain ⟨u_j, hu_val, hu_supp⟩ :=
        exists_bump_section setup.M (setup.S.stab.y j) hy_ns W_N hW_open hz_mem vec_j
      refine ⟨u_j, ?_, ?_⟩
      · rw [hfderiv_eval, hu_val]
        change prodToFin2 (((loc j).proj.comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j)))) vec_j) = v j
        rw [hvec_j, prodToFin2.apply_symm_apply]
      · intro k hkj
        have hnotmem : setup.S.stab.y k ∉ setup.a.val.domain.curve.ν '' W_N := by
          rintro ⟨z, hzW, hνz⟩
          have hz_eq : z = branchAt setup.a.val.domain (setup.S.stab.y k) :=
            hν_inj (hνz.trans (branchAt_spec setup.a.val.domain (setup.S.stab.y k)).symm)
          subst hz_eq; exact hzW (mem_iUnion₂.2 ⟨k, hkj, rfl⟩)
        rw [hfderiv_eval, hu_supp (setup.S.stab.y k) hnotmem, map_zero, map_zero, map_zero]
    choose u_j hu_diag hu_off using hpiece
    refine ⟨∑ j : Fin setup.S.stab.ℓ, u_j j, ?_⟩
    funext k
    have hsum_zero : ((0 : BaseModel g (n + setup.S.stab.ℓ)),
        ∑ j : Fin setup.S.stab.ℓ, u_j j, (0 : setup.M.E)) =
        ∑ j : Fin setup.S.stab.ℓ, ((0 : BaseModel g (n + setup.S.stab.ℓ)), u_j j, (0 : setup.M.E)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum, Finset.sum_const_zero]
      · rw [Prod.snd_sum, Prod.fst_sum]
      · rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_const_zero]
    change fderiv ℝ F_inc 0 (0, ∑ j : Fin setup.S.stab.ℓ, u_j j, 0) k = v k
    rw [hsum_zero, map_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · exact hu_diag k
    · intro j _ hjk; exact hu_off j k hjk.symm
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  exact {
    U_inc := U_inc, isOpen_U_inc := hU_inc_open, zero_mem_U_inc := h0U_inc
    U_inc_sub := inter_subset_left, F_inc := F_inc, F_inc_zero := hF_zero, contDiffOn_F_inc := hF_cd
    F_inc_vert_indep := fun u e => by funext j; rw [hfderiv_eval u e j, hfderiv_eval u 0 j]
    F_inc_vert_ker := fun u => by
      constructor
      · intro h0 j
        have hj : fderiv ℝ F_inc 0 (0, u, 0) j = 0 := congrFun h0 j
        rw [hfderiv_eval] at hj
        rw [(loc j).ker_normal]
        exact prodToFin2.injective (hj.trans (map_zero _).symm)
      · intro htan
        funext j
        rw [hfderiv_eval]
        have hj := htan j
        rw [(loc j).ker_normal] at hj
        have hj' : ((loc j).proj.comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))))
          (setup.M.ξ u (setup.S.stab.y j)) = 0 := LinearMap.mem_ker.mp hj
        change prodToFin2 (((loc j).proj.comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc j).chart (setup.a.val.u (setup.S.stab.y j))))
          (setup.M.ξ u (setup.S.stab.y j))) = 0
        rw [hj', map_zero]
    F_inc_vert_surj := hsurj
    F_inc_eq_zero_iff := fun w hw => by
      constructor
      · intro h0 j
        rw [triv.π_N_mark w.1 hw.1 j]
        have hsrc : vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j) ∈ (loc j).chart.source :=
          mem_iInter.1 hw.2.1.2 j
        rw [(loc j).mem_interior_iff _ hsrc]
        have hj : F_inc w j = 0 := congrFun h0 j
        exact prodToFin2.injective (hj.trans (map_zero _).symm)
      · intro hint
        funext j
        have hj := hint j
        rw [triv.π_N_mark w.1 hw.1 j] at hj
        have hsrc : vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j) ∈ (loc j).chart.source :=
          mem_iInter.1 hw.2.1.2 j
        have hp0 : (loc j).proj ((loc j).chart
            (vary setup.ch.toCoordinates w.2.1 (setup.S.stab.y j))) = 0 :=
          ((loc j).mem_interior_iff _ hsrc).mp hj
        simp only [F_inc, hp0, map_zero, Pi.zero_apply]
  }

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom
