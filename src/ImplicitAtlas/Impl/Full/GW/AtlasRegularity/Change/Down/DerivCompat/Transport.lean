import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main

/-!
# Chart-trivialization helpers and `t = 0` derivative of parallel transport

Provides:
* `triv_snd_eq_mfderiv` and `triv_symm_eq_mfderiv`: identifies the fibre coordinate of
  `trivializationAt V (TangentSpace 𝓘(ℝ, V)) x` with `mfderiv (chartAt V x)` and its inverse with
  `mfderiv (chartAt V x).symm`.
* `hasDerivAt_transport_of_zero`: if `R : ℝ → V` satisfies `R 0 = 0` and `HasDerivAt R R' 0`,
  then parallel-transporting `mfderiv (chartAt V x).symm (chartAt V x (c.exp x (t • ξ))) (R t)`
  along `t • ξ` has `t = 0` derivative `R'`, independent of `c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section Transport

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- `mfderiv (chartAt V x) x = id`. -/
lemma mfderiv_chartAt_self [IsManifold 𝓘(ℝ, V) ∞ X] (x : X) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x = ContinuousLinearMap.id ℝ V := by
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x :=
    (hch.mdifferentiableOn (by simp) _ hx).mdifferentiableAt ((chartAt V x).open_source.mem_nhds hx)
  rw [mfderiv, if_pos hmd]
  have hid : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (chartAt V x) =ᶠ[𝓝 (chartAt V x x)] id := by
    filter_upwards [(chartAt V x).open_target.mem_nhds ((chartAt V x).map_source hx)] with q hq
    simp [writtenInExtChartAt, extChartAt, (chartAt V x).right_inv hq]
  have h1 : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (chartAt V x))
      (range 𝓘(ℝ, V)) (extChartAt 𝓘(ℝ, V) x x) = ContinuousLinearMap.id ℝ V := by
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (chartAt V x)) (chartAt V x x) = _
    rw [hid.fderiv_eq, fderiv_id]
  exact h1

/-- `mfderiv (chartAt V x).symm (chartAt V x x) = id`. -/
lemma mfderiv_chartAt_symm_self [IsManifold 𝓘(ℝ, V) ∞ X] (x : X) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x x) =
      ContinuousLinearMap.id ℝ V := by
  have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((chartAt V x).symm ∘ chartAt V x) x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x x)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x) :=
    mfderiv_comp x
      ((hchi.mdifferentiableOn (by simp) _ htx).mdifferentiableAt
        ((chartAt V x).open_target.mem_nhds htx))
      ((hch.mdifferentiableOn (by simp) _ hx).mdifferentiableAt
        ((chartAt V x).open_source.mem_nhds hx))
  have hid : ((chartAt V x).symm ∘ chartAt V x) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((chartAt V x).open_source.mem_nhds hx)
      (fun q hq => (chartAt V x).left_inv hq)
  rw [hid.mfderiv_eq, mfderiv_id, mfderiv_chartAt_self] at hcomp
  ext v
  have h1 := congrArg (fun L => L v) hcomp
  simpa using h1.symm

/-- On `(chartAt V x).source`, `mfderiv (chartAt V x) y` agrees with the fibre coordinate of
`trivializationAt V (TangentSpace 𝓘(ℝ, V)) x`. -/
lemma triv_snd_eq_mfderiv [IsManifold 𝓘(ℝ, V) ∞ X] (x y : X)
    (hy : y ∈ (chartAt V x).source) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
      (⟨y, v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) y v := by
  rw [LocalAddition.triv_apply (V := V) x y v]
  have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) y :=
    (hch.mdifferentiableOn (by simp) _ hy).mdifferentiableAt ((chartAt V x).open_source.mem_nhds hy)
  rw [mfderiv, if_pos hmd]
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- Inverse of `mfderiv (chartAt V x) y` on `(chartAt V x).source`. -/
lemma mfderiv_chartAt_symm_comp [IsManifold 𝓘(ℝ, V) ∞ X] (x y : X)
    (hy : y ∈ (chartAt V x).source) (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x y)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) y v) = v := by
  have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hty : chartAt V x y ∈ (chartAt V x).target := (chartAt V x).map_source hy
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) y
    ((hchi.mdifferentiableOn (by simp) _ hty).mdifferentiableAt
      ((chartAt V x).open_target.mem_nhds hty))
    ((hch.mdifferentiableOn (by simp) _ hy).mdifferentiableAt
      ((chartAt V x).open_source.mem_nhds hy))
  have hid : ((chartAt V x).symm ∘ chartAt V x) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem ((chartAt V x).open_source.mem_nhds hy)
      (fun q hq => (chartAt V x).left_inv hq)
  have h1 := congrArg (fun L => L v) (hcomp.symm.trans (by rw [hid.mfderiv_eq, mfderiv_id]))
  simpa using h1

/-- On `(chartAt V x).target`, the inverse trivialization sends `((chartAt V x).symm p, q)` to
`⟨(chartAt V x).symm p, mfderiv (chartAt V x).symm p q⟩`. -/
lemma triv_symm_eq_mfderiv [IsManifold 𝓘(ℝ, V) ∞ X] (x : X) (p q : V)
    (hp : p ∈ (chartAt V x).target) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x).toPartialHomeomorph.symm
      ((chartAt V x).symm p, q) =
      (⟨(chartAt V x).symm p, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm p q⟩ :
        TangentBundle 𝓘(ℝ, V) X) := by
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
  let y : X := (chartAt V x).symm p
  have hy : y ∈ (chartAt V x).source := (chartAt V x).map_target hp
  have hy_base : y ∈ e.baseSet := hy
  have hmem : (y, q) ∈ e.target := e.mem_target.2 hy_base
  have hproj : (e.toPartialHomeomorph.symm (y, q)).1 = y := e.proj_symm_apply hmem
  have h1 : (e (e.toPartialHomeomorph.symm (y, q))).2 = q :=
    congrArg Prod.snd (e.apply_symm_apply hmem)
  have heq : e.toPartialHomeomorph.symm (y, q) =
      (⟨y, (e.toPartialHomeomorph.symm (y, q)).2⟩ : TangentBundle 𝓘(ℝ, V) X) :=
    Bundle.TotalSpace.ext hproj (heq_of_eq rfl)
  rw [heq, triv_snd_eq_mfderiv x y hy] at h1
  have h2 : (e.toPartialHomeomorph.symm (y, q)).2 =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm p q := by
    have hinv := mfderiv_chartAt_symm_comp x y hy (e.toPartialHomeomorph.symm (y, q)).2
    rw [h1, (chartAt V x).right_inv hp] at hinv
    exact hinv.symm
  exact Bundle.TotalSpace.ext hproj (heq_of_eq h2)

/-- Parallel transport drops out at `t = 0` when the transported vector vanishes at `t = 0`. -/
theorem hasDerivAt_transport_of_zero {M : Model a k p} (c : Coordinates M)
    (x : X) (ξ : V) {R : ℝ → V} {R' : V} (hR0 : R 0 = 0) (hR : HasDerivAt R R' 0) :
    HasDerivAt
      (fun t : ℝ =>
        (c.transport x (t • ξ)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            ((chartAt V x) (c.exp x (t • ξ))) (R t)) : V))
      R' 0 := by
  letI := J.ac.manifold
  let T : ℝ × V → V := fun q =>
    (c.transport x (q.1 • ξ)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
        ((chartAt V x) (c.exp x (q.1 • ξ))) q.2) : V)
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hT_diff : DifferentiableAt ℝ T (0, 0) := by
    let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
    let ι₁ : ℝ × V → TangentBundle 𝓘(ℝ, V) X × V := fun q =>
      (e.toPartialHomeomorph.symm (x, q.1 • ξ), q.2)
    let F_tr : TangentBundle 𝓘(ℝ, V) X × V → TangentBundle 𝓘(ℝ, V) X := fun r =>
      ⟨r.1.1, c.transport r.1.1 r.1.2
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
          ((chartAt V x) (c.exp r.1.1 r.1.2)) r.2)⟩
    have hι_eq : ∀ q : ℝ × V, ι₁ q = (⟨x, q.1 • ξ⟩, q.2) := by
      intro q
      ext1
      · change e.toPartialHomeomorph.symm (x, q.1 • ξ) = ⟨x, q.1 • ξ⟩
        have h1 := triv_symm_eq_mfderiv x (chartAt V x x) (q.1 • ξ) htx
        rw [(chartAt V x).left_inv hx, mfderiv_chartAt_symm_self x] at h1
        exact h1
      · rfl
    have hι₁_sm : ContMDiffAt (𝓘(ℝ, ℝ × V)) (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) ∞ ι₁ (0, 0) := by
      have hsymm : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
          e.toPartialHomeomorph.symm e.target :=
        Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e
      have hpair : ContMDiffAt (𝓘(ℝ, ℝ × V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
          (fun q : ℝ × V => (x, q.1 • ξ)) (0, 0) :=
        contMDiffAt_const.prod_mk ((contDiff_fst.smul contDiff_const).contMDiff.contMDiffAt)
      have hmem : (x, (0 : ℝ) • ξ) ∈ e.target := e.mem_target.2 hx
      exact ((hsymm.contMDiffAt (e.open_target.mem_nhds hmem)).comp (0, 0) hpair).prod_mk
        contDiff_snd.contMDiff.contMDiffAt
    have hF_sm : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞ F_tr (ι₁ (0, 0)) := by
      rw [hι_eq (0, 0), zero_smul]
      exact c.smoothTransport x 0
    have hcomp1 := hF_sm.comp (0, 0) hι₁_sm
    have hF0_mem : F_tr (ι₁ (0, 0)) ∈ e.source := by
      rw [hι_eq (0, 0)]
      exact e.mem_source.2 hx
    have htriv : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ e (F_tr (ι₁ (0, 0))) :=
      (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
        (e.open_source.mem_nhds hF0_mem)
    have hcomp2 : ContMDiffAt (𝓘(ℝ, ℝ × V)) 𝓘(ℝ, V) ∞
        (fun q : ℝ × V => (e (F_tr (ι₁ q))).2) (0, 0) :=
      contMDiffAt_snd.comp (0, 0) (htriv.comp (0, 0) hcomp1)
    have hT_eq : T = fun q : ℝ × V => (e (F_tr (ι₁ q))).2 := by
      funext q
      have hF_q : F_tr (ι₁ q) = ⟨x, T q⟩ := by
        simp only [F_tr, hι_eq q, T]
      rw [hF_q, triv_snd_eq_mfderiv x x hx, mfderiv_chartAt_self]
      rfl
    rw [hT_eq]
    exact (contMDiffAt_iff_contDiffAt.mp hcomp2).differentiableAt (by simp)
  have h1 : fderiv ℝ T (0, 0) (1, 0) = 0 := by
    have hconst : HasDerivAt (fun t : ℝ => T (t, 0)) 0 0 := by
      have hzero : (fun t : ℝ => T (t, 0)) = fun _ => 0 := by funext t; simp [T]
      rw [hzero]
      exact hasDerivAt_const 0 0
    have hcomp : HasDerivAt (fun t : ℝ => T (t, 0)) (fderiv ℝ T (0, 0) (1, 0)) 0 := by
      simpa [Function.comp] using hT_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) (0 : V)))
    exact hcomp.unique hconst
  have h2 : fderiv ℝ T (0, 0) (0, R') = R' := by
    have hlin : HasDerivAt (fun s : ℝ => T (0, s • R')) R' 0 := by
      have heq : (fun s : ℝ => T (0, s • R')) = fun s => s • R' := by
        funext s
        change (c.transport x ((0 : ℝ) • ξ)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            ((chartAt V x) (c.exp x ((0 : ℝ) • ξ))) (s • R')) : V) = s • R'
        rw [zero_smul, c.based, mfderiv_chartAt_symm_self x]
        exact c.identity x (s • R')
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const R'
    have hγ2 : HasDerivAt (fun s : ℝ => ((0 : ℝ), s • R')) (0, R') 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const R')
    have hT_at2 : HasFDerivAt T (fderiv ℝ T (0, 0)) ((0 : ℝ), (0 : ℝ) • R') := by
      rw [zero_smul]; exact hT_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => T (0, s • R')) (fderiv ℝ T (0, 0) (0, R')) 0 := by
      simpa [Function.comp] using hT_at2.comp_hasDerivAt (0 : ℝ) hγ2
    exact hcomp.unique hlin
  have hγ : HasDerivAt (fun t : ℝ => (t, R t)) (1, R') 0 := (hasDerivAt_id (0 : ℝ)).prod hR
  have hT_at : HasFDerivAt T (fderiv ℝ T (0, 0)) (0, R 0) := by
    rw [hR0]; exact hT_diff.hasFDerivAt
  have hres : HasDerivAt (fun t : ℝ => T (t, R t)) (fderiv ℝ T (0, 0) (1, R')) 0 := by
    simpa [Function.comp] using hT_at.comp_hasDerivAt (0 : ℝ) hγ
  have hval : fderiv ℝ T (0, 0) (1, R') = R' := by
    have hsplit : (1, R') = ((1 : ℝ), (0 : V)) + ((0 : ℝ), R') := by simp
    rw [hsplit, map_add, h1, h2, zero_add]
  rwa [hval] at hres

end Transport

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
