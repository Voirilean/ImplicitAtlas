import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.TangentOps
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Center
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Germ

/-! Solving a transverse point constraint on a moving line, Pardon B.5. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem local_solve {P A B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hdimAB : Module.finrank ℝ A = Module.finrank ℝ B) {a₀ : P} {z : A} (F : P × A → B)
    (hs : ContDiffAt ℝ ∞ F (a₀,z)) (hz : F (a₀,z) = 0)
    (hd : Function.Surjective (fderiv ℝ (fun u => F (a₀,u)) z)) :
    ∃ γ : P → A, ContDiffAt ℝ ∞ γ a₀ ∧ γ a₀ = z ∧ ∀ᶠ t in 𝓝 a₀, F (t,γ t) = 0 := by
  letI := FiniteDimensional.complete ℝ P
  letI := FiniteDimensional.complete ℝ A
  let a : P × A := (a₀,z)
  let G : P × A → P × B := fun x => (x.1,F x)
  have hG : ContDiffAt ℝ ∞ G a := contDiffAt_fst.prod hs
  let L := fderiv ℝ G a
  have he : HasFDerivAt (fun u : A => (a₀,u))
      ((0 : A →L[ℝ] P).prod (ContinuousLinearMap.id ℝ A)) z :=
    (hasFDerivAt_const a₀ z (𝕜 := ℝ)).prod (hasFDerivAt_id _)
  have hcomp := (hs.differentiableAt (by simp)).hasFDerivAt.comp z he
  have hL (t : P) (v : A) : L (t,v) = (t,fderiv ℝ F a (t,v)) := by
    have h : HasFDerivAt G ((ContinuousLinearMap.fst ℝ P A).prod (fderiv ℝ F a)) a :=
      (ContinuousLinearMap.fst ℝ P A).hasFDerivAt.prod
        (hs.differentiableAt (by simp)).hasFDerivAt
    unfold L
    rw [h.fderiv]
    rfl
  have hsur : Function.Surjective L := by
    rintro ⟨t,b⟩
    obtain ⟨v,hv⟩ := hd (b - fderiv ℝ F a (t,0))
    change fderiv ℝ (F ∘ fun u => (a₀,u)) z v = _ at hv
    rw [hcomp.fderiv] at hv
    change fderiv ℝ F a (0,v) = _ at hv
    refine ⟨(t,v), ?_⟩
    rw [hL]
    refine Prod.ext rfl ?_
    change fderiv ℝ F a (t,v) = b
    rw [show (t,v) = ((0:P),v) + (t,(0:A)) by simp, map_add, hv, sub_add_cancel]
  have hdim : Module.finrank ℝ (P × A) = Module.finrank ℝ (P × B) := by
    simp [Module.finrank_prod, hdimAB]
  have hinj : Function.Injective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv
  have hdG : HasFDerivAt G (e : (P × A) →L[ℝ] (P × B)) a :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  let p := hG.toPartialHomeomorph G hdG (by simp)
  have hp : a ∈ p.source := hG.mem_toPartialHomeomorph_source hdG (by simp)
  have hm : G a ∈ p.target := p.map_source hp
  have hl : p.symm (G a) = a := p.left_inv hp
  have hi : ContDiffAt ℝ ∞ p.symm (G a) :=
    p.contDiffAt_symm hm (by rw [hl]; exact hdG) (by rw [hl]; exact hG)
  let q := fun t : P => (t, (0 : B))
  have h0 : G a = q a₀ := Prod.ext rfl hz
  rw [h0] at hm hl hi
  have hq : ContDiffAt ℝ ∞ q a₀ := contDiffAt_id.prod contDiffAt_const
  refine ⟨fun t => (p.symm (q t)).2, (hi.comp (f := q) a₀ hq).snd, congrArg Prod.snd hl, ?_⟩
  filter_upwards [hq.continuousAt.eventually (p.open_target.mem_nhds hm)] with t ht
  have h : G (p.symm (q t)) = q t := p.right_inv ht
  have h1 : (p.symm (q t)).1 = t := congrArg Prod.fst h
  have heq : (t,(p.symm (q t)).2) = p.symm (q t) := Prod.ext h1.symm rfl
  rw [heq]
  exact congrArg Prod.snd h

theorem plane_ift {z : PlaneCoord} (F : ℝ × PlaneCoord → ℝ × ℝ)
    (hs : ContDiffAt ℝ ∞ F (0,z)) (hz : F (0,z) = 0)
    (hd : Function.Surjective (fderiv ℝ (fun u => F (0,u)) z)) :
    ∃ γ : ℝ → PlaneCoord, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = z ∧ ∀ᶠ t in 𝓝 0, F (t,γ t) = 0 := by
  exact local_solve (P := ℝ) (A := PlaneCoord) (B := ℝ × ℝ) (a₀ := 0) (z := z)
    (by simp [PlaneCoord, Module.finrank_prod, Module.finrank_self]) F hs hz hd

theorem transverse_curve {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    {z : PlaneCoord} (f : ℝ × PlaneCoord → X)
    (D : CodimTwoSubmanifold 𝓘(ℝ,V) X)
    (hs : ContMDiffAt 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,V) ∞ f (0,z))
    (hz : f (0,z) ∈ D.interior)
    (ht : IsTransverseAt 𝓘(ℝ,PlaneCoord) (fun u => f (0,u)) z D) :
    ∃ γ : ℝ → PlaneCoord, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = z ∧
      ∀ᶠ t in 𝓝 0, f (t,γ t) ∈ D.interior := by
  let v : PlaneCoord → X := fun u => f (0,u)
  obtain ⟨c,hc,hx,p,_,hn,htan,hcase⟩ := D.localModel (v z) hz.1
  rcases hcase with ⟨_,hmem⟩ | ⟨hbd,_⟩
  swap
  · exact absurd hbd hz.2
  have hcs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hc
  have hca := hcs.contMDiffAt (c.open_source.mem_nhds hx)
  let F := fun a => p (c (f a))
  have hF : ContDiffAt ℝ ∞ F (0,z) := p.contDiff.contDiffAt.comp _ (hca.comp (f := f) (0,z) hs).contDiffAt
  have h0 : F (0,z) = 0 := (hmem _ hx).1.mp hz.1
  have hv : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) ∞ v z :=
    hs.comp z ((contDiffAt_const.prod contDiffAt_id).contMDiffAt)
  have hvd := hv.mdifferentiableAt (by simp)
  have hcd := hca.mdifferentiableAt (by simp)
  have hder : fderiv ℝ (fun u => F (0,u)) z = p.comp
      ((mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c (v z)).comp (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) v z)) := by
    rw [← mfderiv_comp z hcd hvd, mfderiv_eq_fderiv]
    exact (p.hasFDerivAt.comp z (mdifferentiableAt_iff_differentiableAt.mp
      (hcd.comp z hvd)).hasFDerivAt).fderiv
  have hsur : Function.Surjective (fderiv ℝ (fun u => F (0,u)) z) := by
    intro t
    obtain ⟨a,ha⟩ := hn t
    have htop : a ∈ LinearMap.range (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) v z).toLinearMap ⊔
        D.tangent (v z) := by
      unfold IsTransverseAt at ht
      rw [show LinearMap.range (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) v z).toLinearMap ⊔
          D.tangent (v z) = ⊤ from ht]
      trivial
    obtain ⟨b, ⟨u,hu⟩, τ, hτ, hbτ⟩ := Submodule.mem_sup.mp htop
    rw [htan] at hτ
    have hτ0 := LinearMap.mem_ker.mp hτ
    refine ⟨u,?_⟩
    rw [hder, ← ha, ← hbτ, map_add]
    have hu' : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) v z u = b := hu
    let N := p.comp (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c (v z))
    change N (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) v z u) = N b + N τ
    rw [hu', show N τ = 0 from hτ0, add_zero]
  obtain ⟨γ,hγ,hz0,hγF⟩ := plane_ift F hF h0 hsur
  refine ⟨γ,hγ,hz0,?_⟩
  have he : Tendsto (fun t => f (t,γ t)) (𝓝 0) (𝓝 (v z)) := by
    have hh := hs.continuousAt.tendsto
    apply hh.comp
    simpa [hz0] using (continuousAt_id.prod hγ.continuousAt).tendsto
  filter_upwards [he.eventually (c.open_source.mem_nhds hx),hγF] with t ht' htF
  exact ⟨(hmem _ ht').1.mpr htF,(hmem _ ht').2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Identifying the smooth central transverse-point paths with every fibre's
actual, a priori arbitrary, incidence choices along the preglued line. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {I : Context} {g : G I} {w : W g} {σ : Sites w}

/-- The central exponential line written in a single chart. -/
def varied (x : w.K) (i : Fin g.c.m) (a : ℝ × PlaneCoord) :=
  (w.tuple 0 (a.1 • x.val)).map (g.c.pos 0 i a.2)

theorem varied_eq (hg : g.Good) (x : w.K) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hi : w.Insert p true x.val (w.pre p x)) (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2)
    (t : ℝ) :
    (w.tuple p (t • w.pre p x)).map (g.c.pos p i z) = varied x i (t,z) := by
  have hfld : w.fld p (w.pre p x) (g.c.pos p i z) = w.fld 0 x.val (g.c.pos 0 i z) :=
    (g.frame i z).injective (hi.2.1 i z hz)
  simp only [varied, W.tuple, map_smul, Pi.smul_apply, hfld, (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz]

theorem varied_smooth (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    (z : PlaneCoord) (hz : z ∈ disk 2) :
    ContMDiffAt 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V) ∞ (varied x i) (0,z) := by
  letI := I.J.ac.manifold
  let U : Set (ℝ × PlaneCoord) := univ ×ˢ disk 2
  let b := fun a : ℝ × PlaneCoord => g.u 0 (g.c.pos 0 i a.2)
  let v := fun a : ℝ × PlaneCoord => w.fld 0 x.val (g.c.pos 0 i a.2)
  let h0 := mem_of_mem_nhds (omega_nhds hg)
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V).tangent ∞
      (fun a => (⟨b a, v a⟩ : I.TX)) U :=
    (hi.2.1.1 x).comp_contMDiffOn ((((hg.2.1.2 0 h0).2.2.2.1 i).1).comp
      (contDiff_snd.contMDiff.contMDiffOn) (fun _ ha => ha.2))
  let H := fun a : ℝ × PlaneCoord => (⟨b a,a.1 • v a⟩ : I.TX)
  have ht : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V).tangent ∞ H U :=
    contMDiffOn_tangent_smul (base := b) (v := v) contDiff_fst.contMDiff.contMDiffOn hs
  have hmem : H (0,z) ∈ g.tube.source := by
    simpa only [H, zero_smul] using (hg.2.2.2.1.2.2.2.2.2.1 (b (0,z))).1
  have ht' := ht.contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
    (show ((0:ℝ),z) ∈ U from ⟨mem_univ _,hz⟩))
  have h := (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds hmem)).comp (0,z) ht'
  unfold varied
  simpa only [W.tuple, map_smul, Pi.smul_apply, Function.comp_def, H, b, v] using h

theorem central_cross (hg : g.Good) (hw : w.Good) (hi : Indexed σ) (x : w.K) (j : Fin I.r) :
    ∃ (i : Fin g.c.m) (γ : ℝ → PlaneCoord), ContDiffAt ℝ ∞ γ 0 ∧ γ 0 ∈ disk 2 ∧
      (g.c.pos 0 i (γ 0)).val ∈ g.branch j ∧
      ∀ᶠ t in 𝓝 0, varied x i (t,γ t) ∈ (g.D.S.input.Dpt j).interior := by
  letI := I.J.ac.manifold
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have hres := ((line_domains hw).self_of_nhds x.val).self_of_nhds.2
  obtain ⟨hreg,hc,_⟩ := hres
  obtain ⟨hb,hm,q,hq,htr⟩ := hc j
  have hcore := ((hg.2.2.2.2.2.2 0 h0).1 j _ (subset_closure hb)).1
  have hdisk : w.pts 0 ((0:ℝ) • x.val) j ∈ g.c.disks 0 1 := by
    apply (hg.2.1.2 0 h0).2.1
    rintro ⟨l,a,⟨ha,h1,h2⟩,he⟩
    have hr : Real.exp (-(1:ℝ)/4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact hcore ⟨l,a,⟨ha,h1.trans hr,h2.trans hr⟩,he⟩
  obtain ⟨i,z,hz,he⟩ := hdisk
  have hz' : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz
  have he' : g.c.patch 0 i z = q :=
    (g.D.norm 0).unique_lift _ _ ((((hg.2.1.2 0 h0).2.2.2.1 i).2 z hz').1)
      (he.trans hq.symm)
  let u := fun y => (w.tuple 0 ((0:ℝ) • x.val)).map ((g.D.norm 0).ν y)
  have hu : u = (g.u 0) ∘ (g.D.norm 0).ν := by
    funext y
    simp only [u, W.tuple, zero_smul, map_zero, Pi.zero_apply, Function.comp_apply]
    exact (hg.2.2.2.1.2.2.2.2.2.1 _).2.1
  have hus : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ u := by
    rw [hu]
    exact (hg.2.2.2.2.1.2.2 0 h0).1
  have hpat := (hg.2.1.2 0 h0).2.2.2.1 i
  have hd := (hpat.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz')).mdifferentiableAt (by simp)
  have ht : IsTransverseAt 𝓘(ℝ,PlaneCoord) (fun y => varied x i (0,y)) z (g.D.S.input.Dpt j) := by
    change IsTransverseAt _ (u ∘ g.c.patch 0 i) z _
    have hu' : IsTransverseAt 𝓘(ℝ,ℂ) u (g.c.patch 0 i z) (g.D.S.input.Dpt j) := by
      rw [he']
      exact htr
    unfold IsTransverseAt at hu' ⊢
    rw [mfderiv_comp z (hus.contMDiffAt.mdifferentiableAt (by simp)) hd]
    have hr : LinearMap.range (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) u (g.c.patch 0 i z)).comp
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch 0 i) z)).toLinearMap) =
        LinearMap.range (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) u (g.c.patch 0 i z)).toLinearMap := by
      ext a
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨v,rfl⟩
        obtain ⟨b,rfl⟩ := (hpat.2 z hz').2.2 v
        exact ⟨b,rfl⟩
    rw [hr]
    exact hu'
  have hm' : varied x i (0,z) ∈ (g.D.S.input.Dpt j).interior := by
    unfold varied
    rw [he]
    exact hm
  obtain ⟨γ,hγ,hγ0,hγ'⟩ := transverse_curve _ _ (varied_smooth hg hi x i z hz') hm' ht
  exact ⟨i,γ,hγ,hγ0.symm ▸ hz', by rw [hγ0,he]; exact hb,hγ'⟩

theorem moving (hg : g.Good) (hw : w.Good) (hi : Indexed σ) (x : w.K) :
    ∃ m, Tracks (w := w) x m := by
  choose i γ hγ hz hb hD using central_cross hg hw hi x
  let f := fun j (q : g.D.P × ℝ) => (q.1,γ j q.2)
  let m := fun j (q : g.D.P × ℝ) => g.c.fromDisk (i j) (f j q)
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have hopen : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf (j : Fin I.r) (p : g.D.P) :
      ContDiffAt ℝ ∞ (f j) (p,0) :=
    contDiffAt_fst.prod ((hγ j).comp (f := Prod.snd) (p,0) contDiffAt_snd)
  have hs (j : Fin I.r) (p : g.D.P) (hp : p ∈ g.D.Ω) :
      ContMDiffAt 𝓘(ℝ,g.D.P × ℝ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞ (m j) (p,0) := by
    have he := ((hg.2.1.1 (i j)).2.2.1).contMDiffAt
      ((hopen.prod Metric.isOpen_ball).mem_nhds (show f j (p,0) ∈ g.D.Ω ×ˢ disk 2 from ⟨hp,hz j⟩))
    exact he.comp (p,0) (hf j p).contMDiffAt
  have hbp : ∀ᶠ p in 𝓝 (0:g.D.P), ∀ j, m j (p,0) ∈ g.branch j := by
    rw [Filter.eventually_all]
    intro j
    have hc : ContinuousAt (fun p => m j (p,0)) 0 :=
      (hs j 0 h0).continuousAt.comp (f := fun p => (p,(0:ℝ))) (continuousAt_id.prod continuousAt_const)
    exact hc.eventually ((hg.2.2.2.2.2.1 j).1.mem_nhds (hb j))
  refine ⟨m,?_⟩
  filter_upwards [hbp, omega_nhds hg, hw.2.2.2.2.2, line_domains hw] with p hbp' hp he hd
  refine ⟨fun j => hs j p hp, ?_,?_⟩
  · rw [Filter.eventually_all]
    intro j
    filter_upwards [(hf j p).continuousAt.eventually ((hopen.prod Metric.isOpen_ball).mem_nhds
      (show f j (p,0) ∈ g.D.Ω ×ˢ disk 2 from ⟨hp,hz j⟩))] with q hq
    exact ⟨((((hg.2.1.2 q.1 hq.1).2.2.2.1 (i j)).2 (γ j q.2) hq.2).1),
      (g.c.pos q.1 (i j) (γ j q.2)).property⟩
  · rw [Filter.eventually_all]
    intro j
    have hc : ContinuousAt (fun t => m j (p,t)) 0 :=
      (hs j p hp).continuousAt.comp (continuousAt_const.prod continuousAt_id)
    filter_upwards [hd (w.pre p x), hD j,
      (hγ j).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hz j)),
      hc.eventually ((hg.2.2.2.2.2.1 j).1.mem_nhds (hbp' j))] with t ht hd' hz' hb'
    have hi' : (w.tuple p (t • w.pre p x)).map (g.c.pos p (i j) (γ j t)) ∈
        (g.D.S.input.Dpt j).interior := by
      rw [varied_eq hg x hp (he.2.2.1 x) _ _ hz']
      exact hd'
    obtain ⟨_,hk,_⟩ := ht.2
    exact congrArg Subtype.val ((ht.1.2.2.2 j).unique
      (show (g.c.pos p (i j) (γ j t)).val ∈ g.branch j ∧ _ from ⟨hb',hi'⟩)
      ⟨(hk j).1,(hk j).2.1⟩)

theorem movingPoints : MovingPoints := fun _ _ _ _ hg hw hi x => moving hg hw hi x

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core