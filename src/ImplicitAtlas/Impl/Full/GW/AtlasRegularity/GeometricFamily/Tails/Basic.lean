import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Neck

/-!
# Core–tail decomposition of the Newton correction along a convergent sequence

A sequence of points of the atlas converging to the centre consists, after finitely many terms,
of actual solutions over parameters tending to zero.  Their logarithmic fields and coefficient
differences are realised by elements `ξ i` of the fibres.  The compact disk norms and the weighted
neck norms of these data tend to zero, so `‖ξ i‖` tends to zero; the elements `ξ i` then lie in the
domain, solve the equation and read back the given points.  Consequently the tail in the core–tail
estimate can be taken to vanish.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance basicFileManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
local instance basicFileFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance basicFileModTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance basicFileZTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I}

/-- A tuple is determined by its values, whatever name is used for its base point. -/
theorem tuple_eta (t : GWTuple g.D.S.input) (b : g.D.S.P.B) (hb : b = t.base)
    (m : g.D.S.input.family.fibre b → I.X) (pt : Fin I.r → g.D.S.input.family.fibre b)
    (e : g.D.S.E)
    (hm : ∀ (q : g.D.S.input.family.fibre b) (h : q.val ∈ g.D.S.input.family.fibre t.base),
      m q = t.map ⟨q.val, h⟩)
    (hpt : ∀ a, (pt a).val = (t.pts a).val) (he : e = t.param) :
    (⟨b, m, pt, e⟩ : GWTuple g.D.S.input) = t := by
  obtain ⟨tb, tm, tp, tpar⟩ := t
  change b = tb at hb
  change e = tpar at he
  subst hb
  have h1 : m = tm := funext fun q => hm q q.2
  have h2 : pt = tp := funext fun a => Subtype.ext (hpt a)
  rw [h1, h2, he]

/-- Tuples converging to the centre are, after finitely many terms, tuples over parameters
tending to zero. -/
theorem exists_seq (hg : g.Good) (t : ℕ → GWTuple g.D.S.input)
    (ht : Tendsto t atTop (𝓝 g.D.S.center)) :
    ∃ τ : Seq g, Tendsto τ.tuple atTop (𝓝 g.D.S.center) ∧ ∀ᶠ i in atTop, τ.tuple i = t i := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩo, h0, hb0, hSo, hinv, -, hinvs⟩ := hg.1
  have hcb : Continuous (GWTuple.base : GWTuple g.D.S.input → _) :=
    continuous_iff_le_induced.2 (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hbase : Tendsto (fun i => (t i).base) atTop (𝓝 (g.D.base 0)) := by
    have h := (hcb.tendsto _).comp ht
    have e : g.D.S.center.base = g.D.base 0 := (base_zero hg).symm
    rw [e] at h
    exact h
  have h0S : g.D.base 0 ∈ g.D.base '' g.D.Ω := mem_image_of_mem _ h0
  have hgood : ∀ᶠ i in atTop, (t i).base ∈ g.D.base '' g.D.Ω :=
    hbase.eventually (hSo.mem_nhds h0S)
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ → g.D.P, p = fun i =>
      if (t i).base ∈ g.D.base '' g.D.Ω then g.D.inv (t i).base else 0 := ⟨_, rfl⟩
  obtain ⟨t', ht'def⟩ : ∃ t' : ℕ → GWTuple g.D.S.input, t' = fun i =>
      if (t i).base ∈ g.D.base '' g.D.Ω then t i else g.D.S.center := ⟨_, rfl⟩
  have hkey : ∀ i, p i ∈ g.D.Ω ∧ g.D.base (p i) = (t' i).base := by
    intro i
    by_cases h : (t i).base ∈ g.D.base '' g.D.Ω
    · have e1 : p i = g.D.inv (t i).base := by rw [hpdef]; exact if_pos h
      have e2 : t' i = t i := by rw [ht'def]; exact if_pos h
      obtain ⟨q, hq, hqb⟩ := h
      have e3 : p i = q := by rw [e1, ← hqb]; exact hinv hq
      rw [e3, e2]
      exact ⟨hq, hqb⟩
    · have e1 : p i = 0 := by rw [hpdef]; exact if_neg h
      have e2 : t' i = g.D.S.center := by rw [ht'def]; exact if_neg h
      rw [e1, e2]
      exact ⟨h0, base_zero hg⟩
  have hp : Tendsto p atTop (𝓝 0) := by
    have hc : ContinuousAt g.D.inv (g.D.base 0) :=
      hinvs.continuousOn.continuousAt (hSo.mem_nhds h0S)
    have h := hc.tendsto.comp hbase
    have e : g.D.inv (g.D.base 0) = 0 := hinv h0
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [hgood] with i hi
    rw [hpdef]
    exact (if_pos hi).symm
  have hfib : ∀ (i : ℕ) (q : g.D.C (p i)), q.val ∈ g.D.S.input.family.fibre (t' i).base := by
    intro i q
    rw [← (hkey i).2]
    exact q.property
  have hfib' : ∀ (i : ℕ) (a : Fin I.r),
      ((t' i).pts a).val ∈ g.D.S.P.F.fibre (g.D.base (p i)) := by
    intro i a
    rw [(hkey i).2]
    exact ((t' i).pts a).property
  obtain ⟨τ, hτ⟩ : ∃ τ : Seq g, τ =
      { p := p
        map := fun i q => (t' i).map ⟨q.val, hfib i q⟩
        pts := fun i a => ⟨((t' i).pts a).val, hfib' i a⟩
        param := fun i => (t' i).param
        hp := hp
        hΩ := Eventually.of_forall fun i => (hkey i).1 } := ⟨_, rfl⟩
  have htup : ∀ i, τ.tuple i = t' i := by
    intro i
    rw [hτ]
    exact tuple_eta (t' i) (g.D.base (p i)) (hkey i).2 _ _ _ (fun q h => rfl) (fun a => rfl) rfl
  have hev : ∀ᶠ i in atTop, τ.tuple i = t i := by
    filter_upwards [hgood] with i hi
    rw [htup, ht'def]
    exact if_pos hi
  exact ⟨τ, ht.congr' (hev.mono fun i h => h.symm), hev⟩

/-- The auxiliary marked points are the centres of fixed disk coordinates. -/
theorem tip_const (hg : g.Good) (i' : Fin g.D.S.stab.ℓ) :
    ∃ l : Fin g.c.m, ∃ z ∈ disk 1, g.tip 0 i' = g.c.pos 0 l z ∧
      ∀ p ∈ g.D.Ω, g.tip p i' = g.c.pos p l z := by
  obtain ⟨-, hdisk, -, -, -, -, -, hcore⟩ := hg.2.1.2 0 (zero_mem_dom hg)
  have he : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hmem : g.tip 0 i' ∈ g.c.disks 0 1 := by
    refine hdisk fun hm => hcore (Fin.natAdd I.n i') ?_
    obtain ⟨j, x, hx, hxe⟩ := hm
    exact ⟨j, x, ⟨hx.1, hx.2.1.trans_le he, hx.2.2.trans_le he⟩, hxe⟩
  obtain ⟨l, z, hz, hze⟩ := hmem
  refine ⟨l, z, hz, hze.symm, fun p hp => Subtype.ext ?_⟩
  obtain ⟨-, -, -, -, -, -, hmark, -⟩ := hg.2.1.2 p hp
  exact ((hmark l z (ball_subset_ball one_le_two hz) (Fin.natAdd I.n i')).2
    (congrArg Subtype.val hze)).symm

/-- The logarithmic field is tangent to the stabilizing divisor at the auxiliary points. -/
theorem tip_tangent (hg : g.Good) (τ : Seq g)
    (hconv : Tendsto τ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (τ.tuple i).IsModuliPoint g.D.S.input) (i' : Fin g.D.S.stab.ℓ) :
    ∀ᶠ i in atTop, sfield τ i (g.tip (τ.p i) i') ∈
      g.D.S.stab.D.tangent (g.u (τ.p i) (g.tip (τ.p i) i')) := by
  haveI := I.M.hausdorff
  obtain ⟨l, z, hz, h0, hp⟩ := tip_const hg i'
  have hz2 : z ∈ disk 2 := ball_subset_ball one_le_two hz
  have hu : ∀ p ∈ g.D.Ω, g.u p (g.tip p i') = g.u 0 (g.tip 0 i') := fun p h => by
    rw [hp p h, h0]
    exact (hg.2.2.2.2.1.2.2 p h).2.1 l z hz2
  obtain ⟨x0, hx0⟩ : ∃ x0 : I.X, x0 = g.u 0 (g.tip 0 i') := ⟨_, rfl⟩
  have hnb : ∀ᶠ v : I.V in 𝓝 0, (g.tube.exp x0 v ∈ g.D.S.stab.D.interior ↔
      v ∈ g.D.S.stab.D.tangent x0) := by
    rw [hx0]
    exact (hg.2.2.2.2.1.2.2 0 (zero_mem_dom hg)).2.2.1 i'
  have hval : Tendsto (fun i => (g.tip (τ.p i) i').val) atTop (𝓝 (g.tip 0 i').val) := by
    have hc : ContinuousAt (g.c.fromDisk l) (0, z) :=
      (hg.2.1.1 l).2.2.1.continuousOn.continuousAt
        (((isOpen_dom hg).prod isOpen_ball).mem_nhds ⟨zero_mem_dom hg, hz2⟩)
    have h := hc.tendsto.comp (τ.hp.prod_mk_nhds (tendsto_const_nhds (x := z)))
    rw [h0]
    refine h.congr' ?_
    filter_upwards [τ.hΩ] with i hi
    show (g.c.pos (τ.p i) l z).val = (g.tip (τ.p i) i').val
    rw [hp _ hi]
  have hmap : Tendsto (fun i => τ.map i (g.tip (τ.p i) i')) atTop (𝓝 x0) := by
    rw [tendsto_iff_ultrafilter, hx0]
    intro U hU
    exact tendsto_map_val hg τ hconv U (n := id) hU (fun i => g.tip (τ.p i) i') (g.tip 0 i')
      (hval.mono_left hU)
  have htgt : (x0, x0) ∈ g.tube.target := (tube_zero g.tube hg.2.2.2.1 x0).2.1
  have hopen : IsOpen {y : I.X | (x0, y) ∈ g.tube.target} :=
    (tube_open g.tube hg.2.2.2.1).preimage (continuous_const.prod_mk continuous_id)
  have hlog : Tendsto (fun i => g.tube.log x0 (τ.map i (g.tip (τ.p i) i'))) atTop (𝓝 0) := by
    have hc : ContinuousAt (g.tube.log x0) x0 :=
      (continuousOn_log g.tube hg.2.2.2.1 x0).continuousAt (hopen.mem_nhds htgt)
    have h := hc.tendsto.comp hmap
    rwa [(tube_zero g.tube hg.2.2.2.1 x0).2.2] at h
  filter_upwards [hlog.eventually hnb, hmap.eventually (hopen.mem_nhds htgt), hmod, τ.hΩ]
    with i h1 h2 hm hi
  have hx : g.u (τ.p i) (g.tip (τ.p i) i') = x0 := by rw [hx0]; exact hu _ hi
  obtain ⟨-, -, -, hD, -⟩ := hm
  have he : g.tube.exp x0 (g.tube.log x0 (τ.map i (g.tip (τ.p i) i'))) =
      τ.map i (g.tip (τ.p i) i') := tube_tgt g.tube hg.2.2.2.1 h2
  show g.tube.log (g.u (τ.p i) (g.tip (τ.p i) i')) (τ.map i (g.tip (τ.p i) i')) ∈
    g.D.S.stab.D.tangent (g.u (τ.p i) (g.tip (τ.p i) i'))
  rw [hx]
  refine h1.1 ?_
  rw [he]
  exact hD i'

/-- The squared source norm of the logarithmic field and coefficient difference tends to zero. -/
theorem small_source (hg : g.Good) (τ : Seq g)
    (hconv : Tendsto τ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (τ.tuple i).IsModuliPoint g.D.S.input) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∃ r ≤ η,
      g.SourceSq (τ.p i) (sfield τ i) (τ.param i - g.D.S.center.param) r := by
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = η / (1 + g.c.m + g.D.N) := ⟨_, rfl⟩
  have hpos : (0:ℝ) < 1 + g.c.m + g.D.N := by positivity
  have hη0 : 0 < η' := hη' ▸ div_pos hη hpos
  have hparam : Tendsto (fun i => ‖τ.param i - g.D.S.center.param‖ ^ 2) atTop (𝓝 0) := by
    have hcp : Continuous (GWTuple.param : GWTuple g.D.S.input → _) :=
      continuous_iff_le_induced.2 inf_le_right
    have h := (hcp.tendsto _).comp hconv
    have := ((h.sub_const g.D.S.center.param).norm).pow 2
    simpa [Function.comp_def] using this
  filter_upwards [eventually_all.2 (fun i' => tip_tangent hg τ hconv hmod i'),
    disk_small hg τ hconv hmod hη0,
    eventually_all.2 (fun j => neck_small hg τ hconv hmod j hη0),
    hparam.eventually (gt_mem_nhds hη0)] with i h1 h2 h3 h4
  choose a ha ha' using h2
  choose b hb hb' using h3
  refine ⟨_, ?_, h1, a, b, ha', hb', rfl⟩
  have s1 : ∑ l, a l ≤ g.c.m * η' := by
    refine (Finset.sum_le_sum fun l _ => ha l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∑ j, b j ≤ g.D.N * η' := by
    refine (Finset.sum_le_sum fun j _ => hb j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot : η' * (1 + g.c.m + g.D.N) = η := by rw [hη']; exact div_mul_cancel₀ η hpos.ne'
  have h4' : ‖τ.param i - g.D.S.center.param‖ ^ 2 ≤ η' := h4.le
  linarith

/-- The zero element of the central fibre represents the central tuple. -/
theorem tuple_center (hg : g.Good) (w : W g) (hF0 : (w.f 0).F 0 = 0)
    (hmem : (0 : (w.f 0).X) ∈ w.dom 0) (heq : w.EquationAt 0) :
    w.tuple 0 0 = g.D.S.center := by
  have hmap : ∀ q, (w.tuple 0 0).map q = g.u 0 q := fun q => by
    have hfld : w.fld 0 0 q = 0 := by rw [map_zero]; rfl
    show g.tube.exp (g.u 0 q) (w.fld 0 0 q) = g.u 0 q
    rw [hfld]; exact (tube_zero g.tube hg.2.2.2.1 _).1
  have hres := heq.1 0 hmem
  rw [hF0] at hres
  obtain ⟨-, hpts, -⟩ := hres
  have hpt : ∀ a, (w.pts 0 0 a).val = (g.D.S.center.pts a).val := by
    intro a
    obtain ⟨hb, hint, -⟩ := hpts a
    have hq : (w.pts 0 0 a).val ∈ g.D.S.P.F.fibre g.D.S.s := by
      rw [← base_zero hg]; exact (w.pts 0 0 a).property
    obtain ⟨-, -, huniq⟩ := hg.2.2.2.2.2.1 a
    have hc : g.D.S.center.map ⟨(w.pts 0 0 a).val, hq⟩ = (w.tuple 0 0).map (w.pts 0 0 a) := by
      rw [hmap]
      exact (hg.2.2.2.2.1.1 ⟨(w.pts 0 0 a).val, hq⟩ (w.pts 0 0 a) rfl).symm
    have := huniq ⟨(w.pts 0 0 a).val, hq⟩ (subset_closure hb) (by rw [hc]; exact hint.1)
    exact congrArg Subtype.val this
  refine tuple_eta g.D.S.center (g.D.base 0) (base_zero hg) _ _ _ (fun q h => ?_) hpt ?_
  · exact (hmap q).trans (hg.2.2.2.2.1.1 ⟨q.val, h⟩ q rfl)
  · show g.D.S.center.param + w.coeff 0 0 = g.D.S.center.param
    rw [map_zero, add_zero]

/-- Pardon B.11: along a sequence converging to the centre the Newton correction is small. -/
theorem Basic.proved : ImplicitAtlas.Full.GW.AtlasFamily.Tails := by
  intro I g w σ hg hw _ hd y hy
  obtain ⟨-, hF0, -, -, ⟨C, r, -, hr, hemb⟩, hev⟩ := hw
  obtain ⟨-, ⟨r', hr', hid⟩, -⟩ := hd
  have hm0 : (0 : (w.f 0).X) ∈ w.dom 0 :=
    (hemb.self_of_nhds 0).1 (by rw [norm_zero]; exact hr.le)
  have h00 : (w.read 0 0).val.val = g.D.S.center :=
    (hid.self_of_nhds 0 (by rw [norm_zero]; exact hr'.le) ⟨hm0, hF0⟩).trans
      (tuple_center hg w hF0 hm0 hev.self_of_nhds.2.1)
  obtain ⟨y', hy'⟩ : ∃ y' : ℕ → ↥g.D.U, y' = y := ⟨y, rfl⟩
  have hy1 : Tendsto y' atTop (𝓝 (w.read 0 0)) := by
    rw [hy']
    exact hy
  have ht : Tendsto (fun i => (y' i).val.val) atTop (𝓝 g.D.S.center) := by
    rw [← h00]
    exact ((continuous_subtype_val.comp continuous_subtype_val).tendsto _).comp hy1
  obtain ⟨τ, hconv, hτt⟩ := exists_seq hg (fun i => (y' i).val.val) ht
  have hmod : ∀ᶠ i in atTop, (τ.tuple i).IsModuliPoint g.D.S.input := by
    filter_upwards [hτt] with i hi
    rw [hi]
    exact (y' i).val.property
  have hξ : ∀ i, ∃ ξ : (w.f (τ.p i)).X, (∃ ζ : (w.f (τ.p i)).X,
      w.fld (τ.p i) ζ = sfield τ i ∧ w.coeff (τ.p i) ζ = τ.param i - g.D.S.center.param) →
      w.fld (τ.p i) ξ = sfield τ i ∧ w.coeff (τ.p i) ξ = τ.param i - g.D.S.center.param := by
    intro i
    by_cases h : ∃ ζ : (w.f (τ.p i)).X,
        w.fld (τ.p i) ζ = sfield τ i ∧ w.coeff (τ.p i) ζ = τ.param i - g.D.S.center.param
    · obtain ⟨ζ, hζ⟩ := h
      exact ⟨ζ, fun _ => hζ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ξ hξ using hξ
  have hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (w.fld (τ.p i) (ξ i) = sfield τ i ∧
      w.coeff (τ.p i) (ξ i) = τ.param i - g.D.S.center.param) ∧ ‖ξ i‖ ^ 2 ≤ η := by
    intro η hη
    filter_upwards [small_source hg τ hconv hmod hη, τ.hp.eventually hev] with i hi hp
    obtain ⟨r0, hr0, hs⟩ := hi
    obtain ⟨hex, -, hnorm, -⟩ := hp.1
    have h1 := hξ i ((hex _ _).2 ⟨r0, hs⟩)
    refine ⟨h1, ?_⟩
    have h2 := hnorm (ξ i)
    rw [h1.1, h1.2] at h2
    rw [sourceSq_unique h2 hs]
    exact hr0
  have hfields := (hsmall 1 one_pos).mono fun i hi => hi.1
  have hnorm : Tendsto (fun i => ‖ξ i‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall ((ε/2)^2) (by positivity)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (ξ i), hi.2, hε]
  have hbr : ∀ᶠ i in atTop, ∀ a, (τ.pts i a).val ∈ g.branch a := by
    rw [eventually_all]
    intro a
    have hcp : Continuous (fun t : GWTuple g.D.S.input => fun a => (t.pts a).1) :=
      continuous_iff_le_induced.2 (inf_le_left.trans inf_le_right)
    obtain ⟨hopen, hcen, -⟩ := hg.2.2.2.2.2.1 a
    exact ((((continuous_apply a).comp hcp).tendsto _).comp hconv).eventually
      (hopen.mem_nhds hcen)
  have hsol : ∀ᶠ i in atTop, w.tuple (τ.p i) (ξ i) = τ.tuple i ∧ ξ i ∈ w.dom (τ.p i) ∧
      (w.f (τ.p i)).F (ξ i) = 0 := by
    filter_upwards [hfields, hnorm.eventually (ge_mem_nhds hr), τ.hp.eventually hemb,
      τ.hp.eventually hev, eventually_close hg τ hconv (tube_open g.tube hg.2.2.2.1)
        (fun x => (tube_zero g.tube hg.2.2.2.1 x).2.1), hbr, hmod] with i hf hn hb hp hc hbra hm
    have hdom : ξ i ∈ w.dom (τ.p i) := (hb (ξ i)).1 hn
    have hmap : ∀ q, (w.tuple (τ.p i) (ξ i)).map q = τ.map i q := fun q => by
      show g.tube.exp (g.u (τ.p i) q) (w.fld (τ.p i) (ξ i) q) = τ.map i q
      rw [hf.1]
      exact tube_tgt g.tube hg.2.2.2.1 (hc q)
    obtain ⟨hx, hpts', hres⟩ := hp.2.1.1 (ξ i) hdom
    obtain ⟨-, -, -, -, hDpt, -⟩ := id hm
    have hpts : ∀ a, w.pts (τ.p i) (ξ i) a = τ.pts i a := by
      intro a
      obtain ⟨q, -, huniq⟩ := hdom.2.2.2 a
      have h1 := huniq (w.pts (τ.p i) (ξ i) a) ⟨(hpts' a).1, (hpts' a).2.1⟩
      have h2 := huniq (τ.pts i a) ⟨hbra a, by rw [hmap]; exact hDpt a⟩
      exact h1.trans h2.symm
    have htup : w.tuple (τ.p i) (ξ i) = τ.tuple i := by
      refine tuple_eta (τ.tuple i) (g.D.base (τ.p i)) rfl _ _ _ (fun q _ => hmap q)
        (fun a => congrArg Subtype.val (hpts a)) ?_
      show g.D.S.center.param + w.coeff (τ.p i) (ξ i) = τ.param i
      rw [hf.2, add_sub_cancel]
    have hmodξ : (w.tuple (τ.p i) (ξ i)).IsModuliPoint g.D.S.input := by
      rw [htup]
      exact hm
    refine ⟨htup, hdom, ?_⟩
    obtain ⟨-, -, -, htnorm, -, hinj⟩ := hp.1
    obtain ⟨hx', -, -, -, -, -, heqn⟩ := hmodξ
    apply hinj
    rw [map_zero]
    funext z v
    by_cases hz : ((g.D.norm (τ.p i)).ν z).val ∈ g.D.reg
    · exact (hres z hz v).trans ((congrArg (g.tube.pt _ _) (heqn z v)).trans (map_zero _))
    · exact congrFun (((htnorm ((w.f (τ.p i)).F (ξ i))).1 z).2.1 hz) v
  refine ⟨τ.p, ξ, τ.hp, ?_, fun _ => 0, tendsto_const_nhds, fun _ => ⟨fun i => ‖ξ i‖, hnorm,
    Eventually.of_forall fun i => le_add_of_nonneg_right le_rfl⟩⟩
  filter_upwards [hsol, hnorm.eventually (ge_mem_nhds hr'), τ.hp.eventually hid, hτt]
    with i h hn hi hti
  have hN : (family I g w σ).normalized (τ.p i) (ξ i) := ⟨h.2.1, h.2.2⟩
  refine ⟨hN, ?_⟩
  have e : w.read (τ.p i) (ξ i) = y' i :=
    Subtype.ext (Subtype.ext ((hi (ξ i) hn hN).trans (h.1.trans hti)))
  rw [hy'] at e
  exact e

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
