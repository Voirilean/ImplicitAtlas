import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

/-!
# Adding one smooth unmarked point on a rigid stable curve (Pardon Def. 9.1.1, §9.2)

Given Deligne–Mumford comparison data (`atlasComparison`, `lastSectionComparison`, and
`ContinuousFibres`) together with continuity of `reorderClass`, suppose `p : StableMarked g m`
is rigid (`Subsingleton (automorphismGroup (markedRelation g m) p.val)`), `y : p.val.curve.C`
is a smooth unmarked point, `v : p.val.curve.C`, and sequences `(c j, z j) → (p, y)` and
`(c j, w j) → (p, v)` in the universal curve `PointedClasses g m`.

Then:
1. Eventually `z j` is a smooth unmarked point of `c j` (proved via a local `CurvePatch`
   around `p` and the open locus of smooth unmarked points in the total space).
2. Adding `z j` as the `(m+1)`-st mark gives `(c j + z j, w j) → (p + y, v)` in
   `PointedClasses g (m+1)` (proved by compactness of `PointedClasses g (m+1)`,
   the `lastSectionComparison` homeomorphism, the continuous forgetful map from `ChoiceForget`,
   and rigidity of `p`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark

/-- The identity stabilization from `addMark Γ x hx hxm` back to `Γ`. -/
private def addMarkStab {g m : ℕ} (hm : stableRange g m)
    (Γ : StableMarked g m) (x : Γ.val.curve.C)
    (hx : x ∉ Γ.val.curve.nodes) (hxm : x ∉ Set.range Γ.val.mark) :
    Stabilization (n := m) (r := 1) (addMark Γ x hx hxm) :=
  let e : MarkedCurve.Iso (dropAux (n := m) (r := 1) (addMark Γ x hx hxm)) Γ.val :=
    { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) Γ.val.curve.N ω
      hom := Equiv.refl Γ.val.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun i => by
        change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc = Γ.val.mark i
        rw [Fin.snoc_castSucc] }
  { range_ok := hm
    target := Γ
    contract := ⇑(Equiv.refl Γ.val.curve.C)
    contracts := Contraction.iso e }

/-- Evaluating `lastSectionComparison` on `addMark Γ x hx hxm` recovers `intoUniversal Γ x`. -/
private theorem lastSection_addMark {D : CurveMetrics} {g m : ℕ} (hm : stableRange g m)
    (e : letI := D.curves g (m+1); letI := D.points g m;
      StableClasses g (m+1) ≃ₜ PointedClasses g m)
    (he : ∀ (A : StableMarked g (m+1)) (s : Stabilization (n := m) (r := 1) A.val),
      e (DMcoarsePoint _ A) = Quotient.mk _ (lastImage A s) ∧
      UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ A)) = DMcoarsePoint _ s.target)
    (Γ : StableMarked g m) (x : Γ.val.curve.C)
    (hx : x ∉ Γ.val.curve.nodes) (hxm : x ∉ Set.range Γ.val.mark) :
    e (DMcoarsePoint _ ⟨addMark Γ x hx hxm, stable_addMark Γ x hx hxm⟩) = intoUniversal Γ x := by
  let Γ' : StableMarked g (m+1) := ⟨addMark Γ x hx hxm, stable_addMark Γ x hx hxm⟩
  let s := addMarkStab hm Γ x hx hxm
  rw [(he Γ' s).1]
  have hlast : (Γ'.val.mark (Fin.last m) : Γ.val.curve.C) = x := by
    change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x (Fin.last m) = x
    rw [Fin.snoc_last]
  change intoUniversal Γ (Γ'.val.mark (Fin.last m)) = intoUniversal Γ x
  rw [hlast]

/-- Evaluating `P.total` on a realised point `(P.realise b x).val` recovers `intoUniversal (P.obj b) x`. -/
private theorem total_realise {g m : ℕ} (P : CurvePatch g m) (b : P.B)
    (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = intoUniversal (P.obj b) x := by
  have h : ∀ (b' : P.B) (_ : b' = b) (q : P.F.fibre b') (_ : q.val = (P.realise b x).val),
      Quotient.mk (UniversalCurve.setoid (markedRelation g m))
        ⟨P.obj b', (P.realise b').symm q⟩ = intoUniversal (P.obj b) x := by
    intro b' hb q hq
    subst hb
    have hq' : q = P.realise b' x := Subtype.ext hq
    rw [hq', (P.realise b').symm_apply_apply]
    rfl
  exact h (P.F.proj (P.realise b x).val) (P.realise b x).property ⟨(P.realise b x).val, rfl⟩ rfl

/-- Part 1: the locus of smooth unmarked points in `PointedClasses g m` is open around
`intoUniversal p y`, so any sequence converging to it is eventually smooth and unmarked. -/
private theorem eventually_smooth_unmarked
    (D : CurveMetrics)
    {g m : ℕ}
    (A : (x : StableClasses g m) → CurvePatch g m)
    (hatlas : atlasComparison D A)
    (p : StableMarked g m) (y : p.val.curve.C)
    (hy : y ∉ p.val.curve.nodes) (hym : y ∉ Set.range p.val.mark)
    (c : ℕ → StableMarked g m) (z : ∀ j, (c j).val.curve.C)
    (hz_tend : letI := D.points g m;
      Filter.Tendsto (fun j => intoUniversal (c j) (z j)) Filter.atTop
        (nhds (intoUniversal p y))) :
    ∀ᶠ j in Filter.atTop, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark := by
  letI : MetricSpace (StableClasses g m) := D.curves g m
  letI : MetricSpace (PointedClasses g m) := D.points g m
  obtain ⟨_, _, _, _, _, hpatches, _, _⟩ := hatlas
  let P := A (DMcoarsePoint _ p)
  obtain ⟨⟨b₀, hb₀⟩, hpt⟩ := hpatches (DMcoarsePoint _ p)
  have hopen_total : IsOpenMap P.total := hpt.2.2.2.1
  letI : T2Space P.T := P.geom.total_hausdorff
  -- Obtain a marked isomorphism `e : p.val ≅ (P.obj b₀).val`.
  obtain ⟨e₀, he₀_iso, _⟩ := Quotient.exact hb₀
  obtain ⟨u₀, _⟩ := iso_mem_iff.mp he₀_iso
  let e : MarkedCurve.Iso p.val (P.obj b₀).val := u₀.symm
  -- Open set `S ⊆ P.T` of smooth unmarked points in the total space of the patch.
  let S : Set P.T :=
    P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) ∩
    ⋂ i : Fin m, {t : P.T | t ≠ P.F.mark i (P.F.proj t)}
  have hS_open : IsOpen S := by
    refine P.geom.open_smooth.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_ne_fun continuous_id ((P.F.mark_continuous i).comp P.F.proj_continuous)
  let q₀ : P.F.fibre b₀ := P.realise b₀ (e.hom y)
  have ht₀_mem : q₀.val ∈ S := by
    refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
    · by_contra hnot
      obtain ⟨a₁, a₂, hne, htwo⟩ := (P.geom.norm b₀).two_lifts q₀ hnot
      have ha₁ : (P.geom.norm b₀).ν a₁ = q₀ := (htwo a₁).mpr (Or.inl rfl)
      have ha₂ : (P.geom.norm b₀).ν a₂ = q₀ := (htwo a₂).mpr (Or.inr rfl)
      let u₁ : p.val.curve.N := e.lift.symm ((P.norm b₀).symm a₁)
      let u₂ : p.val.curve.N := e.lift.symm ((P.norm b₀).symm a₂)
      have hu_ne : u₁ ≠ u₂ := fun h => hne <| by
        have h1 := congrArg (fun x => P.norm b₀ (e.lift x)) h
        simpa [u₁, u₂] using h1
      have hν₁ : p.val.curve.ν u₁ = y := by
        apply e.hom.injective
        apply (P.realise b₀).injective
        rw [e.hom_ν u₁, P.descent b₀ (e.lift u₁)]
        simpa [u₁, q₀] using ha₁
      have hν₂ : p.val.curve.ν u₂ = y := by
        apply e.hom.injective
        apply (P.realise b₀).injective
        rw [e.hom_ν u₂, P.descent b₀ (e.lift u₂)]
        simpa [u₂, q₀] using ha₂
      exact hy ⟨u₁, u₂, hu_ne, hν₁, hν₂⟩
    · intro hEq
      have hproj : P.F.proj q₀.val = b₀ := q₀.property
      rw [hproj, ← P.mark b₀ i] at hEq
      have hq : P.realise b₀ (e.hom y) = P.realise b₀ ((P.obj b₀).val.mark i) :=
        Subtype.ext hEq
      have heq_y : e.hom y = (P.obj b₀).val.mark i := (P.realise b₀).injective hq
      rw [← e.hom_mark i] at heq_y
      exact hym ⟨i, (e.hom.injective heq_y).symm⟩
  -- `P.total q₀.val = intoUniversal p y`.
  have htot₀ : P.total q₀.val = intoUniversal p y := by
    have h1 : P.total q₀.val = intoUniversal (P.obj b₀) (e.hom y) :=
      total_realise P b₀ (e.hom y)
    rw [h1]
    exact Quotient.sound ⟨e.symm.hom, ⟨e.symm, rfl⟩, e.symm.hom_mark, e.hom.symm_apply_apply y⟩
  -- Pull back the open neighborhood `P.total '' S` along `hz_tend`.
  have hW_nhds : P.total '' S ∈ nhds (intoUniversal p y) :=
    (hopen_total S hS_open).mem_nhds ⟨q₀.val, ht₀_mem, htot₀⟩
  filter_upwards [hz_tend hW_nhds] with j hj
  obtain ⟨t, htS, htot⟩ := hj
  let b : P.B := P.F.proj t
  let x₀ : (P.obj b).val.curve.C := (P.realise b).symm ⟨t, rfl⟩
  have hreal : (P.realise b x₀).val = t :=
    congrArg Subtype.val ((P.realise b).apply_symm_apply ⟨t, rfl⟩)
  have hsame : intoUniversal (P.obj b) x₀ = intoUniversal (c j) (z j) := htot
  obtain ⟨e₁, he₁_iso, _, he₁_pt⟩ := Quotient.exact hsame
  obtain ⟨u₁, hu₁⟩ := iso_mem_iff.mp he₁_iso
  let e' : MarkedCurve.Iso (c j).val (P.obj b).val := u₁.symm
  have he'_z : e'.hom (z j) = x₀ := by
    show u₁.hom.symm (z j) = x₀
    have h1 : u₁.hom x₀ = z j := by
      rw [hu₁]
      exact he₁_pt
    rw [← h1]
    exact u₁.hom.symm_apply_apply x₀
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, a₂, hne, hν₁, hν₂⟩
    have hsmooth : (P.realise b x₀).val ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
      rw [hreal]
      exact htS.1
    have hν₁' : (P.geom.norm b).ν (P.norm b (e'.lift a₁)) = P.realise b x₀ := by
      rw [← P.descent b (e'.lift a₁), ← e'.hom_ν a₁, hν₁, he'_z]
    have hν₂' : (P.geom.norm b).ν (P.norm b (e'.lift a₂)) = P.realise b x₀ := by
      rw [← P.descent b (e'.lift a₂), ← e'.hom_ν a₂, hν₂, he'_z]
    have hsm' : ((P.geom.norm b).ν (P.norm b (e'.lift a₁))).val ∈
        P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
      rw [hν₁']
      exact hsmooth
    have heq_norm : P.norm b (e'.lift a₁) = P.norm b (e'.lift a₂) :=
      (P.geom.norm b).unique_lift _ _ hsm' (hν₁'.trans hν₂'.symm)
    exact hne (e'.lift.injective ((P.norm b).injective heq_norm))
  · rintro ⟨i, hi⟩
    have hneq : t ≠ P.F.mark i b := Set.mem_iInter.mp htS.2 i
    apply hneq
    calc t = (P.realise b x₀).val := hreal.symm
      _ = (P.realise b (e'.hom (z j))).val := by rw [he'_z]
      _ = (P.realise b (e'.hom ((c j).val.mark i))).val := by rw [hi]
      _ = (P.realise b ((P.obj b).val.mark i)).val := by rw [e'.hom_mark i]
      _ = P.F.mark i b := P.mark b i

/-- Main theorem: on a rigid curve `p`, adding a converging smooth unmarked point `z j → y`
preserves convergence of any second sequence `w j → v` in the universal curve. -/
theorem proved :
    ∀ (D : ImplicitAtlas.Full.DM.CurveMetrics),
    ((∃ A : ImplicitAtlas.Full.DM.CurveCharts,
        ∀ g k (h : ImplicitAtlas.Full.DM.stableRange g k),
          ImplicitAtlas.Full.DM.atlasComparison D (A g k h) ∧
          ImplicitAtlas.Full.DM.lastSectionComparison D g k) ∧
      ContinuousFibres D) →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (ImplicitAtlas.Full.DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (g m : ℕ), ImplicitAtlas.Full.DM.stableRange g m →
    ∀ (p : ImplicitAtlas.Full.DM.StableMarked g m),
      Subsingleton (ImplicitAtlas.Full.DM.automorphismGroup
        (ImplicitAtlas.Full.DM.markedRelation g m) p.val) →
    ∀ (y v : p.val.curve.C) (hy : y ∉ p.val.curve.nodes) (hym : y ∉ Set.range p.val.mark)
      (c : ℕ → ImplicitAtlas.Full.DM.StableMarked g m) (z w : ∀ j, (c j).val.curve.C),
      (letI := D.points g m;
        Filter.Tendsto (fun j => intoUniversal (c j) (z j)) Filter.atTop
          (nhds (intoUniversal p y))) →
      (letI := D.points g m;
        Filter.Tendsto (fun j => intoUniversal (c j) (w j)) Filter.atTop
          (nhds (intoUniversal p v))) →
      (∀ᶠ j in Filter.atTop, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark) ∧
      ∀ hz : ∀ j, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark,
        letI := D.points g (m+1)
        Filter.Tendsto
          (fun j => intoUniversal
            ⟨ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.addMark (c j) (z j) (hz j).1 (hz j).2,
              ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.stable_addMark (c j) (z j) (hz j).1 (hz j).2⟩ (w j))
          Filter.atTop
          (nhds (intoUniversal
            ⟨ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.addMark p y hy hym,
              ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.stable_addMark p y hy hym⟩ v)) := by
  intro D hDM hReord g m hm p hrig y v hy hym c z w hz_tend hw_tend
  obtain ⟨⟨A, hA⟩, hFib⟩ := hDM
  refine ⟨eventually_smooth_unmarked D (A g m hm) (hA g m hm).1 p y hy hym c z hz_tend, ?_⟩
  intro hz
  have hm1 : stableRange g (m+1) := by
    unfold stableRange at hm ⊢
    omega
  letI : MetricSpace (StableClasses g m) := D.curves g m
  letI : MetricSpace (PointedClasses g m) := D.points g m
  letI : MetricSpace (StableClasses g (m+1)) := D.curves g (m+1)
  letI : MetricSpace (PointedClasses g (m+1)) := D.points g (m+1)
  -- Topological properties from `atlasComparison` at `(g, m)` and `(g, m+1)`.
  obtain ⟨_, _, _, hT2_pm, _, _⟩ := (hA g m hm).1
  obtain ⟨_, hT2_cm1, hComp_pm1, _, hproj1_cont, _⟩ := (hA g (m+1) hm1).1
  obtain ⟨e, he⟩ := (hA g m hm).2
  -- Continuous forgetful map on the universal curve from `ChoiceForget`.
  obtain ⟨G, hG_cont, hG_eq⟩ :=
    (ChoiceForget.proved D ⟨⟨A, hA⟩, hFib⟩ hReord).1 g m hm
  let c' : ℕ → StableMarked g (m+1) := fun j =>
    ⟨addMark (c j) (z j) (hz j).1 (hz j).2, stable_addMark (c j) (z j) (hz j).1 (hz j).2⟩
  let p' : StableMarked g (m+1) :=
    ⟨addMark p y hy hym, stable_addMark p y hy hym⟩
  let F : ℕ → PointedClasses g (m+1) := fun j => intoUniversal (c' j) (w j)
  -- Base curves converge: `DMcoarsePoint _ (c' j) → DMcoarsePoint _ p'`.
  have hbase_tend : Filter.Tendsto (fun j => DMcoarsePoint _ (c' j)) Filter.atTop
      (nhds (DMcoarsePoint _ p')) := by
    have h1 := (e.symm.continuous.tendsto (intoUniversal p y)).comp hz_tend
    refine h1.congr' (Filter.Eventually.of_forall fun j => ?_) |>.trans ?_
    · show e.symm (intoUniversal (c j) (z j)) = DMcoarsePoint _ (c' j)
      rw [← lastSection_addMark hm e he (c j) (z j) (hz j).1 (hz j).2]
      exact e.symm_apply_apply _
    · rw [← lastSection_addMark hm e he p y hy hym, e.symm_apply_apply]
  -- Evaluate `G` on `F j` and on points of `p'`.
  have hGF : ∀ j, G (F j) = intoUniversal (c j) (w j) := fun j =>
    hG_eq (c' j) (addMarkStab hm (c j) (z j) (hz j).1 (hz j).2) (w j)
  have hGp : ∀ v' : p.val.curve.C, G (intoUniversal p' v') = intoUniversal p v' := fun v' =>
    hG_eq p' (addMarkStab hm p y hy hym) v'
  -- Compactness + unique cluster point argument in `PointedClasses g (m+1)`.
  change Filter.Tendsto F Filter.atTop (nhds (intoUniversal p' v))
  rw [tendsto_nhds]
  intro U hU_open hU_mem
  by_contra hnot
  have hfreq : ∃ᶠ j in Filter.atTop, F j ∉ U := Filter.not_eventually.mp hnot
  have hne : Filter.NeBot (Filter.map F Filter.atTop ⊓ Filter.principal Uᶜ) := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨j, hjU, hjs⟩ := (hfreq.and_eventually hs).exists
    exact ⟨F j, hjs, hjU⟩
  obtain ⟨q, hqU, hq_cl⟩ := hU_open.isClosed_compl.isCompact.exists_clusterPt
    (f := Filter.map F Filter.atTop ⊓ Filter.principal Uᶜ) inf_le_right
  have hq_map : ClusterPt q (Filter.map F Filter.atTop) := hq_cl.mono inf_le_left
  -- Step 1: projection to `StableClasses g (m+1)` identifies the underlying curve of `q` as `p'`.
  have hproj_cl : ClusterPt (UniversalCurve.coarseProjQuot (markedRelation g (m+1)) q)
      (Filter.map (fun j => DMcoarsePoint _ (c' j)) Filter.atTop) := by
    have h1 := hq_map.map hproj1_cont.continuousAt Filter.tendsto_map
    simpa [Filter.map_map, Function.comp_def, F] using h1
  have hproj_eq : UniversalCurve.coarseProjQuot (markedRelation g (m+1)) q =
      DMcoarsePoint _ p' :=
    eq_of_nhds_neBot (hproj_cl.mono hbase_tend)
  -- Step 2: represent `q` as `intoUniversal p' v'` for some `v' : p.val.curve.C`.
  obtain ⟨⟨B, x⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨eB, heB_iso, heB_mark⟩ := Quotient.exact hproj_eq
  let v' : p.val.curve.C := eB x
  have hq_eq : (Quotient.mk _ ⟨B, x⟩ : PointedClasses g (m+1)) = intoUniversal p' v' :=
    Quotient.sound ⟨eB, heB_iso, heB_mark, rfl⟩
  -- Step 3: apply `G` to identify `intoUniversal p v' = intoUniversal p v`.
  have hG_cl : ClusterPt (G (intoUniversal p' v'))
      (Filter.map (fun j => intoUniversal (c j) (w j)) Filter.atTop) := by
    have h1 := (hq_eq ▸ hq_map).map hG_cont.continuousAt Filter.tendsto_map
    simpa [Filter.map_map, Function.comp_def, hGF] using h1
  have hG_eq_lim : G (intoUniversal p' v') = intoUniversal p v :=
    eq_of_nhds_neBot (hG_cl.mono hw_tend)
  rw [hGp v'] at hG_eq_lim
  -- Step 4: rigidity of `p` forces `v' = v`, contradicting `q ∉ U`.
  obtain ⟨e_auto, he_iso, he_mark, he_pt⟩ := Quotient.exact hG_eq_lim
  let u : automorphismGroup (markedRelation g m) p.val :=
    ⟨e_auto, he_iso, he_mark⟩
  have hu1 : u = 1 := Subsingleton.elim u 1
  have hv'_eq : v' = v := by
    have h1 : (u.val : Equiv.Perm p.val.curve.C) v' = v' := by
      rw [hu1]
      rfl
    exact h1.symm.trans he_pt
  rw [hq_eq, hv'_eq] at hqU
  exact hqU hU_mem

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark

