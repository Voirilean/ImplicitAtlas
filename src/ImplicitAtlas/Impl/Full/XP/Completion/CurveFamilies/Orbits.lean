import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Projection
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseTopology.VersalBaseIsOpenMap

/-! Pardon §9.2, footnotes 31 and 32. Passing from the actual chart family to
the universal curve quotient: compatibility on the entire fibres implies
openness and fullness identifies both orbit relations. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ}

theorem base_orbits (P : CurvePatch g n) (b c : P.B) :
    P.base b = P.base c ↔ ∃ γ : P.G, γ • b = c := by
  constructor
  · intro h
    obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (P.obj b) (P.obj c)).mp h)
    obtain ⟨γ, hγ, _⟩ := P.full b c e
    exact ⟨γ, hγ.1⟩
  · rintro ⟨γ, rfl⟩
    exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨P.lift γ b⟩)

theorem total_congr (P Q : CurvePatch g n) {b : P.B} {c : Q.B}
    (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val) (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = Q.total (Q.realise c (e.hom x)).val := by
  rw [total_realise, total_realise]
  exact Quotient.sound ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩

theorem total_rep (P : CurvePatch g n) (z : P.T) :
    ∃ (b : P.B) (x : (P.obj b).val.curve.C), (P.realise b x).val = z := by
  refine ⟨P.F.proj z, (P.realise _).symm ⟨z, rfl⟩, ?_⟩
  rw [Homeomorph.apply_symm_apply]

theorem total_eq_iff (P Q : CurvePatch g n) (b : P.B) (c : Q.B)
    (x : (P.obj b).val.curve.C) (y : (Q.obj c).val.curve.C) :
    P.total (P.realise b x).val = Q.total (Q.realise c y).val ↔
      ∃ e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val, e.hom x = y := by
  constructor
  · rw [total_realise, total_realise]
    intro he
    obtain ⟨f, ⟨e, he⟩, _, hxy⟩ := Quotient.exact he
    exact ⟨e, (congrArg (fun i => i x) he).trans hxy⟩
  · rintro ⟨e, rfl⟩
    exact total_congr P Q e x

theorem total_orbits (P : CurvePatch g n) (z w : P.T) :
    P.total z = P.total w ↔ ∃ γ : P.G, γ • z = w := by
  obtain ⟨b, x, rfl⟩ := total_rep P z
  constructor
  · obtain ⟨c, y, rfl⟩ := total_rep P w
    intro he
    obtain ⟨e, rfl⟩ := (total_eq_iff P P b c x y).mp he
    obtain ⟨γ, hγ, _⟩ := P.full b c e
    exact ⟨γ, hγ.2 x⟩
  · rintro ⟨γ, rfl⟩
    rw [P.transport]
    exact total_congr P P (P.lift γ b) x

theorem pointed_open_iff (U : Set (PointedClasses g n)) :
    IsOpen[pointedTopology g n] U ↔
      ∀ Q : CurvePatch g n, WT.HolomorphicPatch Q → IsOpen (Q.total ⁻¹' U) := by
  unfold pointedTopology
  rw [isOpen_iSup_iff]
  exact ⟨fun h Q hQ => isOpen_coinduced.mp (h ⟨Q, hQ⟩),
    fun h Q => isOpen_coinduced.mpr (h Q.1 Q.2)⟩

theorem total_cont (P : CurvePatch g n) (hp : WT.HolomorphicPatch P) :
    @Continuous _ _ P.topT (pointedTopology g n) P.total := by
  letI := pointedTopology g n
  exact ⟨fun U h => (pointed_open_iff U).mp h P hp⟩

theorem total_open (P : CurvePatch g n) (hp : VersalPatch P) :
    @IsOpenMap _ _ P.topT (pointedTopology g n) P.total := by
  intro U hU
  rw [pointed_open_iff]
  intro Q hQ
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro w ⟨z, hz, he⟩
  obtain ⟨b, x, rfl⟩ := total_rep P z
  obtain ⟨c, y, rfl⟩ := total_rep Q w
  obtain ⟨e, rfl⟩ := (total_eq_iff P Q b c x y).mp he
  obtain ⟨f, u, hb, _, hsrc, _, _, _, _, _, hcentral, hfib⟩ := hp.2 Q hQ b c e
  rw [← hcentral]
  have hx : (P.realise b x).val ∈ u.source := by
    rw [hsrc]
    exact show P.F.proj (P.realise b x).val ∈ f.source by
      rw [show P.F.proj (P.realise b x).val = b from (P.realise b x).property]
      exact hb
  rw [← u.map_nhds_eq hx]
  apply mem_map.mpr
  filter_upwards [hU.mem_nhds hz, u.open_source.mem_nhds hx] with v hv hvsrc
  refine ⟨v, hv, ?_⟩
  obtain ⟨a, t, rfl⟩ := total_rep P v
  rw [hsrc] at hvsrc
  have ha : a ∈ f.source := by
    change P.F.proj (P.realise a t).val ∈ f.source at hvsrc
    rwa [show P.F.proj (P.realise a t).val = a from (P.realise a t).property] at hvsrc
  obtain ⟨i, hi⟩ := hfib a ha
  rw [hi]
  exact total_congr P Q i t

theorem proj_cont (g n : ℕ) :
    @Continuous _ _ (pointedTopology g n) (WT.dmTopology g n)
      (UniversalCurve.coarseProjQuot (markedRelation g n)) := by
  letI := WT.dmTopology g n
  letI := pointedTopology g n
  refine ⟨fun U hU => (pointed_open_iff _).mpr ?_⟩
  intro Q hQ
  exact hU.preimage ((continuous_dmTopology_base g n Q hQ).comp Q.F.proj_continuous)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
