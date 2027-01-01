import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! The solution at the origin of a geometric family is the central tuple. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Center
open AN EL DM AtlasFamily

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section Tuple

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {IM : ModelWithCorners ℝ EM HM} {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : GWLocalInput IX X IM Mbar IC C n ℓ r E}

theorem tuple_ext (t t' : GWTuple J) (hb : t.base = t'.base)
    (hm : ∀ (q : J.family.fibre t.base) (q' : J.family.fibre t'.base),
      q.val = q'.val → t.map q = t'.map q')
    (hp : ∀ i, (t.pts i).val = (t'.pts i).val) (he : t.param = t'.param) : t = t' := by
  obtain ⟨b, f, x, e⟩ := t
  obtain ⟨b', f', x', e'⟩ := t'
  dsimp only at hb he hm hp
  subst hb he
  have h1 : f = f' := funext fun q => hm q q rfl
  have h2 : x = x' := funext fun i => Subtype.ext (hp i)
  rw [h1, h2]

end Tuple

variable {I : Context} {g : G I} (w : W g)

theorem exp_zero {T : Tube I} (hT : T.Good) (x : I.X) : T.exp x 0 = x :=
  (hT.2.2.2.2.2.1 x).2.1

theorem tuple_zero (hg : g.Good) (hw : w.Good) : w.tuple 0 0 = g.D.S.center := by
  obtain ⟨hD, -, -, hT, hpre, hlab⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbase, -⟩ := hD
  obtain ⟨-, -, -, -, ⟨C, r, -, hr, hE⟩, hev⟩ := hw
  have h0 : (0 : (w.f 0).X) ∈ w.dom 0 :=
    (hE.self_of_nhds 0).1 (by rw [norm_zero]; exact hr.le)
  obtain ⟨-, hpts, -⟩ := hev.self_of_nhds.2.1.1 0 h0
  have hmap : ∀ q : g.D.C 0, (w.tuple 0 0).map q = g.u 0 q := by
    intro q
    change g.tube.exp (g.u 0 q) (w.fld 0 0 q) = g.u 0 q
    rw [map_zero]
    exact exp_zero hT _
  refine tuple_ext _ _ hbase ?_ ?_ ?_
  · intro q q' h
    exact (hmap q).trans (hpre.1 q' q h.symm)
  · intro i
    let q : g.D.S.P.F.fibre g.D.S.s := ⟨(w.pts 0 0 i).val, hbase ▸ (w.pts 0 0 i).property⟩
    have hq : g.D.S.center.map q = g.u 0 (w.pts 0 0 i) := (hpre.1 q (w.pts 0 0 i) rfl).symm
    have hmem : g.D.S.center.map q ∈ (g.D.S.input.Dpt i).carrier := by
      rw [hq, ← hmap]
      exact (hpts i).2.1.1
    have := (hlab.1 i).2.2 q (subset_closure (hpts i).1) hmem
    exact congrArg Subtype.val this
  · change g.D.S.center.param + w.coeff 0 0 = g.D.S.center.param
    rw [map_zero, add_zero]

theorem read_zero (hg : g.Good) (hw : w.Good) : w.read 0 0 = g.D.origin := by
  have horigin : g.D.origin.val.val = g.D.S.center := hg.1.2.2.2.2.2.1
  have ht := tuple_zero w hg hw
  have h : ∃ y : ↥g.D.U, y.val.val = w.tuple 0 0 := ⟨g.D.origin, horigin.trans ht.symm⟩
  unfold W.read
  rw [dif_pos h]
  exact Subtype.ext (Subtype.ext (h.choose_spec.trans (ht.trans horigin.symm)))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Center
