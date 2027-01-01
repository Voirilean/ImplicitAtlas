import ImplicitAtlas.Impl.Full.GW.ChartLaws.Foot

/-!
# The germ of a thickening family, and incidence from tracked points

Two facts shared by both cases of footprint openness. Near a remarked curve identified with a
fibre of the family of `d`, every remarking is again identified with a fibre. A map whose
intersections with `d.D` are transverse and listed by `z`, with the remarked curve identified
with a fibre, is incident to `d` and carries a fibre identification.
-/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.ChartLaws.Germ

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M}

set_option maxHeartbeats 2000000 in
theorem exists_family_germ
    (hol : atlas.Holomorphic) {ℓ : ℕ} (hℓ : stableRange g (n+ℓ))
    (d : ThickeningDatum g n atlas J)
    (Q : CurvePatch g (n+ℓ)) (hQ : CurvePatchHolomorphic Q) (q₀ : Q.B)
    (y₀ : Fin d.r → (Q.obj q₀).val.curve.C)
    (hleg₀ : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩) (m₀ : d.M)
    (hC₀ : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (d.family.obj m₀).val) :
    ∃ O : Set (Q.B × (Fin d.r → Q.T)), IsOpen O ∧
      (q₀, fun j => (Q.realise q₀ (y₀ j)).val) ∈ O ∧
      ∀ (b : Q.B) (y : Fin d.r → (Q.obj b).val.curve.C),
        (b, fun j => (Q.realise b (y j)).val) ∈ O →
        ∃ hleg : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨b, y⟩, ∃ m : d.M,
          ∃ τ : Equiv.Perm (Fin d.r),
            Nonempty (MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨b, y⟩ hleg)
              (reindex (n := n) (d.family.obj m).val τ)) := by
  classical
  have hr : stableRange g (n + d.r) := markedRange_iff.mp d.range_ok
  let cls : StableClasses g (n + d.r) :=
    DM.DMcoarsePoint (markedRelation g (n + d.r)) (d.family.obj m₀)
  let Pc : CurvePatch g (n + d.r) := atlas.charts g (n + d.r) hr cls
  have hPc : CurvePatchHolomorphic Pc := hol g (n + d.r) hr cls
  obtain ⟨s₀, hs₀⟩ := atlas.covers g (n + d.r) hr cls
  obtain ⟨_, ⟨iso₀, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + d.r)) (d.family.obj m₀) (Pc.obj s₀)).mp hs₀.symm
  let aux₀ : AuxiliaryIso (n := n) (d.family.obj m₀) (Pc.obj s₀) 1 :=
    { lift := iso₀.lift
      hom := iso₀.hom
      hom_ν := iso₀.hom_ν
      hom_mark := fun k => (iso₀.hom_mark k).trans (by
        change (Pc.obj s₀).val.mark k = (Pc.obj s₀).val.mark (auxIndex n 1 k)
        congr 1
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        rcases x with j | j <;> simp [auxIndex]) }
  obtain ⟨f, ud, hm₀, hf_m₀, -, -, -, -, -, -, -, hfib⟩ := (d.presentation cls).1 m₀ s₀ 1 aux₀
  have hiso : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (Pc.obj s₀).val := hC₀.trans iso₀
  letI : TopologicalSpace (PatchLabels Q d.r) := Label.labelTop Q d.r
  obtain ⟨U, c, F, hU_open, hU_mem, hc_cont, -, hc_center, -, hU⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark.exists_local_remarking
      hℓ hr Q hQ Pc hPc q₀ y₀ hleg₀ s₀ hiso
  have hU' : IsOpen (U ∩ c ⁻¹' f.target) :=
    hc_cont.isOpen_inter_preimage hU_open f.open_target
  obtain ⟨O', hO'_open, hO'⟩ := isOpen_induced_iff.mp hU'
  refine ⟨O', hO'_open, ?_, fun b y hmemO => ?_⟩
  · have hmem : (⟨q₀, y₀⟩ : PatchLabels Q d.r) ∈ U ∩ c ⁻¹' f.target := by
      refine ⟨hU_mem, ?_⟩
      change c ⟨q₀, y₀⟩ ∈ f.target
      rw [hc_center, ← hf_m₀]
      exact f.map_source hm₀
    rw [← hO'] at hmem
    exact hmem
  · have hmem : (⟨b, y⟩ : PatchLabels Q d.r) ∈ U ∩ c ⁻¹' f.target := by
      rw [← hO']
      exact hmemO
    obtain ⟨hz, i, -⟩ := hU _ hmem.1
    let m := f.symm (c ⟨b, y⟩)
    have hm : m ∈ f.source := f.map_target hmem.2
    have hfm : f m = c ⟨b, y⟩ := f.right_inv hmem.2
    obtain ⟨τ, e, -⟩ := hfib m hm
    refine ⟨hz, m, τ.symm, ?_⟩
    have key : ∀ s : Pc.B, s = c ⟨b, y⟩ →
        Nonempty (MarkedCurve.Iso (d.family.obj m).val (reindex (n := n) (Pc.obj s).val τ)) →
        Nonempty (MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨b, y⟩ hz)
          (reindex (n := n) (d.family.obj m).val τ.symm)) := by
      intro s hs ⟨e⟩
      subst hs
      have t : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨b, y⟩ hz)
          (Pc.obj (c ⟨b, y⟩)).val := i
      refine ⟨{
        lift := t.lift.trans e.lift.symm
        hom := t.hom.trans e.hom.symm
        hom_ν := fun w => ?_
        hom_mark := fun k => ?_ }⟩
      · apply e.hom.injective
        change e.hom (e.hom.symm (t.hom _)) =
          e.hom ((d.family.obj m).val.curve.ν (e.lift.symm (t.lift w)))
        rw [e.hom.apply_symm_apply, e.hom_ν, e.lift.apply_symm_apply]
        exact t.hom_ν w
      · apply e.hom.injective
        change e.hom (e.hom.symm (t.hom _)) =
          e.hom ((d.family.obj m).val.mark (auxIndex n τ.symm k))
        rw [e.hom.apply_symm_apply, t.hom_mark, e.hom_mark]
        change _ = (Pc.obj (c ⟨b, y⟩)).val.mark (auxIndex n τ (auxIndex n τ.symm k))
        rw [ChartLaws.Foot.auxIndex_cancel]
    exact key (f m) hfm ⟨e⟩

theorem incident_identified_of_family
    (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n) (u : A.curve.C → X)
    (hsm : A.curve.IsSmooth 𝓘(ℝ, E) u)
    (z : Fin d.r → A.curve.C) (hz_int : ∀ j, u (z j) ∈ d.D.interior)
    (hz_inj : Function.Injective z) (hz_all : ∀ w, u w ∈ d.D.carrier → ∃ j, z j = w)
    (hz_nspec : ∀ j, z j ∉ specialPoints A)
    (hz_surj : ∀ j, Function.Surjective (normalDerivative d.D A u (z j)))
    (m : d.M) (τ : Equiv.Perm (Fin d.r))
    (hiso : ∀ hz : legalMarks A.curve.ν (Fin.append A.mark z),
      Nonempty (MarkedCurve.Iso
        (⟨A.curve, Fin.append A.mark z, hz, A.genus_eq⟩ : MarkedCurve g (n+d.r))
        (reindex (n := n) (d.family.obj m).val τ))) :
    ∃ h : d.incident A u, ∃ φ, d.IsFibreIdentification A u h φ := by
  classical
  have hbij : Function.Bijective
      (fun j => (⟨z j, (hz_int j).1⟩ : ↥(u ⁻¹' d.D.carrier))) := by
    refine ⟨fun j k h => hz_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hz_all w hw
    exact ⟨j, Subtype.ext hj⟩
  let e' : ↥(u ⁻¹' d.D.carrier) ≃ Fin d.r := (Equiv.ofBijective _ hbij).symm
  have hextra : d.extra (A := A) (u := u) e' = z := funext fun j => rfl
  have hinc : d.incident A u := by
    refine (meetsExactly_iff _ _ _ _).mpr ⟨⟨hsm, ?_, ?_⟩, ⟨e'⟩⟩
    · refine eq_empty_of_forall_not_mem fun w hw => ?_
      have hw' : u w ∈ d.D.bdry := hw
      obtain ⟨j, rfl⟩ := hz_all w (d.D.bdry_subset hw')
      exact (hz_int j).2 hw'
    · intro w hw
      obtain ⟨j, rfl⟩ := hz_all w hw
      exact ⟨hz_nspec j, hz_surj j⟩
  have hleg : legalMarks A.curve.ν (Fin.append A.mark z) := by
    have h := d.extra_legal hinc e'
    rwa [hextra] at h
  obtain ⟨ι⟩ := hiso hleg
  have ι' : MarkedCurve.Iso (d.withIntersections hinc e')
      (reindex (n := n) (d.family.obj m).val τ) := ι
  exact ⟨hinc, fun x => (d.family.realise m (ι'.hom x)).val, e', m, τ, ι', fun _ => rfl⟩

end ImplicitAtlas.Impl.Full.GW.ChartLaws.Germ
end
