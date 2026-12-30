import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Remark
/-! The part where dropping auxiliary labels does not contract anything is open.
Use the remarking lift with no replacement points. -/
noncomputable section
open scoped Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r : ℕ} {D : CurveMetrics} {A : CurveCharts}

def uncontracted (g n r : ℕ) : Set (StableClasses g (n+r)) :=
  {x | ∃ B : StableMarked g (n+r), DMcoarsePoint _ B = x ∧
    IsStable (markedRelation g n) (dropAux (n := n) (r := r) B.val)}

theorem drop_open (h : stableRange g n) (k : stableRange g (n+r))
    (ha : atlasComparison D (A g (n+r) k)) (hb : atlasComparison D (A g n h))
    (hr : ∀ x y, localRemarking (n := n) (ℓ := r) (r := 0) (A g (n+r) k x) (A g n h y)) :
    letI := D.curves g (n+r)
    IsOpen (uncontracted g n r) := by
  letI := D.curves g (n+r)
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨B, rfl, hs⟩
  let x := DMcoarsePoint _ B
  let B₀ : StableMarked g n := ⟨dropAux (n := n) (r := r) B.val, hs⟩
  let y := DMcoarsePoint _ B₀
  let P := A g (n+r) k x
  let Q := A g n h y
  obtain ⟨⟨b, hb'⟩, hP⟩ := ha.2.2.2.2.2.1 x
  obtain ⟨⟨c, hc⟩, _⟩ := hb.2.2.2.2.2.1 y
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp
    ((DMcoarsePoint_eq _ (P.obj b) B).mp hb')
  obtain ⟨d⟩ := markedIso_iff_nonemptyIso.mp
    ((DMcoarsePoint_eq _ B₀ (Q.obj c)).mp hc.symm)
  let i : Fin n ↪ Fin (n+r) := ⟨Fin.castAdd r, Fin.castAdd_injective n r⟩
  let e' : MarkedCurve.Iso (dropAux (n := n) (r := r) (P.obj b).val) B₀.val :=
    ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictIso e i
  let j : Fin 0 → Fin (n+r) := Fin.elim0
  have he : ∀ a, ∃ l : legalMarks (P.obj a).val.curve.ν
      (newLabels (n := n) (ℓ := r) (P.obj a).val ((P.obj a).val.mark ∘ j)),
      remarkCurve (n := n) (ℓ := r) (P.obj a).val ((P.obj a).val.mark ∘ j) l =
        dropAux (n := n) (r := r) (P.obj a).val := by
    intro a
    let M := (P.obj a).val
    have hm : newLabels (n := n) (ℓ := r) M (M.mark ∘ j) =
        (dropAux (n := n) (r := r) M).mark := by
      funext t
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := 0)).surjective t
      cases u with
      | inr v => exact Fin.elim0 v
      | inl v =>
        simp only [newLabels, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
    refine ⟨by rw [hm]; exact (dropAux (n := n) (r := r) M).legal, ?_⟩
    unfold remarkCurve dropAux
    congr 1
  have hn := from_remarks (hr x y) b c j (fun a => dropAux (n := n) (r := r) (P.obj a).val)
    he (e'.trans d) univ univ_mem
  have ho := isOpenMap_iff_nhds_le.mp hP.2.1 b
  rw [hb'] at ho
  apply ho
  change ∀ᶠ a in 𝓝 b, P.base a ∈ uncontracted g n r
  filter_upwards [hn] with a ha'
  obtain ⟨c', _, hi⟩ := ha'
  exact ⟨P.obj a, rfl, (IsStable.congr_iff _ (markedIso_iff_nonemptyIso.mpr hi)).mpr
    (Q.obj c').property⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
