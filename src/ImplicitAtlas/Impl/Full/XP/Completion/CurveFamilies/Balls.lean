import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Drop
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Forget
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Hausdorff

/-! Pardon Definition 9.1.3 and note 30, for the target consisting of a point.
Hausdorff balls refer to the fibres in the coarse universal curve, not
to arbitrary choices of parametrizations of their normalizations. -/
noncomputable section
open scoped Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n r : ℕ} {D : CurveMetrics} {A : CurveCharts}

theorem pointed_eq (B : StableMarked g n) :
    pointedImage B = UniversalCurve.coarseProjQuot (markedRelation g n) ⁻¹' {DMcoarsePoint _ B} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hz
    obtain ⟨w, hw⟩ := (coarseFibre_orbits (markedRelation g n) B).1 ⟨z, hz⟩
    exact ⟨w, congrArg Subtype.val hw⟩

theorem fibre_nonempty (x : StableClasses g n) :
    (UniversalCurve.coarseProjQuot (markedRelation g n) ⁻¹' {x}).Nonempty := by
  obtain ⟨B, rfl⟩ := Quotient.exists_rep x
  haveI := B.val.curve.connected
  obtain ⟨z⟩ := (inferInstance : Nonempty B.val.curve.C)
  exact ⟨Quotient.mk _ ⟨B, z⟩, rfl⟩

theorem rigid_centre (B : StableMarked g n) (ρ : Rigidification B.val) :
    let C : StableMarked g (n+ρ.ℓ) := ⟨_, ρ.stable⟩
    ∃ hs : IsStable (markedRelation g n) (dropAux (n := n) (r := ρ.ℓ) C.val),
      DMcoarsePoint (markedRelation g n) ⟨_, hs⟩ = DMcoarsePoint _ B := by
  let C : StableMarked g (n+ρ.ℓ) := ⟨_, ρ.stable⟩
  let e : MarkedCurve.Iso (dropAux (n := n) (r := ρ.ℓ) C.val) B.val :=
    identIso (X := dropAux (n := n) (r := ρ.ℓ) C.val) B.val.legal
      (addMarks_old B.val ρ.ℓ ρ.y ρ.hy)
  have h := markedIso_iff_nonemptyIso.mpr ⟨e⟩
  exact ⟨(IsStable.congr_iff _ h).mpr B.property, (DMcoarsePoint_eq _ _ _).mpr h⟩

theorem rigid_iff (hg : stableRange g n)
    (ha : ∀ k (h : stableRange g k), atlasComparison D (A g k h))
    (hl : ∀ k, stableRange g k → lastSectionComparison D g k)
    (hr : ∀ r (k : stableRange g (n+r)) x y,
      localRemarking (n := n) (ℓ := r) (r := 0) (A g (n+r) k x) (A g n hg y))
    (B : StableMarked g n) (ρ : Rigidification B.val) (U : Set (StableClasses g n)) :
    letI := D.curves g n
    DMcoarsePoint _ B ∈ interior U ↔ ∃ V ∈ rigidCurveBalls D B ρ, V ⊆ U := by
  let C : StableMarked g (n+ρ.ℓ) := ⟨_, ρ.stable⟩
  letI := D.curves g n
  letI := D.curves g (n+ρ.ℓ)
  letI := D.points g (n+ρ.ℓ)
  let π := UniversalCurve.coarseProjQuot (markedRelation g (n+ρ.ℓ))
  have k : stableRange g (n+ρ.ℓ) := by unfold stableRange at hg ⊢; omega
  have a := ha _ k
  haveI := a.2.2.1
  have hc : Continuous π := a.2.2.2.2.1
  obtain ⟨f, hf, ho, hval⟩ := forgetOpen ha hl hg ρ.ℓ
  have hdrop : ∀ (L : StableMarked g (n+ρ.ℓ))
      (hs : IsStable (markedRelation g n) (dropAux (n := n) (r := ρ.ℓ) L.val)),
      f (DMcoarsePoint _ L) = DMcoarsePoint (markedRelation g n) ⟨_, hs⟩ := by
    intro L hs
    let e := MarkedCurve.Iso.refl (dropAux (n := n) (r := ρ.ℓ) L.val)
    exact hval L ⟨hg, ⟨_, hs⟩, e.hom, Contraction.iso e⟩
  obtain ⟨hs, he⟩ := rigid_centre B ρ
  have hfC : f (DMcoarsePoint _ C) = DMcoarsePoint _ B := (hdrop C hs).trans he
  rw [mem_interior_iff_mem_nhds, ← hfC]
  constructor
  · intro hu
    obtain ⟨ε, hε, hnear⟩ := near_fibre hc (fibre_nonempty (DMcoarsePoint _ C))
      (hf.continuousAt hu)
    refine ⟨_, ⟨ε, hε, rfl⟩, ?_⟩
    rintro _ ⟨L, hL, rfl, hdist⟩
    rw [← hdrop L hL]
    apply hnear _ (fibre_nonempty _)
    rwa [← pointed_eq L, ← pointed_eq C]
  · rintro ⟨_, ⟨ε, hε, rfl⟩, hsub⟩
    have hnear := fibre_near hc (projection_open a) (DMcoarsePoint _ C) hε
    have hopen := drop_open hg k a (ha _ hg) (hr _ k)
    have hm : DMcoarsePoint _ C ∈ uncontracted g n ρ.ℓ := ⟨C, rfl, hs⟩
    apply isOpenMap_iff_nhds_le.mp ho
    change ∀ᶠ x in 𝓝 (DMcoarsePoint _ C), f x ∈ U
    filter_upwards [hnear, hopen.mem_nhds hm] with x hx hx'
    obtain ⟨L, rfl, hL⟩ := hx'
    apply hsub
    refine ⟨L, hL, (hdrop L hL).symm, ?_⟩
    rw [pointed_eq L, pointed_eq C]
    exact hx

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
