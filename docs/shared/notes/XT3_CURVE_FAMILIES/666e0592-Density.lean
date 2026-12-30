import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Set Filter
open scoped Manifold Topology ContDiff
open Universality.Existence.BufferedCousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-! Smooth fibres are dense in any holomorphic nodal family. A smoothing
parameter cannot vanish on an open set: its zero section would furnish a
right inverse to the differential at a critical point. -/
variable {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) (D : WorkingCover F b)

theorem smoothing (j : Fin D.δ) (W : Set F.B) (hw : IsOpen W) (hw' : W.Nonempty)
    (hV : W ⊆ D.Vn) : ∃ a ∈ W, D.τ j a ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha⟩ := hw'
  let s : F.B → F.T := fun p => D.Z j p 0 0
  have ht := D.hδr.trans D.hδr_lt
  have ht' : ‖(0 : ℂ)‖ < D.δrPlus := by simpa using ht
  have hi : ∀ p ∈ W, s p ∈ D.Oplus j ∧ F.F.proj (s p) = p ∧
      D.X j (s p) = 0 ∧ D.Y j (s p) = 0 :=
    fun p hp => D.hinverse j p (hV hp) 0 0 ht' ht' (by rw [mul_zero,h p hp])
  have hs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω s W := by
    have ha' : ContMDiff 𝓘(ℂ, BaseModel g n)
        ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun p : F.B => ((p,(0:ℂ)),(0:ℂ))) :=
      (contMDiff_id.prod_mk contMDiff_const).prod_mk contMDiff_const
    exact (D.hZ j).comp ha'.contMDiffOn (fun p hp => ⟨hV hp, ht', ht', by
      change (0:ℂ) * 0 = D.τ j p
      rw [mul_zero,h p hp]⟩)
  have hd := (IsomProper.Assembly.hasMFDerivAt_real
    ((hs.contMDiffAt (hw.mem_nhds ha)).mdifferentiableAt (by simp))).mdifferentiableAt
  have hp := (F.geom.projection (s a)).mdifferentiableAt (by simp)
  have he : F.F.proj ∘ s =ᶠ[𝓝 a] id :=
    mem_of_superset (hw.mem_nhds ha) (fun p h => (hi p h).2.1)
  have hns := (D.hns j _ (hi a ha).1).mpr (hi a ha).2.2
  apply hns
  intro y
  refine ⟨mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) s a y,?_⟩
  have heq := he.mfderiv_eq (I := 𝓘(ℝ, BaseModel g n)) (I' := 𝓘(ℝ, BaseModel g n))
  rw [mfderiv_comp _ hp hd, mfderiv_id] at heq
  exact DFunLike.congr_fun heq y

theorem simultaneous (W : Set F.B) (hw : IsOpen W) (hw' : W.Nonempty)
    (hV : W ⊆ D.Vn) (S : Finset (Fin D.δ)) : ∃ a ∈ W, ∀ j ∈ S, D.τ j a ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨hw'.choose, hw'.choose_spec, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨y,hy,hτ⟩ := smoothing F b D i W hw hw' hV
    have ho : IsOpen (W ∩ D.τ i ⁻¹' ({0} : Set ℂ)ᶜ) :=
      ((D.hτ i).continuousOn.mono hV).isOpen_inter_preimage hw isClosed_singleton.isOpen_compl
    obtain ⟨x,⟨hx,hx'⟩,hs⟩ := ih _ ho ⟨y,hy,hτ⟩ (fun _ h => hV h.1)
    refine ⟨x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx'
    exact hs j hj

theorem singular (a : F.B) (z : (F.obj a).val.curve.C) :
    (F.realise a z).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      z ∈ (F.obj a).val.curve.nodes := by
  constructor
  · intro h
    obtain ⟨u,v,hne,huv⟩ := (F.geom.norm a).two_lifts (F.realise a z) h
    refine ⟨(F.norm a).symm u, (F.norm a).symm v, fun hh => hne ((F.norm a).symm.injective hh), ?_, ?_⟩
    · apply (F.realise a).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (huv u).mpr (.inl rfl)
    · apply (F.realise a).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (huv v).mpr (.inr rfl)
  rintro ⟨u,v,hne,hu,hv⟩ hs
  apply hne
  apply (F.norm a).injective
  have he : (F.geom.norm a).ν (F.norm a u) = F.realise a z := by rw [← F.descent, hu]
  exact (F.geom.norm a).unique_lift (F.norm a u) (F.norm a v) (by rwa [he]) (by rw [he,← F.descent,hv])

theorem dense_smooth (hg : stableRange g n) :
    Dense {a : F.B | (F.obj a).val.curve.nodes = ∅} := by
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨p,hp⟩
  rcases Set.eq_empty_or_nonempty (F.obj p).val.curve.nodes with hh|hh
  · exact ⟨p,hp,hh⟩
  obtain ⟨E⟩ := exists_working_cover hg F p hh F p (MarkedCurve.Iso.refl _)
  let G := F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∪ ⋃ j, E.O j
  have ho : IsOpen G := F.geom.open_smooth.union (isOpen_iUnion E.hO)
  have hG : ∀ z, F.F.proj z = p → z ∈ G := by
    intro z hz
    obtain ⟨x,hx⟩ := (F.realise p).surjective ⟨z,hz⟩
    have he : (F.realise p x).val = z := congrArg Subtype.val hx
    rw [← he]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨i,rfl⟩ := E.hq_all x ((singular F p x).mp h)
    exact mem_iUnion.mpr ⟨i,E.hpO i⟩
  obtain ⟨U,hU,hpU,hUG⟩ := IsomRigid.Limit.Basic.fibre_tube F p G ho hG
  obtain ⟨a,⟨⟨ha,haU⟩,_⟩,hτ⟩ := simultaneous F p E _ ((hw.inter hU).inter E.hVn)
    ⟨p,⟨hp,hpU⟩,E.hbVn⟩ inter_subset_right Finset.univ
  refine ⟨a, ha, Set.Subset.antisymm ?_ (Set.empty_subset _)⟩
  intro x hx
  exfalso
  have hs := (singular F a x).mpr hx
  let z := (F.realise a x).val
  have he : F.F.proj z = a := (F.realise a x).property
  have hz := hUG z (by rwa [he])
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hz.resolve_left hs)
  have hi' := E.O_subset i hi
  obtain ⟨h1,_⟩ := (E.hns i z hi').mp hs
  apply hτ i (Finset.mem_univ _)
  rw [← he, ← E.hprod i z hi', h1, zero_mul]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
