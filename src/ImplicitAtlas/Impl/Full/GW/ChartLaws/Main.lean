import ImplicitAtlas.Impl.Full.GW.ChartLaws.Foot
import ImplicitAtlas.Impl.Full.GW.ChartLaws.FootEmpty
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic

/-!
# The chart laws of the Gromov–Witten implicit atlas

Pardon, arXiv:1309.2370v6, §9.2. The chart spaces are Hausdorff, the group actions and the
obstruction coordinates are continuous, the regular locus is invariant, and the footprints are
open (Definition 9.2.4). For the last point the two cases of `Vertical.TopologyFor` are treated
separately: the graph topology when the index set is nonempty, and the Gromov topology when it
is empty.
-/

noncomputable section
open Set
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.ChartLaws.Main

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

/-- The footprint `U_{IK}` is open in any topology allowed by Definition 9.2.4. -/
theorem isOpen_footprint {D : GraphMetrics X} (hD : D.DMCompatible) (hol : atlas.Holomorphic)
    (I K : Finset Idx) (τ : TopologicalSpace (GWSpace data β I))
    (hτ : Vertical.TopologyFor D τ) :
    @IsOpen _ τ (footprint data β I K) := by
  classical
  cases isEmpty_or_nonempty ↥I with
  | inr hne =>
    obtain ⟨gm, rfl⟩ := hτ.1 hne
    letI := thickenedTopology (J := J) (β := β) (α := FinFam data I) gm
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨i₀⟩ := hne
    have hV : ∀ k : ↥(K \ I), ∃ U : Set (ThickenedMapSpace J β (FinFam data I)),
        IsOpen U ∧ a.classOf ∈ U ∧
        ∀ r : StableThickened J β (FinFam data I), r.classOf ∈ U →
          ∃ h : (data k.1).incident r.val.domain r.val.u,
            ∃ φ, (data k.1).IsFibreIdentification r.val.domain r.val.u h φ := by
      intro k
      obtain ⟨hk, hk'⟩ := Finset.mem_sdiff.mp k.2
      obtain ⟨h, φ, hφ⟩ := ha k.1 hk hk'
      exact ChartLaws.Foot.exists_nbhd_incident_identified hol gm a i₀ (data k.1) h φ hφ
    choose U hUo hUm hUr using hV
    refine ⟨⋂ k, U k, fun y hy => ?_, isOpen_iInter_of_finite hUo, mem_iInter.mpr hUm⟩
    obtain ⟨r, rfl⟩ := Quotient.exists_rep y
    exact ⟨r, rfl, fun k hk hk' =>
      hUr ⟨k, Finset.mem_sdiff.mpr ⟨hk, hk'⟩⟩ r (mem_iInter.mp hy _)⟩
  | inl hempty =>
    haveI := hempty
    have hp := hτ.2 hempty
    have h : IsOpen[TopologicalSpace.coinduced
        (emptyEquiv (J := J) (β := β) (α := FinFam data I)) τ]
        (emptyEquiv (J := J) (β := β) (α := FinFam data I) '' footprint data β I K) := by
      letI := TopologicalSpace.coinduced
        (emptyEquiv (J := J) (β := β) (α := FinFam data I)) τ
      refine subset_interior_iff_isOpen.mp fun y hy => ?_
      obtain ⟨_, ⟨a, rfl, ha⟩, rfl⟩ := hy
      let a₀ : StableMap J β g n := emptyToStable a
      obtain ⟨ρ⟩ := (ImplicitAtlas.Impl.Full.GW.TopologyExists.gromovTests W D hD J β g n).1 a₀
      obtain ⟨ε, hε, hball⟩ := ChartLaws.FootEmpty.exists_forgottenBall_incident hD hol a₀ ρ
        (fun k : ↥(K \ I) => data k.1)
        (fun k => ha k.1 (Finset.mem_sdiff.mp k.2).1 (Finset.mem_sdiff.mp k.2).2)
      refine (hp a₀ ρ _).mpr ⟨ε, hε, fun y' hy' => ?_⟩
      obtain ⟨b, rfl, hk⟩ := hball y' hy'
      exact ⟨(stableToEmpty (α := FinFam data I) b).classOf,
        ⟨stableToEmpty b, rfl, fun k hk1 hk2 => hk ⟨k, Finset.mem_sdiff.mpr ⟨hk1, hk2⟩⟩⟩,
        (emptyEquiv (J := J) (β := β) (α := FinFam data I)).apply_symm_apply b.classOf⟩
    have h' := (isOpen_coinduced
      (f := emptyEquiv (J := J) (β := β) (α := FinFam data I)) (t := τ)).mp h
    rwa [(emptyEquiv (J := J) (β := β) (α := FinFam data I)).injective.preimage_image] at h'

theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) → ImplicitAtlas.Full.GW.ChartLaws data β hs τ := by
  intro V _ _ X _ _ W D hD atlas hol J β g n Idx _ data hs τ hτ
  have heq := ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic.proved W D atlas J β g n Idx
    data hs τ hτ
  exact
    { t2 := fun I => ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic.proved.2 W D hD
        (ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved D hD).2 atlas J β g n Idx data hs τ
        hτ I
      act_continuous := heq.1
      coord_continuous := heq.2.1
      foot_open := fun I K _ => by
        letI := τ I
        exact isOpen_induced (isOpen_footprint hD hol I K (τ I) (hτ I))
      reg_act := heq.2.2 }

end ImplicitAtlas.Impl.Full.GW.ChartLaws.Main
end
