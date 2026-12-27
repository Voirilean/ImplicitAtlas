import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Unique

/-!
A comparison `LineIso` of regular loci satisfies the geometric predicate `GermPush` of Pardon,
arXiv:1309.2370v6, Definition 7.2.6.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient

section Atlas

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d} {I : Finset ι}

/-- A relief cycle has at most one value at a point. -/
theorem represents_unique {R : Type} [CommRing R] {K : KSet (A.Regular I)}
    (c : GA.ReliefCycle A I R K) (z : A.Regular I) (hz : z ∈ K.1) (v w : GA.chartLine A I z R)
    (hv : c.Represents z hz v) (hw : c.Represents z hz w) : v = w := by
  unfold GA.ReliefCycle.Represents at hv hw
  by_cases hb : z.val ∈ A.charts.bd I
  · rw [dif_pos hb] at hv hw
    obtain ⟨_, e1⟩ := hv
    obtain ⟨_, e2⟩ := hw
    have e := e1.trans e2.symm
    have k := congrArg (eqToHom (GA.chartLine_of_bd A I z hb R).symm).hom e
    rwa [eqToHom_cancel, eqToHom_cancel] at k
  · rw [dif_neg hb] at hv hw
    obtain ⟨_, e1⟩ := hv
    obtain ⟨_, e2⟩ := hw
    have e := e1.trans e2.symm
    have k := congrArg (eqToHom (GA.chartLine_of_not_bd A I z hb R).symm).hom e
    rwa [eqToHom_cancel, eqToHom_cancel] at k

end Atlas

section Push

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {I : Finset κ} {A' : GA.Atlas X' ι d'} {J : Finset ι}
  (L : LineIso A I A' J)

theorem lineIso_germPush (y : A.Regular I) (v : GA.chartLine A I y ℤ) :
    GermPush (A₁ := A) (A₂ := A') ⟨L.chi, L.chi.continuous⟩ y v (L.line y v) := by
  intro K₁ h₁ c₁ hc₁ K₂ h₂ c₂ hc₂
  obtain ⟨Φ, -, hcyc⟩ := stalkByRelief ι X' d' A' ℤ J
  obtain ⟨c₁', H1⟩ := L.push K₁ c₁
  obtain ⟨U, hKU, a, ha⟩ := hcyc _ c₁'
  obtain ⟨U', hKU', a', ha'⟩ := hcyc _ c₂
  have hm : L.chi y ∈ (L.img K₁).1 := (L.mem_img K₁ y).2 (interior_subset h₁)
  have hm' : L.chi y ∈ K₂.1 := interior_subset h₂
  have e1 : (Φ (L.chi y)).hom (HA.openGerm (GA.regularOrientation A' J ℤ) U (L.chi y) (hKU hm) a) =
      L.line y v :=
    represents_unique c₁' _ hm _ _ (ha _ hm) (H1 y (interior_subset h₁) v hc₁)
  have e2 : (Φ (L.chi y)).hom
      (HA.openGerm (GA.regularOrientation A' J ℤ) U' (L.chi y) (hKU' hm') a') = L.line y v :=
    represents_unique c₂ _ hm' _ _ (ha' _ hm') hc₂
  have e : HA.openGerm (GA.regularOrientation A' J ℤ) U (L.chi y) (hKU hm) a =
      HA.openGerm (GA.regularOrientation A' J ℤ) U' (L.chi y) (hKU' hm') a' :=
    (Φ (L.chi y)).toLinearEquiv.injective (e1.trans e2.symm)
  obtain ⟨V, hzV, hVU, hVU', eV⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_res_eq_of_germ_eq
      ℤ (GA.regularOrientation A' J ℤ) U U' (L.chi y) (hKU hm) (hKU' hm') a a' e
  have hV : ∀ᶠ z in nhds y, L.chi z ∈ V :=
    L.chi.continuous.continuousAt (V.2.mem_nhds hzV)
  filter_upwards [hV] with z hzz
  intro m₁ m₂ b₁ b₂ a₁ a₂ h1 h2
  have mz : L.chi z ∈ (L.img K₁).1 := (L.mem_img K₁ z).2 m₁
  have f1 : L.line z a₁ = (Φ (L.chi z)).hom
      (HA.openGerm (GA.regularOrientation A' J ℤ) U (L.chi z) (hKU mz) a) :=
    represents_unique c₁' _ mz _ _ (H1 z m₁ a₁ h1) (ha _ mz)
  have f2 : a₂ = (Φ (L.chi z)).hom
      (HA.openGerm (GA.regularOrientation A' J ℤ) U' (L.chi z) (hKU' m₂) a') :=
    represents_unique c₂ _ m₂ _ _ h2 (ha' _ m₂)
  have f3 : HA.openGerm (GA.regularOrientation A' J ℤ) U (L.chi z) (hKU mz) a =
      HA.openGerm (GA.regularOrientation A' J ℤ) U' (L.chi z) (hKU' m₂) a' := by
    rw [← HA.openGerm_res (GA.regularOrientation A' J ℤ) hVU (L.chi z) hzz a, eV,
      HA.openGerm_res (GA.regularOrientation A' J ℤ) hVU' (L.chi z) hzz a']
  have f : a₂ = L.line z a₁ := by rw [f2, ← f3, ← f1]
  intro h
  change HEq _ (intPart (L.chi z) b₂ a₂)
  rw [f]
  exact (L.line_int z b₁ b₂ a₁).symm

end Push

end ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
end
