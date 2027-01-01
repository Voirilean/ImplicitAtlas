import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Nonempty
import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Empty

/-!
# Openness of the Gromov–Witten footprint maps (`chartPsi`)

Pardon, arXiv:1309.2370v6, §9.2: for every inclusion `I ⊆ K`, the footprint map
`chartPsi : GA.extraZero (gwCharts ...) I K → (gwCharts ...).foot I K` is an open map.
-/

noncomputable section
open Set
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Main

private lemma forget_self {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}
    (I : Finset Idx) (hII : I ⊆ I) (hst : ForgetStable (data := data) β I I hII)
    (y : GWSpace data β I) (hy : y ∈ zeroLocus data β I I) :
    forget hst y hy = y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  change forget hst a.classOf hy = a.classOf
  rw [forget_mk hst a hy hy]
  exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
    hom := MarkedCurve.Iso.refl _
    u_eq := fun _ => rfl
    φ_eq := fun _ _ => rfl
    param_eq := fun _ => rfl }⟩

/-- Pardon §9.2: every GW footprint map `chartPsi` is an open map. -/
theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
          (hb : ForgetBijection hst) (I K : Finset Idx) (hIK : I ⊆ K),
            IsOpenMap (chartPsi data β hs h hst hb I K hIK) := by
  intro V _ _ X _ _ W D hD atlas hol J β g n Idx _ data hs τ hτ h hst hb I K hIK
  intro U_sub hU_sub
  -- Unpack `U_sub` in the subtype topology of `chartTop K` to an open set `U` in `τ K`.
  obtain ⟨U_chart, hU_chart_open, rfl⟩ := isOpen_induced_iff.mp hU_sub
  obtain ⟨U, hU_open, rfl⟩ :=
    (isOpen_induced_iff (t := τ K) (f := chartPt data β hs K)).mp hU_chart_open
  let S : Set (GWSpace data β I) :=
    {x | ∃ y ∈ U, ∃ hy : y ∈ zeroLocus data β I K, forget (hst I K hIK) y hy = x}
  -- Show `S` is open in `τ I`.
  have hS_open : @IsOpen _ (τ I) S := by
    cases isEmpty_or_nonempty ↥I with
    | inr hI =>
      have hK : Nonempty ↥K := hI.map (inclEmb hIK)
      obtain ⟨gm_I, hτI⟩ := (hτ I).1 hI
      obtain ⟨gm_K, hτK⟩ := (hτ K).1 hK
      rw [hτI]
      rw [hτK] at hU_open
      exact Nonempty.open_forget_nonempty hIK hI hol (hst I K hIK) gm_I gm_K hU_open
    | inl hI =>
      cases isEmpty_or_nonempty ↥K with
      | inr hK =>
        obtain ⟨gm_K, hτK⟩ := (hτ K).1 hK
        rw [hτK] at hU_open
        exact Empty.open_forget_empty hD hol hIK hI (hst I K hIK) (τ I) ((hτ I).2 hI)
          gm_K hU_open
      | inl hK =>
        have hIK_eq : I = K := Finset.ext fun a =>
          ⟨fun ha => (hI.false ⟨a, ha⟩).elim, fun ha => (hK.false ⟨a, ha⟩).elim⟩
        subst hIK_eq
        have hSU : S = U := by
          ext x; constructor
          · rintro ⟨y, hyU, hyz, rfl⟩
            rwa [forget_self I hIK (hst I I hIK) y hyz]
          · intro hxU
            have hxz : x ∈ zeroLocus data β I I := fun k hk => (hk k.2).elim
            exact ⟨x, hxU, hxz, forget_self I hIK (hst I I hIK) x hxz⟩
        rwa [hSU]
  -- Relate the image under `chartPsi` to the preimage of `S` under `chartPt I ∘ Subtype.val`.
  have himg : chartPsi data β hs h hst hb I K hIK ''
      (Subtype.val ⁻¹' (chartPt data β hs K ⁻¹' U)) =
      Subtype.val ⁻¹' (chartPt data β hs I ⁻¹' S) := by
    ext ⟨x, hx⟩; constructor
    · rintro ⟨⟨y, hy⟩, hyU, hEq⟩
      have hyz : chartPt data β hs K y ∈ zeroLocus data β I K :=
        (mem_extraZero_gw data β hs h I K y).1 hy
      refine ⟨chartPt data β hs K y, hyU, hyz, ?_⟩
      have h1 : (chartPt data β hs I).symm (forget (hst I K hIK) (chartPt data β hs K y) hyz) = x :=
        congrArg Subtype.val hEq
      have h2 := congrArg (chartPt data β hs I) h1
      simpa only [Equiv.apply_symm_apply] using h2
    · rintro ⟨y, hyU, hyz, hforget⟩
      have hy_zero : chartPt data β hs K ((chartPt data β hs K).symm y) ∈ zeroLocus data β I K := by
        rwa [Equiv.apply_symm_apply]
      have hy_extra : (chartPt data β hs K).symm y ∈ GA.extraZero (gwCharts data β hs h) I K :=
        (mem_extraZero_gw data β hs h I K _).2 hy_zero
      refine ⟨⟨(chartPt data β hs K).symm y, hy_extra⟩, ?_, ?_⟩
      · change chartPt data β hs K ((chartPt data β hs K).symm y) ∈ U
        rwa [Equiv.apply_symm_apply]
      · apply Subtype.ext
        apply (chartPt data β hs I).injective
        change chartPt data β hs I ((chartPt data β hs I).symm _) = chartPt data β hs I x
        rw [Equiv.apply_symm_apply]
        exact (forget_congr data β (hst I K hIK) (Equiv.apply_symm_apply _ _) _ hyz).trans hforget
  rw [himg]
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  exact isOpen_induced ((isOpen_induced_iff (t := τ I) (f := chartPt data β hs I)).mpr ⟨S, hS_open, rfl⟩)

end ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Main
end
