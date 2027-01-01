import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2、Prop. 9.2.6(iii) & Def. 4.1.2–3 · GW 图册局部定向性与定向层存在（拓扑部分） -/
theorem verify_XT3_GW_ATLAS_ORIENT_TOPO :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X)
      (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ)
      (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
      (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
      (∀ I, Vertical.TopologyFor D (τ I)) →
      ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
        (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
        (c : ℤ), FirstChernNumber J β c →
        ∀ (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
            (virtualDimension g n (Module.finrank ℝ V) c))
          (hcompact : @CompactSpace _ (chartTop data β hs τ ∅))
          (hc : Covering data β hst),
          Vertical.RegularityPackage data β D →
          (∀ I : Finset Idx,
            letI := τ I
            letI := paramTopology (FinFam data I)
            let d := Module.finrank ℝ (Coeff (FinFam data I))
            let m := virtualDimension g n (Module.finrank ℝ V) c + (d : ℤ)
            ∃ Y : Type, ∃ _ : TopologicalSpace Y,
              ∃ e : ↥(Vertical.locus J β (FinFam data I)) ≃ₜ Y,
              ∃ f : ∀ x : ↥(e '' Vertical.smoothPart J β (FinFam data I)),
                Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I)) ≃ₗ[ℤ]
                  Vertical.localLine (Y := Y) m.toNat x.val,
                Vertical.continuousOrientation m.toNat (e '' Vertical.smoothPart J β (FinFam data I)) f ∧
                ∀ (γ : ThickenedMap.Gamma (FinFam data I))
                  (T : C(Y, Y)) (_ : ∀ y : Y, (e.symm (T y)).val = γ • (e.symm y).val)
                  (ρ : C(Coeff (FinFam data I), Coeff (FinFam data I)))
                  (_ : ∀ u i, ρ u i = (data i.val).obstruction.act (γ i) (u i))
                  (x : ↥(e '' Vertical.smoothPart J β (FinFam data I)))
                  (hx' : T x.val ∈ e '' Vertical.smoothPart J β (FinFam data I))
                  (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
                  (hmapsE : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
                    ρ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))))
                  (v : Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I))),
                  AN.SingHom.relMap T hmapsY m.toNat (f x v) =
                    f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d v)) →
          letI := chartTop data β hs τ ∅
          haveI := hcompact
          haveI := h.t2 ∅
          GA.LocallyOrientable (gwAtlas data β hs h hst hb hf
            (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact) ∧
          ∀ (R : Type) [CommRing R],
            GA.OrientationExists (gwAtlas data β hs h hst hb hf
              (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact) R :=
  @ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo.Main.proved
