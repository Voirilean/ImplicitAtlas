import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportAtlas.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_PULLBACK_TATLAS :
    (∀ {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {S S' ι κ : Type} [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
    [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
    (SA : VA.StratifiedAtlas X' S' ι d') (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) (hd : d = d'),
    (∀ I, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.charts.space I = SA.atlas.charts.space (J I)) ∧
    (∀ I (y : (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.charts.space I), HEq (ResolutionPullback.transportSpace SA g φ r J hJ hd I y) y) ∧
    IsRestriction (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.toPre SA.atlas.toPre r (fun x y => y = g x)
      (ResolutionPullback.transportSpace SA g φ r J hJ hd) ∧
    (∀ I y, SA.chartLevel _ (ResolutionPullback.transportSpace SA g φ r J hJ hd I y) = φ ((ResolutionPullback.transportAtlas SA g φ r J hJ hd).chartLevel I y)) ∧
    (∀ x, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.level x = φ.symm (SA.baseStrata.level (g x))) ∧
    (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.boundary = φ ⁻¹' SA.baseStrata.boundary ∧
    (∀ s, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.dim s = SA.baseStrata.dim (φ s)) ∧
    (∀ s, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).orientData.line s = SA.orientData.line (φ s))) ∧
  (∀ {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
      [DecidableEq ι] {d : ℤ} (SA : VA.StratifiedAtlas X S ι d)
      (hJ : (fun I : Finset ι => I) = fun I => I.image (Equiv.refl ι)),
    ResolutionPullback.transportAtlas SA (Homeomorph.refl X) (OrderIso.refl S) (Equiv.refl ι)
      (fun I => I) hJ rfl = SA) ∧
  (∀ {X X' X'' S S' S'' ι κ μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S'] [PartialOrder S'']
      [Fintype S''] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {d d' d'' : ℤ}
      (SA : VA.StratifiedAtlas X'' S'' ι d'')
      (g₁ : X' ≃ₜ X'') (φ₁ : S' ≃o S'') (r₁ : κ ≃ ι) (J₁ : Finset κ → Finset ι)
      (h₁ : J₁ = fun I => I.image r₁) (e₁ : d' = d'')
      (g₂ : X ≃ₜ X') (φ₂ : S ≃o S') (r₂ : μ ≃ κ) (J₂ : Finset μ → Finset κ)
      (h₂ : J₂ = fun I => I.image r₂) (e₂ : d = d')
      (J₃ : Finset μ → Finset ι) (h₃ : J₃ = fun I => I.image (r₂.trans r₁)),
    ResolutionPullback.transportAtlas
        (ResolutionPullback.transportAtlas SA g₁ φ₁ r₁ J₁ h₁ e₁) g₂ φ₂ r₂ J₂ h₂ e₂ =
      ResolutionPullback.transportAtlas SA (g₂.trans g₁) (φ₂.trans φ₁) (r₂.trans r₁) J₃ h₃
        (e₂.trans e₁)) :=
  @ResolutionPullback.tatlas_proved
