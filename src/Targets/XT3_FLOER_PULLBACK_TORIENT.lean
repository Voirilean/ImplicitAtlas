import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.FA CategoryTheory TopologicalSpace

theorem verify_XT3_FLOER_PULLBACK_TORIENT :
    (∀ (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
      (g : X ≃ₜ X') (O : GA.OrientationSystem X' R),
    (ResolutionPullback.pullbackOrientation g O).openModule =
      HA.directOpen (⟨g.symm, g.symm.continuous⟩ : C(X', X)) O.openModule ∧
    ∀ (K : Set X) (s : ∀ x : K, (ResolutionPullback.pullbackOrientation g O).fiber x.1) (K' : Set X')
      (s' : ∀ y : K', O.fiber y.1), K' = g '' K →
      (∀ (x : K) (y : K'), y.1 = g x.1 → HEq (s' y) (ResolutionPullback.pullbackFiber g O x.1 (s x))) →
      (GA.IsSection (ResolutionPullback.pullbackOrientation g O) K s ↔ GA.IsSection O K' s')) ∧
  (∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (O : GA.OrientationSystem X R),
    ResolutionPullback.pullbackOrientation (Homeomorph.refl X) O = O) ∧
  (∀ (R : Type) [CommRing R] (X X' X'' : Type) [TopologicalSpace X] [TopologicalSpace X']
      [TopologicalSpace X''] (g : X ≃ₜ X') (g' : X' ≃ₜ X'') (O : GA.OrientationSystem X'' R),
    ResolutionPullback.pullbackOrientation g (ResolutionPullback.pullbackOrientation g' O) = ResolutionPullback.pullbackOrientation (g.trans g') O ∧
    ∀ x v w, HEq w v → HEq (ResolutionPullback.pullbackFiber (g.trans g') O x w)
      (ResolutionPullback.pullbackFiber g' O (g x) (ResolutionPullback.pullbackFiber g (ResolutionPullback.pullbackOrientation g' O) x v))) ∧
  (∀ {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
      {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
      (A : GA.Atlas X κ d) (A' : GA.Atlas X' ι d') (g : X ≃ₜ X') (r : κ ≃ ι)
      (h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r))
      (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')
      (O : GA.OrientationSystem X' ℤ) (e : GA.OrientationIdentification A' ℤ O),
    (GA.CompatibleIdentification A' ℤ O e →
      GA.CompatibleIdentification A ℤ (ResolutionPullback.pullbackOrientation g O) (ResolutionPullback.pullbackIdentification A A' g r h hr hd O e)) ∧
    (GA.LocallyOrientable A' → GA.LocallyOrientable A) ∧
    (∀ (I : Finset κ) (x : X) (y : A.Regular I)
        (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
        (y' : A'.Regular (I.image r))
        (hf' : GA.Foot A'.transitions ∅ (I.image r) y'.val (A'.base (g x)))
        (_ : y'.val = h I y.val)
        (hb : y.val ∉ A.charts.bd I) (hb' : y'.val ∉ A'.charts.bd (I.image r))
        (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
        (_ : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
        (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
        (χ : C(A.Regular I, A'.Regular (I.image r)))
        (_ : ∀ z, (χ z).val = h I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
        (hE : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
        (hn : GA.regDim A I = GA.regDim A' (I.image r))
        (v : ↥((ResolutionPullback.pullbackOrientation g O).fiber x)) (ℓ : GA.ObsLine A.lab I ℤ),
      (e (I.image r) (g x) y' hf' (ResolutionPullback.pullbackFiber g O x v)) ((obsLineMap φ hφ hE).hom ℓ) =
        (interiorLineMap _ _ χ hχ hb hb' hn).hom (((ResolutionPullback.pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ)) ∧
    (∀ (I : Finset κ) (x : X) (y : A.Regular I)
        (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
        (y' : A'.Regular (I.image r))
        (hf' : GA.Foot A'.transitions ∅ (I.image r) y'.val (A'.base (g x)))
        (_ : y'.val = h I y.val)
        (hb : y.val ∈ A.charts.bd I) (hb' : y'.val ∈ A'.charts.bd (I.image r))
        (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
        (_ : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
        (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
        (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' (I.image r)))
        (_ : ∀ z, (χ z).val.val = h I z.val.val)
        (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular A I)}ᶜ
          {(⟨y', hb'⟩ : GA.BoundaryRegular A' (I.image r))}ᶜ)
        (hE : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
        (hn : GA.regDim A I = GA.regDim A' (I.image r))
        (v : ↥((ResolutionPullback.pullbackOrientation g O).fiber x)) (ℓ : GA.ObsLine A.lab I ℤ),
      (e (I.image r) (g x) y' hf' (ResolutionPullback.pullbackFiber g O x v)) ((obsLineMap φ hφ hE).hom ℓ) =
        (boundaryLineMap _ _ χ hb hb' hχ hn).hom (((ResolutionPullback.pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ))) ∧
  (∀ {X X' X'' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {d d' d'' : ℤ}
      (A : GA.Atlas X μ d) (A' : GA.Atlas X' κ d') (A'' : GA.Atlas X'' ι d'')
      (g₁ : X' ≃ₜ X'') (r₁ : κ ≃ ι)
      (h₁ : ∀ I : Finset κ, A'.charts.space I ≃ₜ A''.charts.space (I.image r₁))
      (hr₁ : IsRestriction A'.toPre A''.toPre r₁ (fun x y => y = g₁ x) h₁) (e₁ : d' = d'')
      (g₂ : X ≃ₜ X') (r₂ : μ ≃ κ)
      (h₂ : ∀ I : Finset μ, A.charts.space I ≃ₜ A'.charts.space (I.image r₂))
      (hr₂ : IsRestriction A.toPre A'.toPre r₂ (fun x y => y = g₂ x) h₂) (e₂ : d = d')
      (h₃ : ∀ I : Finset μ, A.charts.space I ≃ₜ A''.charts.space (I.image (r₂.trans r₁)))
      (hr₃ : IsRestriction A.toPre A''.toPre (r₂.trans r₁) (fun x y => y = (g₂.trans g₁) x) h₃),
    (∀ I y, HEq (h₃ I y) (h₁ _ (h₂ I y))) →
    ∀ (O : GA.OrientationSystem X'' ℤ) (e : GA.OrientationIdentification A'' ℤ O),
      HEq (ResolutionPullback.pullbackIdentification A A'' (g₂.trans g₁) (r₂.trans r₁) h₃ hr₃ (e₂.trans e₁) O e)
        (ResolutionPullback.pullbackIdentification A A' g₂ r₂ h₂ hr₂ e₂ (ResolutionPullback.pullbackOrientation g₁ O)
          (ResolutionPullback.pullbackIdentification A' A'' g₁ r₁ h₁ hr₁ e₁ O e))) ∧
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      {d : ℤ} (A : GA.Atlas X ι d)
      (h : ∀ I : Finset ι, A.charts.space I ≃ₜ A.charts.space (I.image (Equiv.refl ι)))
      (hr : IsRestriction A.toPre A.toPre (Equiv.refl ι)
        (fun x y => y = (Homeomorph.refl X) x) h),
    (∀ I y, HEq (h I y) y) →
    ∀ (O : GA.OrientationSystem X ℤ) (e : GA.OrientationIdentification A ℤ O),
      HEq (ResolutionPullback.pullbackIdentification A A (Homeomorph.refl X) (Equiv.refl ι) h hr rfl O e) e) :=
  @ResolutionPullback.torient_proved
