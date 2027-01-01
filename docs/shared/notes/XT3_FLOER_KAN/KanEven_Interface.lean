import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

/-!
# Interface for the lifting property of the resolution `Z̃• → Z•` (Prop. 7.5.5)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370),
Definition 7.5.3, Remark 7.5.4 and Proposition 7.5.5.  Only the objects shared by the cards
proving Proposition 7.5.5 are fixed here: face restriction on the chain layer of resolution
data, and the projection `π : Z̃• → Z•`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- Face restriction on the chain layer (Definition 7.5.3 (i)–(iv)) of resolution data
(Pardon, Remark 7.5.4). -/
structure ResolutionChainFaceData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] where
  /-- Restriction of chain data on `Δ^m` along a face `f : Δ^k → Δ^m`. -/
  face : ∀ {k m : ℕ} (_ : ResolutionChainData E A ω m R)
    (f : Fin (k + 1) → Fin (m + 1)), StrictMono f → ResolutionChainData E A ω k R
  /-- The underlying map to `Z•` is restricted along `f`. -/
  toSemiMap_face : ∀ {k m : ℕ} (ρ : ResolutionChainData E A ω m R)
    (f : Fin (k + 1) → Fin (m + 1)) (hf : StrictMono f) {j : ℕ}
    (τ : (SemiBase.stdSimplex k).cell j),
    (face ρ f hf).toSemiMap.app j τ = ρ.toSemiMap.app j ⟨f ∘ τ.1, hf.comp τ.2⟩
  /-- Functoriality on identity. -/
  face_id : ∀ {m : ℕ} (ρ : ResolutionChainData E A ω m R), face ρ id strictMono_id = ρ
  /-- Functoriality on composition. -/
  face_comp : ∀ {k j m : ℕ} (ρ : ResolutionChainData E A ω m R)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (f : Fin (k + 1) → Fin (j + 1)) (hf : StrictMono f),
    face (face ρ g hg) f hf = face ρ (g ∘ f) (hg.comp hf)

/-- The projection `π : Z̃• → Z•`, sending resolution data on `Δⁿ` to the image of the top
simplex (Pardon §7.5). -/
def resolutionProj {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]
    (F : ResolutionFaceData E A ω R) : SemiMap (resolutionSemiBase F) Z where
  app n ρ := ρ.toSemiMap.app n (topStdSimplex n)
  comm {n m} ρ f hf := by
    show (F.face ρ f hf).toSemiMap.app n (topStdSimplex n) =
      Z.face (ρ.toSemiMap.app m (topStdSimplex m)) f hf
    rw [F.toSemiMap_face]
    exact ρ.toSemiMap.comm (topStdSimplex m) f hf

end ImplicitAtlas.Full.FA

end
