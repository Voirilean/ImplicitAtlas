import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Extend

/-!
Diagram comparison adapted from the private calculation in
AugmentedCoherence/Face/SStar/Main.lean, Pardon (7.3.7), (7.3.10).
-/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM.FaceShift

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

variable {R : Type} [CommRing R]

/-! ### Helper lemmas for `HA.castX`, `eqToHom`, and total-complex maps -/

private theorem castX_flagSumIn {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
    {a b : ℤ} (h : a = b) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue G σ).X (a + (p : ℤ))) :
    HA.castX (HA.totalDiagram G) h (HA.flagSumIn G p a (HA.flagIn G p (a + (p : ℤ)) σ y)) =
      HA.flagSumIn G p b (HA.flagIn G p (b + (p : ℤ)) σ
        (HA.castX (HA.flagValue G σ) (by rw [h]) y)) := by
  subst h
  rfl

private theorem castX_castX (C : HA.ComplexOf R) {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : C.X a) :
    HA.castX C h2 (HA.castX C h1 x) = HA.castX C (h1.trans h2) x := by
  subst h1 h2
  rfl

private theorem shiftMap_f_apply {C D : HA.ComplexOf R} (f : C ⟶ D) (k q : ℤ)
    (x : C.X (q - k)) :
    ((AugmentedFlow.shiftMap f k).f q).hom x = (f.f (q - k)).hom x := rfl

private theorem unshiftCast_f_apply (a b c : ℤ) (h : c = a + b) (C : HA.ComplexOf R) (q : ℤ)
    (x : C.X (q - a - b)) :
    ((unshiftCast a b c h C).f q).hom x =
      HA.castX C (show q - a - b = q - c by omega) x := rfl

private theorem totalMap_f_in {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (φ : HA.DiagramHom F G) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue F σ).X (q + (p : ℤ))) :
    ((HA.totalMap φ).f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) σ
        (((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom y)) := by
  change HA.flagSumMap φ q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]

private theorem reindexTotal_f_in {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
    [Fintype T] (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (q : ℤ) (p : ℕ)
    (σ : HA.BarFlag S p) (y : (HA.flagValue (comapDiagram φ hφ G) σ).X (q + (p : ℤ))) :
    ((reindexTotal φ hφ G).f q).hom
        (HA.flagSumIn (comapDiagram φ hφ G) p q
          (HA.flagIn (comapDiagram φ hφ G) p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) (pushFlag φ hφ σ) y) := by
  change reindexSum φ hφ G q _ = _
  rw [reindexSum_in, reindexColumn_in]

theorem totalShift_f_in {S : Type} [PartialOrder S] [Fintype S] (k : ℤ)
    (G : HA.Diagram R S) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue (shiftDiagram k G) σ).X (q + (p : ℤ))) :
    ((totalShift k G).f q).hom
        (HA.flagSumIn (shiftDiagram k G) p q (HA.flagIn (shiftDiagram k G) p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p (q - k) (HA.flagIn G p (q - k + (p : ℤ)) σ
        (HA.castX (HA.flagValue G σ) (show q + (p : ℤ) - k = q - k + (p : ℤ) by omega) y)) :=
  flagShift_in (shiftDiagram k G) G (-k)
    (fun a b h m m' _ => HA.castX (G.obj a b h) (show m - k = m' by omega))
    q (q - k) (by omega) p σ y

theorem totalUnshift_f_in {S : Type} [PartialOrder S] [Fintype S] (k : ℤ)
    (G : HA.Diagram R S) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue G σ).X (q - k + (p : ℤ))) :
    ((totalUnshift k G).f q).hom
        (HA.flagSumIn G p (q - k) (HA.flagIn G p (q - k + (p : ℤ)) σ y)) =
      HA.flagSumIn (shiftDiagram k G) p q (HA.flagIn (shiftDiagram k G) p (q + (p : ℤ)) σ
        (HA.castX (HA.flagValue G σ) (show q - k + (p : ℤ) = q + (p : ℤ) - k by omega) y)) :=
  flagShift_in G (shiftDiagram k G) k
    (fun a b h m m' _ => HA.castX (G.obj a b h) (show m = m' - k by omega))
    (q - k) q (by omega) p σ y

private theorem unshiftCast_f_in {S : Type} [PartialOrder S] [Fintype S]
    (a b c : ℤ) (h : c = a + b) (G : HA.Diagram R S) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue G σ).X (q - a - b + (p : ℤ))) :
    ((unshiftCast a b c h (HA.totalDiagram G)).f q).hom
        (HA.flagSumIn G p (q - a - b) (HA.flagIn G p (q - a - b + (p : ℤ)) σ y)) =
      HA.flagSumIn G p (q - c) (HA.flagIn G p (q - c + (p : ℤ)) σ
        (HA.castX (HA.flagValue G σ) (show q - a - b + (p : ℤ) = q - c + (p : ℤ) by omega) y)) := by
  exact castX_flagSumIn G (show q - a - b = q - c by omega) p σ y

/-! ### Abstract total-complex compatibility -/

theorem comparison
    {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : S → T) (hφ : StrictMono φ) (a b c : ℤ) (habc : c = a + b)
    (F G : HA.Diagram R S) (F' B' G' : HA.Diagram R T)
    (pX : HA.DiagramHom (shiftDiagram a F) G)
    (pT : HA.DiagramHom (shiftDiagram c F') G')
    (oF : HA.DiagramHom G (comapDiagram φ hφ G'))
    (fH : HA.DiagramHom F (comapDiagram φ hφ (shiftDiagram b B')))
    (bA : HA.DiagramHom B' F')
    (hterm : ∀ (s u : S) (h : s ≤ u),
      AugmentedFlow.shiftMap
          (fH.app s u h ≫ AugmentedFlow.shiftMap (bA.app (φ s) (φ u) (hφ.monotone h)) b) a ≫
        unshiftCast a b c habc (F'.obj (φ s) (φ u) (hφ.monotone h)) ≫
        pT.app (φ s) (φ u) (hφ.monotone h) =
      pX.app s u h ≫ oF.app s u h) :
    (totalUnshift a F ≫ HA.totalMap pX) ≫ (HA.totalMap oF ≫ reindexTotal φ hφ G') =
      AugmentedFlow.shiftMap
          (HA.totalMap fH ≫ reindexTotal φ hφ (shiftDiagram b B') ≫
            totalShift b B' ≫ AugmentedFlow.shiftMap (HA.totalMap bA) b) a ≫
        unshiftCast a b c habc (HA.totalDiagram F') ≫
        (totalUnshift c F' ≫ HA.totalMap pT) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext F (q - a) _ _ fun p σ y => ?_
  let τ : HA.BarFlag T p := pushFlag φ hφ σ
  have hσ : σ 0 ≤ σ (Fin.last p) := σ.monotone (Fin.zero_le _)
  have hτ : τ 0 ≤ τ (Fin.last p) := hφ.monotone hσ
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [totalUnshift_f_in a F q p σ y, totalMap_f_in pX q p σ, totalMap_f_in oF q p σ,
    reindexTotal_f_in φ hφ G' q p σ]
  erw [shiftMap_f_apply]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [shiftMap_f_apply, totalMap_f_in fH (q - a) p σ y,
    reindexTotal_f_in φ hφ (shiftDiagram b B') (q - a) p σ,
    totalShift_f_in b B' (q - a) p τ, totalMap_f_in bA (q - a - b) p τ,
    unshiftCast_f_in a b c habc F' q p τ, totalUnshift_f_in c F' q p τ,
    totalMap_f_in pT q p τ]
  refine congrArg (fun z => HA.flagSumIn G' p q (HA.flagIn G' p (q + (p : ℤ)) τ z)) ?_
  have hterm_q := congrArg (fun ψ => (ψ.f (q + (p : ℤ))).hom
    (HA.castX (F.obj (σ 0) (σ (Fin.last p)) hσ)
      (show q - a + (p : ℤ) = q + (p : ℤ) - a by omega) y))
    (hterm (σ 0) (σ (Fin.last p)) hσ).symm
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hterm_q
  erw [shiftMap_f_apply, unshiftCast_f_apply] at hterm_q
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hterm_q
  erw [shiftMap_f_apply] at hterm_q
  refine hterm_q.trans ?_
  rw [castX_castX]
  refine congrArg ((pT.app (φ (σ 0)) (φ (σ (Fin.last p))) hτ).f (q + (p : ℤ))).hom ?_
  have hcast : ∀ {C D E : HA.ComplexOf R} (f : C ⟶ shiftCx b D) (g : D ⟶ E)
      {m m' n : ℤ} (hm : m = m') (hn : m - b = n)
      (hk : m' - b = q + (p : ℤ) - c) (hk' : n = q + (p : ℤ) - c)
      (z : C.X m),
      HA.castX E hk ((g.f (m' - b)).hom ((f.f m').hom (HA.castX C hm z))) =
        HA.castX E hk' ((g.f n).hom (HA.castX D hn ((f.f m).hom z))) := by
    intro C D E f g m m' n hm hn hk hk' z
    subst hm hn
    rfl
  exact hcast (fH.app (σ 0) (σ (Fin.last p)) hσ) (bA.app (φ (σ 0)) (φ (σ (Fin.last p))) hτ)
    (show q - a + (p : ℤ) = q + (p : ℤ) - a by omega)
    (show q - a + (p : ℤ) - b = q - a - b + (p : ℤ) by omega)
    (show q + (p : ℤ) - a - b = q + (p : ℤ) - c by omega)
    (show q - a - b + (p : ℤ) = q + (p : ℤ) - c by omega)
    y


end ImplicitAtlas.Full.FA.AugmentedCoherence.FM.FaceShift
end
