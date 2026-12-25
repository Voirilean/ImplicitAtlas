import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# Closure of the homotopy sheaf conditions under finite filtrations (Pardon A.2.11)

For a finite filtration of a complex of `K`-presheaves by sectionwise short exact sequences:

* if every graded piece is a homotopy `K`-sheaf, so is the total object;
* the two conditions which do not involve Mayer–Vietoris, namely vanishing on the empty set and
  continuity, are closed independently, together with a uniform lower vanishing bound.
-/

noncomputable section
open CategoryTheory Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech

namespace ImplicitAtlas.Full.HA.PureTotalClosed

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A sectionwise short exact sequence gives a short exact sequence of complexes on each
compactum. -/
theorem shortExact_app {A B C : KComplex R X} (u : KArrow A B) (v : KArrow B C)
    (h : kShortExact u v) (K : KSet X) :
    ∃ w : u.app K ≫ v.app K = 0, (ShortComplex.mk (u.app K) (v.app K) w).ShortExact := by
  have w : u.app K ≫ v.app K = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((h K i).2.1 _).mpr ⟨x, rfl⟩
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_⟩
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ((h K i).2.1 x).mp hx
      mono_f := (ModuleCat.mono_iff_injective _).mpr (h K i).1
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (h K i).2.2 }

/-- A uniform lower vanishing bound for the graded pieces gives one for the total object. -/
theorem lower_of_filtration {F : KComplex R X} {n : ℕ} (P : KFiltration F n)
    (h : ∀ j, ∃ N : ℤ, ∀ (K : KSet X) (i : ℤ), i < N →
      Subsingleton ((((P.graded j).obj K).homology i) : Type)) :
    ∃ N : ℤ, ∀ (K : KSet X) (i : ℤ), i < N →
      Subsingleton (((F.obj K).homology i) : Type) := by
  have key : ∀ k : Fin (n+1), ∃ N : ℤ, ∀ (K : KSet X) (i : ℤ), i < N →
      IsZero (((P.stage k).obj K).homology i) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨0, fun K i _ => ShortComplex.isZero_homology_of_isZero_X₂ _ ?_⟩
      have := P.start K i
      exact ModuleCat.isZero_of_subsingleton (((P.stage 0).obj K).X i)
    | succ j ih =>
      obtain ⟨N₁, h₁⟩ := ih
      obtain ⟨N₃, h₃⟩ := h j
      refine ⟨min N₁ N₃, fun K i hi => ?_⟩
      obtain ⟨w, hS⟩ := shortExact_app (P.inc j) (P.proj j) (P.exactStep j) K
      have z₃ : IsZero (((P.graded j).obj K).homology i) := by
        have := h₃ K i (lt_of_lt_of_le hi (min_le_right _ _))
        exact ModuleCat.isZero_of_subsingleton _
      exact (hS.homology_exact₂ i).isZero_X₂
        ((h₁ K i (lt_of_lt_of_le hi (min_le_left _ _))).eq_of_src _ _) (z₃.eq_of_tgt _ _)
  obtain ⟨N, hN⟩ := key (Fin.last n)
  rw [P.finish] at hN
  refine ⟨N, fun K i hi => ?_⟩
  have e : 𝟙 ((F.obj K).homology i) = 0 := (hN K i hi).eq_of_src _ _
  have z : ∀ a : ((F.obj K).homology i), a = 0 := fun a =>
    congrArg (fun f : (F.obj K).homology i ⟶ (F.obj K).homology i => f a) e
  exact ⟨fun a b => (z a).trans (z b).symm⟩

end ImplicitAtlas.Full.HA.PureTotalClosed

namespace ImplicitAtlas.Full.XP

/-- Pardon A.2.11: finite filtrations preserve the homotopy `K`-sheaf conditions, and
separately the conditions of emptiness, continuity and uniform lower vanishing. -/
theorem pureTotalClosed :
 ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (F : KComplex R X) (n : ℕ) (P : KFiltration F n),
      ((∀ j, homK (P.graded j)) → homK F) ∧
      ((∀ j, emptyDescent (P.graded j) ∧ compactContinuity (P.graded j) ∧
        lowerVanishing (P.graded j)) →
        emptyDescent F ∧ compactContinuity F ∧ lowerVanishing F) := by
  intro R X _ _ _ _ F n P
  refine ⟨(mv_proved (R := R) (X := X)).2.2 P, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [ImplicitAtlas.Full.HA.emptyDescent_iff]
    exact ImplicitAtlas.Full.HA.emptyTest.of_filtration P fun j =>
      (ImplicitAtlas.Full.HA.emptyDescent_iff _).mp (h j).1
  · rw [ImplicitAtlas.Full.HA.compactContinuity_iff]
    intro K
    exact (ImplicitAtlas.Full.HA.contTest K).of_filtration P fun j =>
      (ImplicitAtlas.Full.HA.compactContinuity_iff _).mp (h j).2.1 K
  · exact ImplicitAtlas.Full.HA.PureTotalClosed.lower_of_filtration P fun j => (h j).2.2

end ImplicitAtlas.Full.XP
