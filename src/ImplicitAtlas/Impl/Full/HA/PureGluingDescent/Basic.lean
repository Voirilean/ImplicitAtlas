import Mathlib
import ImplicitAtlas.Specs.Full.HA.PureGluingDescent
import ImplicitAtlas.Specs.Full.HA.Sheafification

/-!
# Elementary properties of the gluing pieces of Lemma A.8.2

Unfolding lemmas for `vanishingSubmodule`, `gluingPiece`, `gluingPieceMap`, `gluingPieceCounit` and
`gluingCounit` of `ImplicitAtlas.Specs.Full.HA.PureGluingDescent`, plus the stalk statement:
the compact-set stalk of `α(G_{IJ})` at `p` is the stalk of `G_{IJ}` at `p`, and the germ of a
section of `G_{IJ}` at a point `p ∉ U_I ∩ U_J` vanishes (so `(G_{IJ})_p` is trivial for `p` outside
`U_I ∩ U_J` once `U_I ∩ U_J` is open and `G` is a sheaf; this computation is left to the proof cards).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R] {X ι : Type} [TopologicalSpace X]

/-! ### Sections supported in a set -/

variable (G : OpenModule R X)

theorem vanishingSubmodule_mem {S : Set X} {O : Opens X} {s : G.obj O} :
    s ∈ vanishingSubmodule G S O ↔
      ∀ y ∈ O.1, y ∉ S → ∃ (V : Opens X) (_ : y ∈ V.1) (hV : V ≤ O), G.res O V hV s = 0 :=
  Iff.rfl

/-- A section supported in `S` has zero germ at every point of its domain of definition outside `S`. -/
theorem vanish_mem_openGerm {S : Set X} {O : Opens X} (p : X) (hp : p ∈ O) (hS : p ∉ S)
    {s : G.obj O} (hs : s ∈ vanishingSubmodule G S O) : openGerm G O p hp s = 0 := by
  obtain ⟨V, hpV, hV, hz⟩ := (vanishingSubmodule_mem G).1 hs p hp hS
  rw [← openGerm_res G hV p hpV s, hz]
  exact map_zero (openGerm G V p hpV).hom

/-! ### Gluing pieces -/

variable (G : OpenModule R X) (U : Finset ι → Set X)

theorem gluingPiece_obj (I J : Finset ι) (O : Opens X) :
    (gluingPiece G U I J).obj O = ModuleCat.of R (vanishingSubmodule G (U I ∩ U J) O) := rfl

theorem gluingPiece_apply (I J : Finset ι) {O V : Opens X} (h : V ≤ O)
    (s : ↥(vanishingSubmodule G (U I ∩ U J) O)) :
    ((gluingPiece G U I J).res O V h s : ↥(vanishingSubmodule G (U I ∩ U J) V)).1 =
      G.res O V h s.1 := rfl

theorem gluingPiece_res_eq_zero (I J : Finset ι) {O V : Opens X} (h : V ≤ O)
    (s : ↥(vanishingSubmodule G (U I ∩ U J) O)) (hz : G.res O V h s.1 = 0) :
    (gluingPiece G U I J).res O V h s = 0 := Subtype.ext hz

/-- The germ of a section of `G_{IJ}` at a point `p ∉ U_I ∩ U_J` vanishes. -/
theorem gluingPiece_openGerm_eq_zero (I J : Finset ι) {O : Opens X} (p : X) (hp : p ∈ O)
    (hpS : p ∉ U I ∩ U J) (s : ↥(vanishingSubmodule G (U I ∩ U J) O)) :
    openGerm (gluingPiece G U I J) O p hp s = 0 := by
  obtain ⟨V, hpV, hV, hz⟩ := (vanishingSubmodule_mem G).1 s.property p hp hpS
  rw [← openGerm_res (gluingPiece G U I J) hV p hpV s, gluingPiece_res_eq_zero G U I J hV s hz]
  exact map_zero (openGerm (gluingPiece G U I J) V p hpV).hom

/-- The compact-set stalk of `α(G_{IJ})` at `p` is the stalk of `G_{IJ}` at `p`. -/
theorem compactStalk_alphaToCompact_gluingPiece (I J : Finset ι) (p : X) :
    compactStalk (alphaToCompact (gluingPiece G U I J)) p = openStalk (gluingPiece G U I J) p :=
  alphaToCompact_singleton _ p

/-! ### Structure maps and counit -/

variable [DecidableEq ι]

theorem gluingPieceMap_apply {I J I' J' : Finset ι} (hU : gluingCover U) (h : I ⊆ I') (h' : I' ⊆ J')
    (h'' : J' ⊆ J) (O : Opens X) (s : ↥(vanishingSubmodule G (U I ∩ U J) O)) :
    ((gluingPieceMap G U hU h h' h'').app (Opposite.op O) s :
      ↥(vanishingSubmodule G (U I' ∩ U J') O)).1 = s.1 := rfl

theorem gluingPieceMap_id (hU : gluingCover U) {I J : Finset ι} (h : I ⊆ J) :
    gluingPieceMap G U hU (Finset.Subset.refl I) h (Finset.Subset.refl J) = 𝟙 _ := by
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact Subtype.ext rfl

theorem gluingPieceMap_comp (hU : gluingCover U) {I J I' J' I'' J'' : Finset ι}
    (h : I ⊆ I') (h' : I' ⊆ J') (h'' : J' ⊆ J) (l : I' ⊆ I'') (l' : I'' ⊆ J'') (l'' : J'' ⊆ J') :
    gluingPieceMap G U hU h h' h'' ≫ gluingPieceMap G U hU l l' l'' =
      gluingPieceMap G U hU (Finset.Subset.trans h l) l' (Finset.Subset.trans l'' h'') := by
  apply NatTrans.ext
  funext O
  rw [NatTrans.comp_app]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  rw [ModuleCat.comp_apply]
  exact Subtype.ext rfl

omit [DecidableEq ι] in
theorem gluingPieceCounit_apply (I : Finset ι) (O : Opens X)
    (s : ↥(vanishingSubmodule G (U I ∩ U I) O)) :
    (gluingPieceCounit G U I).app (Opposite.op O) s = (s.1 : ↥(G.obj O)) := rfl

theorem gluingCounit_eq (hU : gluingCover U) (I : Finset ι) :
    gluingCounit G U hU I = alphaToCompactMap (gluingPieceCounit G U I) := rfl

end ImplicitAtlas.Full.HA
end
