import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.MVOpen.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Column.Proof

/-!
# Pardon, Lemma A.6.3(ii) · Mayer–Vietoris for relative chains of closed supports

The diagram (A.6.4) of arXiv:1309.2370v6 has three rows, the three-column squares of
`C_•(U ∩ V), C_•(U), C_•(V), C_•(U ∪ V)`, of four copies of `C_•(X)`, and of the relative chains
`C_•(X, X ∖ ·)`, where `U = X ∖ A` and `V = X ∖ B`.  Its columns are the degreewise short exact
sequences `0 → C_•(W) → C_•(X) → C_•(X, W) → 0`, so the total complexes of the three rows form a
degreewise short exact sequence.  The first row is acyclic by Mayer–Vietoris
(`open_mv_acyclic`), the second one because its maps are identities, hence so is the third.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ImplicitAtlas.Full.HA

namespace ChainMV

open OpenMV RelColumnAux

variable (R : Type) [CommRing R] (m : ℤ) {X : Type} [TopologicalSpace X]

theorem regMap_comp_apply {Y Z T : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] (f : C(Y, Z)) (g : C(Z, T)) (n : ℤ) (x : (regChain R m Y).X n) :
    (regMap R m g).f n ((regMap R m f).f n x) = (regMap R m (g.comp f)).f n x := by
  have h : regMap R m f ≫ regMap R m g = regMap R m (g.comp f) := by
    unfold regMap
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact congrArg (fun φ : regChain R m Y ⟶ regChain R m T => φ.f n x) h

/-- The inclusion of a subspace. -/
def valMap (W : Set X) : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-! ## The three rows -/

/-- A row of chains of subspaces, with the four subspaces given independently. -/
def rowSquare (U V W T : Set X) (hWU : W ⊆ U) (hWV : W ⊆ V) (hUT : U ⊆ T) (hVT : V ⊆ T) :
    CSquare R where
  P := regChain R m ↥W
  Q := regChain R m ↥U
  Q' := regChain R m ↥V
  S := regChain R m ↥T
  α := regMap R m (openIncl hWU)
  β := regMap R m (openIncl hWV)
  γ := regMap R m (openIncl hUT)
  δ := regMap R m (openIncl hVT)
  comm n x := by
    rw [regMap_comp_apply, regMap_comp_apply]
    rfl

theorem rowSquare_acyclic {U V W T : Set X} (hWU : W ⊆ U) (hWV : W ⊆ V) (hUT : U ⊆ T)
    (hVT : V ⊆ T) (hU : IsOpen U) (hV : IsOpen V) (hW : W = U ∩ V) (hT : T = U ∪ V) :
    Acyclic (rowSquare R m U V W T hWU hWV hUT hVT).tot := by
  subst hW hT
  exact open_mv_acyclic R m X U V hU hV

/-- The middle row: four copies of the chains of `X`, with identity maps. -/
def midSquare (X : Type) [TopologicalSpace X] : CSquare R where
  P := regChain R m X
  Q := regChain R m X
  Q' := regChain R m X
  S := regChain R m X
  α := 𝟙 _
  β := 𝟙 _
  γ := 𝟙 _
  δ := 𝟙 _
  comm _ _ := rfl

theorem midSquare_acyclic (X : Type) [TopologicalSpace X] : Acyclic (midSquare R m X).tot := by
  refine tot_acyclic_of_exact R _ (fun _ _ h => h) (fun _ a _ h => ⟨a, rfl, h⟩) ?_
  intro k z _ _ _
  refine ⟨z, 0, 0, ?_⟩
  show z = z - (midSquare R m X).δ.f (k+1) 0 + (midSquare R m X).S.d k (k+1) 0
  rw [map_zero, map_zero, sub_zero, add_zero]

/-- The third row: the relative chains of `A ∪ B`, `A`, `B` and `A ∩ B`. -/
def relSquare (A B : Set X) : CSquare R where
  P := (supportSet R m X).obj (A ∪ B)
  Q := (supportSet R m X).obj A
  Q' := (supportSet R m X).obj B
  S := (supportSet R m X).obj (A ∩ B)
  α := (supportSet R m X).res (A ∪ B) A (fun _ hx => Or.inl hx)
  β := (supportSet R m X).res (A ∪ B) B (fun _ hx => Or.inr hx)
  γ := (supportSet R m X).res A (A ∩ B) (fun _ hx => hx.1)
  δ := (supportSet R m X).res B (A ∩ B) (fun _ hx => hx.2)
  comm n x := by
    have h : (supportSet R m X).res (A ∪ B) A (fun _ hx => Or.inl hx) ≫
          (supportSet R m X).res A (A ∩ B) (fun _ hx => hx.1) =
        (supportSet R m X).res (A ∪ B) B (fun _ hx => Or.inr hx) ≫
          (supportSet R m X).res B (A ∩ B) (fun _ hx => hx.2) := by
      rw [(supportSet R m X).res_comp, (supportSet R m X).res_comp]
    exact congrArg (fun φ : (supportSet R m X).obj (A ∪ B) ⟶
      (supportSet R m X).obj (A ∩ B) => φ.f n x) h

/-! ## The columns -/

theorem column_degExact (W : Set X) :
    DegExact (regMap R m (valMap W)) ((regradeFunctor R m).map (singularPairProj R W)) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · exact Function.LeftInverse.injective (g := relColumnRetract R m X W q)
      (relColumnRetract_comp R m X W q)
  · intro y
    refine ⟨fun h => relColumnProjKer R m X W q y h, ?_⟩
    rintro ⟨x, rfl⟩
    exact hom_comp_eq_zero (relColumnSquare_comp R m X W) q x
  · exact relColumnProjSurj R m X W q

theorem proj_res {S T : Set X} (h : T ⊆ S) :
    (regradeFunctor R m).map (singularPairProj R Sᶜ) ≫ (supportSet R m X).res S T h =
      (regradeFunctor R m).map (singularPairProj R Tᶜ) := by
  show (regradeFunctor R m).map (singularPairProj R Sᶜ) ≫
    (regradeFunctor R m).map (pairMap R Sᶜ Tᶜ (ContinuousMap.id X)
      (fun x hx hxT => hx (h hxT))) = _
  have e : (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X) (ContinuousMap.id X) =
      𝟙 _ := (singularFunctor R).map_id (TopCat.of X)
  rw [← Functor.map_comp, pairMap_proj, e, Category.id_comp]

/-- The first row of (A.6.4) for `U = X ∖ A` and `V = X ∖ B`. -/
def topSquare (A B : Set X) : CSquare R :=
  rowSquare R m Aᶜ Bᶜ (A ∪ B)ᶜ (A ∩ B)ᶜ
    (Set.compl_subset_compl.2 Set.subset_union_left)
    (Set.compl_subset_compl.2 Set.subset_union_right)
    (Set.compl_subset_compl.2 Set.inter_subset_left)
    (Set.compl_subset_compl.2 Set.inter_subset_right)

/-- The column inclusions, from the first row to the second. -/
def inclHom (A B : Set X) : CSquare.Hom (topSquare R m A B) (midSquare R m X) where
  φP := regMap R m (valMap (A ∪ B)ᶜ)
  φQ := regMap R m (valMap Aᶜ)
  φQ' := regMap R m (valMap Bᶜ)
  φS := regMap R m (valMap (A ∩ B)ᶜ)
  α n x := Eq.symm (regMap_comp_apply R m _ (valMap Aᶜ) n x)
  β n x := Eq.symm (regMap_comp_apply R m _ (valMap Bᶜ) n x)
  γ n x := Eq.symm (regMap_comp_apply R m _ (valMap (A ∩ B)ᶜ) n x)
  δ n x := Eq.symm (regMap_comp_apply R m _ (valMap (A ∩ B)ᶜ) n x)

/-- The column projections, from the second row to the third. -/
def projHom (A B : Set X) : CSquare.Hom (midSquare R m X) (relSquare R m A B) where
  φP := (regradeFunctor R m).map (singularPairProj R (A ∪ B)ᶜ)
  φQ := (regradeFunctor R m).map (singularPairProj R Aᶜ)
  φQ' := (regradeFunctor R m).map (singularPairProj R Bᶜ)
  φS := (regradeFunctor R m).map (singularPairProj R (A ∩ B)ᶜ)
  α n x := congrArg (fun φ : regChain R m X ⟶ (supportSet R m X).obj A => φ.f n x)
    (proj_res R m (S := A ∪ B) (T := A) (fun _ hx => Or.inl hx))
  β n x := congrArg (fun φ : regChain R m X ⟶ (supportSet R m X).obj B => φ.f n x)
    (proj_res R m (S := A ∪ B) (T := B) (fun _ hx => Or.inr hx))
  γ n x := congrArg (fun φ : regChain R m X ⟶ (supportSet R m X).obj (A ∩ B) => φ.f n x)
    (proj_res R m (S := A) (T := A ∩ B) (fun _ hx => hx.1))
  δ n x := congrArg (fun φ : regChain R m X ⟶ (supportSet R m X).obj (A ∩ B) => φ.f n x)
    (proj_res R m (S := B) (T := A ∩ B) (fun _ hx => hx.2))

/-- The third row is acyclic. -/
theorem relSquare_acyclic {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    Acyclic (relSquare R m A B).tot := by
  have h1 : Acyclic (topSquare R m A B).tot :=
    rowSquare_acyclic R m _ _ _ _ hA.isOpen_compl hB.isOpen_compl (Set.compl_union A B)
      (Set.compl_inter A B)
  have h2 := midSquare_acyclic R m X
  have h := CSquare.Hom.totMap_degExact (inclHom R m A B) (projHom R m A B)
    (column_degExact R m _) (column_degExact R m _) (column_degExact R m _)
    (column_degExact R m _)
  exact (CSystem.const_acyclic_iff _).1 (CSystem.acyclic_quotient (CSystem.const_shortExact h)
    ((CSystem.const_acyclic_iff _).2 h1) ((CSystem.const_acyclic_iff _).2 h2))

end ChainMV

/-- **Pardon, Lemma A.6.3(ii).** Mayer–Vietoris for the chains supported near closed sets,
with coefficients in an arbitrary commutative ring. -/
theorem chain_closed_mv (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    SupportClosedMayerVietoris R m X := by
  intro A B hA hB n
  exact (ChainMV.relSquare R m A B).mvAt_iff_acyclic.2 (ChainMV.relSquare_acyclic R m hA hB) n

end ImplicitAtlas.Full.HA

end
