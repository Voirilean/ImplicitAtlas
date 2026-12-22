import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Slice.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Expand a componentwise map into a prefix of equality transports and
one final arrow, with the source already reassociated. -/
private theorem map_last {n : ℕ} {A B : Fin (n+1) → C}
    (f : ∀ i, A i ⟶ B i) (D : Fin n → C) (U : C) (g : U ⟶ B (Fin.last n))
    (d : (fun i : Fin n => A i.castSucc) = D) (u : A (Fin.last n) = U)
    (h : ∀ i : Fin n, A i.castSucc = B i.castSucc)
    (hf : ∀ i : Fin n, f i.castSucc = eqToHom (h i))
    (hg : HEq (f (Fin.last n)) g)
    (e : tensorFam n D ⊗ U = tensorFam (n+1) A) :
    ∃ e' : tensorFam n D = tensorFam n (fun j => B j.castSucc),
      eqToHom e ≫ tensorFamMap (n+1) f = eqToHom e' ⊗ g := by
  subst D U
  have ef := funext hf
  have eg := eq_of_heq hg
  refine ⟨congrArg (tensorFam n) (funext h), ?_⟩
  rw [tensorFamMap, ef, tensorFamMap_eqToHom, eg]
  exact Category.id_comp _

omit [MonoidalCategory C] in
private theorem transport_heq {A B D : C} (e : A = D) (f : B = D) :
    HEq (eqToHom e) (eqToHom f) := by
  subst A B
  rfl

/-- At the right end of Pardon (7.1.6), reassociation exposes exactly
the two entries of (7.1.1), also when the prefix is the tensor unit. -/
theorem contract_last (W : FModule C P) {n : ℕ}
    {X : Fin (n+2) → FlowTriple P} {Y : Fin (n+1) → FlowTriple P}
    (p : Slice X Y (Fin.last n)) :
    ∃ e : tensorFam n (fun j => W.obj (X j.castSucc.castSucc)) =
          tensorFam n (fun j => W.obj (Y j.castSucc)),
      p.contract W =
        (α_ (tensorFam n (fun j => W.obj (X j.castSucc.castSucc)))
          (W.obj (X (Fin.last n).castSucc)) (W.obj (X (Fin.last n).succ))).hom ≫
          (eqToHom e ⊗ W.toFModuleData.prodMap p.datum) :=
by
  let A := fun j => W.obj (X j)
  have h : ∀ i : Fin n, pairFam A (Fin.last n) i.castSucc = W.obj (Y i.castSucc) := by
    intro i
    exact (if_pos (Fin.castSucc_lt_last i)).trans
      (congrArg W.obj (p.before _ (Fin.castSucc_lt_last i)).symm)
  have hf : ∀ i : Fin n, p.entry W i.castSucc = eqToHom (h i) := by
    intro i
    have hd : (inferInstance : Decidable (i.castSucc < Fin.last n)) =
        isTrue (Fin.castSucc_lt_last i) := Subsingleton.elim _ _
    simp [Slice.entry, pairFam, hd, A, h]
    exact eq_of_heq ((cast_heq _ _).trans (transport_heq _ _))
  have hg : HEq (p.entry W (Fin.last n)) (W.toFModuleData.prodMap p.datum) := by
    have hd : (inferInstance : Decidable (Fin.last n < Fin.last n)) =
        isFalse (lt_irrefl _) := Subsingleton.elim _ _
    have he : (inferInstance : Decidable (Fin.last n = Fin.last n)) =
        isTrue rfl := Subsingleton.elim _ _
    simp [Slice.entry, pairFam, hd, he]
  obtain ⟨e, he⟩ := map_last (A := pairFam A (Fin.last n)) (B := fun i => W.obj (Y i))
    (p.entry W) (fun i => A i.castSucc.castSucc)
    (A (Fin.last n).castSucc ⊗ A (Fin.last n).succ)
    (W.toFModuleData.prodMap p.datum)
    (funext fun i => if_pos (Fin.castSucc_lt_last i))
    (by simp [pairFam]) h hf hg (pairFam_last n A).symm
  refine ⟨e, ?_⟩
  rw [Slice.contract, tensorPair, Fin.lastCases_last, Category.assoc]
  exact congrArg (fun f => (α_ _ _ _).hom ≫ f) he

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
