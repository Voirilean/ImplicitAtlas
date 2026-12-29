import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdCompInst

/-!
Reusable form of the diagram comparison in AugmentedCoherence/Prod/SStar/Main.lean.
Its proof is private there. We retain the general shuffle calculation here, using
the identity as the three vertical maps to normalize the two consecutive shifts.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM.ProductShift

open ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

section GenericHelpers

variable {R : Type} [CommRing R]

private theorem castX_refl
    {C : HA.ComplexOf R} {k : ℤ} (z : C.X k) :
    HA.castX C rfl z = z := rfl

private theorem castX_castX
    {C : HA.ComplexOf R} {k₁ k₂ k₃ : ℤ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (h₃ : k₁ = k₃)
    (z : C.X k₁) :
    HA.castX C h₂ (HA.castX C h₁ z) = HA.castX C h₃ z := by
  subst h₁; subst h₂; rfl

private theorem tensorCx_hom_ext
    {C₁ C₂ D : HA.ComplexOf R} {f g : HA.tensorCx C₁ C₂ ⟶ D}
    (h : ∀ (n i j : ℤ) (hij : i + j = n) (x : C₁.X i) (y : C₂.X j),
      (f.f n).hom (HA.tensorIn C₁ C₂ n i j hij (x ⊗ₜ[R] y)) =
        (g.f n).hom (HA.tensorIn C₁ C₂ n i j hij (x ⊗ₜ[R] y))) :
    f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  refine TensorProduct.ext' fun x y => ?_
  exact h n i j hij x y

private theorem totalUnshift_f_apply
    {S : Type} [PartialOrder S] [Fintype S] (k : ℤ) (G : HA.Diagram R S) (q : ℤ)
    (z : (shiftCx k (HA.totalDiagram G)).X q) :
    ((totalUnshift k G).f q).hom z =
      flagShift G (shiftDiagram k G) k
        (fun a b h m m' _ => HA.castX (G.obj a b h) (by omega)) (q - k) q (by omega) z := rfl

private theorem totalShift_f_apply
    {S : Type} [PartialOrder S] [Fintype S] (k : ℤ) (G : HA.Diagram R S) (q : ℤ)
    (z : (HA.totalDiagram (shiftDiagram k G)).X q) :
    ((totalShift k G).f q).hom z =
      flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' _ => HA.castX (G.obj a b h) (by omega)) q (q - k) (by omega) z := rfl

private theorem totalMap_f_apply
    {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (φ : HA.DiagramHom F G) (q : ℤ) (z : (HA.totalDiagram F).X q) :
    ((HA.totalMap φ).f q).hom z = HA.flagSumMap φ q z := rfl

private theorem ezArrow_f_apply
    {S₁ S₂ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
    {F₁ : HA.Diagram R S₁} {F₂ : HA.Diagram R S₂} (hez : HA.EZCommutes F₁ F₂) (q : ℤ)
    (z : (HA.tensorCx (HA.totalDiagram F₁) (HA.totalDiagram F₂)).X q) :
    ((HA.ezArrow hez).f q).hom z = HA.ezMap F₁ F₂ q z := rfl

private theorem reindexTotal_f_apply
    {S₁ S₂ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
    (f : S₁ → S₂) (hf : StrictMono f) (G : HA.Diagram R S₂) (q : ℤ)
    (z : (HA.totalDiagram (comapDiagram f hf G)).X q) :
    ((reindexTotal f hf G).f q).hom z = reindexSum f hf G q z := rfl

private theorem shiftTensor_f_apply
    (a b : ℤ) (C D : HA.ComplexOf R) (n : ℤ)
    (z : (HA.tensorCx (shiftCx a C) (shiftCx b D)).X n) :
    ((shiftTensor a b C D).f n).hom z = shiftTensorAux a b C D n z := rfl

private theorem shiftMap_f_apply
    {C D : HA.ComplexOf R} (f : C ⟶ D) (c n : ℤ) (z : (shiftCx c C).X n) :
    ((shiftMap f c).f n).hom z = (f.f (n - c)).hom z := rfl

private theorem unshiftCast_f_apply
    (a b c : ℤ) (h : c = a + b) (C : HA.ComplexOf R) (n : ℤ)
    (z : (shiftCx a (shiftCx b C)).X n) :
    ((unshiftCast a b c h C).f n).hom z =
      (C.XIsoOfEq (show n - a - b = n - c by omega)).hom.hom z := rfl

private theorem tensorMap_f_in
    {C₁ C₂ D₁ D₂ : HA.ComplexOf R} (f : C₁ ⟶ D₁) (g : C₂ ⟶ D₂)
    (n i j : ℤ) (hij : i + j = n) (x : C₁.X i) (y : C₂.X j) :
    ((HA.tensorMap f g).f n).hom (HA.tensorIn C₁ C₂ n i j hij (x ⊗ₜ[R] y)) =
      HA.tensorIn D₁ D₂ n i j hij (((f.f i).hom x) ⊗ₜ[R] ((g.f j).hom y)) := by
  unfold HA.tensorMap HA.tensorMapAux HA.tensorIn
  erw [DirectSum.toModule_lof]
  rfl

private theorem sStarProd_of_diagrams
    {S₁ S₂ S₃ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
    [PartialOrder S₃] [Fintype S₃]
    (f : S₁ × S₂ → S₃) (hf : StrictMono f)
    (v₁ v₂ v₃ : ℤ) (hv : -v₃ = (-v₁ + -v₂) + -1)
    (F₁ : HA.Diagram R S₁) (F₂ : HA.Diagram R S₂) (F₃ B₃ : HA.Diagram R S₃)
    (G₁ : HA.Diagram R S₁) (G₂ : HA.Diagram R S₂) (G₃ : HA.Diagram R S₃)
    (φ₁ : HA.DiagramHom (shiftDiagram (-v₁) F₁) G₁)
    (φ₂ : HA.DiagramHom (shiftDiagram (-v₂) F₂) G₂)
    (φ₃ : HA.DiagramHom (shiftDiagram (-v₃) F₃) G₃)
    (ψObs : HA.DiagramHom (G₁.tensor G₂) (comapDiagram f hf G₃))
    (ψProd : HA.DiagramHom (F₁.tensor F₂) (comapDiagram f hf (shiftDiagram (-1) B₃)))
    (ψBd : HA.DiagramHom B₃ F₃)
    (hezF : HA.EZCommutes F₁ F₂) (hezG : HA.EZCommutes G₁ G₂)
    (hgen : ∀ (s u : S₁) (s' u' : S₂) (hs : s ≤ u) (hs' : s' ≤ u')
      (n i j : ℤ) (hij : i + j = n) (p q : ℕ)
      (x : (F₁.obj s u hs).X (i - -v₁ + (p : ℤ)))
      (y : (F₂.obj s' u' hs').X (j - -v₂ + (q : ℤ))),
      HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) •
        ((ψObs.app (s, s') (u, u') ⟨hs, hs'⟩).f (n + ((p + q : ℕ) : ℤ))).hom
          (HA.tensorIn (G₁.obj s u hs) (G₂.obj s' u' hs') (n + ((p + q : ℕ) : ℤ))
            (i + (p : ℤ)) (j + (q : ℤ)) (by push_cast; omega)
            (((φ₁.app s u hs).f (i + (p : ℤ))).hom
                (HA.castX (F₁.obj s u hs) (by omega) x) ⊗ₜ[R]
              ((φ₂.app s' u' hs').f (j + (q : ℤ))).hom
                (HA.castX (F₂.obj s' u' hs') (by omega) y))) =
      HA.shiftSign R ((-v₁) * (j - -v₂)) •
        HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ)) •
          ((φ₃.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)).f (n + ((p + q : ℕ) : ℤ))).hom
            (HA.castX (F₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩))
              (show n - (-v₁ + -v₂) - (-1) + ((p + q : ℕ) : ℤ) =
                n + ((p + q : ℕ) : ℤ) - -v₃ by omega)
              (((ψBd.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)).f
                  (n - (-v₁ + -v₂) - (-1) + ((p + q : ℕ) : ℤ))).hom
                (HA.castX (B₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩))
                  (show n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ) - (-1) =
                    n - (-v₁ + -v₂) - (-1) + ((p + q : ℕ) : ℤ) by omega)
                  (((ψProd.app (s, s') (u, u') ⟨hs, hs'⟩).f
                      (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))).hom
                    (HA.tensorIn (F₁.obj s u hs) (F₂.obj s' u' hs')
                      (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))
                      (i - -v₁ + (p : ℤ)) (j - -v₂ + (q : ℤ)) (by push_cast; omega)
                      (x ⊗ₜ[R] y))))))) :
    HA.tensorMap (totalUnshift (-v₁) F₁ ≫ HA.totalMap φ₁)
        (totalUnshift (-v₂) F₂ ≫ HA.totalMap φ₂) ≫
      (HA.ezArrow hezG ≫ HA.totalMap ψObs ≫ reindexTotal f hf G₃) =
    shiftTensor (-v₁) (-v₂) (HA.totalDiagram F₁) (HA.totalDiagram F₂) ≫
      shiftMap ((HA.ezArrow hezF ≫ HA.totalMap ψProd ≫
        reindexTotal f hf (shiftDiagram (-1) B₃) ≫ totalShift (-1) B₃) ≫
        shiftMap (HA.totalMap ψBd) (-1)) (-v₁ + -v₂) ≫
      unshiftCast (-v₁ + -v₂) (-1) (-v₃) hv (HA.totalDiagram F₃) ≫
      (totalUnshift (-v₃) F₃ ≫ HA.totalMap φ₃) := by
  refine tensorCx_hom_ext fun n i j hij z₁ z₂ => ?_
  induction z₁ using DirectSum.induction_on with
  | H_zero => simp only [TensorProduct.zero_tmul, map_zero]
  | H_plus a₁ a₂ ha₁ ha₂ => simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
  | H_basic p c₁ =>
    induction c₁ using DirectSum.induction_on with
    | H_zero => simp only [map_zero, TensorProduct.zero_tmul]
    | H_plus a₁ a₂ ha₁ ha₂ => simp only [map_add, TensorProduct.add_tmul, ha₁, ha₂]
    | H_basic σ x =>
      induction z₂ using DirectSum.induction_on with
      | H_zero => simp only [TensorProduct.tmul_zero, map_zero]
      | H_plus b₁ b₂ hb₁ hb₂ => simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
      | H_basic q c₂ =>
        induction c₂ using DirectSum.induction_on with
        | H_zero => simp only [map_zero, TensorProduct.tmul_zero]
        | H_plus b₁ b₂ hb₁ hb₂ => simp only [map_add, TensorProduct.tmul_add, hb₁, hb₂]
        | H_basic τ y =>
          set s := σ 0
          set u := σ (Fin.last p)
          set s' := τ 0
          set u' := τ (Fin.last q)
          have hs : s ≤ u := σ.monotone (Fin.zero_le _)
          have hs' : s' ≤ u' := τ.monotone (Fin.zero_le _)
          have hzx : DirectSum.of _ p (DirectSum.of _ σ x) =
              HA.flagSumIn F₁ p (i - -v₁) (HA.flagIn F₁ p (i - -v₁ + (p : ℤ)) σ x) := rfl
          have hzy : DirectSum.of _ q (DirectSum.of _ τ y) =
              HA.flagSumIn F₂ q (j - -v₂) (HA.flagIn F₂ q (j - -v₂ + (q : ℤ)) τ y) := rfl
          rw [hzx, hzy]
          simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
            tensorMap_f_in, totalUnshift_f_apply, totalShift_f_apply, totalMap_f_apply,
            ezArrow_f_apply, reindexTotal_f_apply, shiftTensor_f_apply, shiftMap_f_apply,
            unshiftCast_f_apply]
          rw [flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagSumMap_in,
            HA.flagColumnMap_in, HA.flagColumnMap_in, ezMap_in]
          simp only [map_sum, map_smul, HA.flagSumMap_in, HA.flagColumnMap_in,
            reindexSum_in, reindexColumn_in]
          rw [shiftTensorAux_in]
          simp only [map_smul]
          rw [ezMap_in F₁ F₂ (n - (-v₁ + -v₂)) (i - -v₁) (j - -v₂) (by omega) p q σ τ x y]
          simp only [map_sum, map_smul, HA.flagSumMap_in, HA.flagColumnMap_in,
            reindexSum_in, reindexColumn_in, flagShift_in, Finset.smul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          have hxi : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (ρ : HA.BarFlag S₃ (p + q))
              (w : (HA.flagValue F₃ ρ).X (k₁ + ((p + q : ℕ) : ℤ))),
              ((HA.totalDiagram F₃).XIsoOfEq hk).hom.hom
                (HA.flagSumIn F₃ (p + q) k₁
                  (HA.flagIn F₃ (p + q) (k₁ + ((p + q : ℕ) : ℤ)) ρ w)) =
              HA.flagSumIn F₃ (p + q) k₂
                (HA.flagIn F₃ (p + q) (k₂ + ((p + q : ℕ) : ℤ)) ρ
                  (HA.castX (HA.flagValue F₃ ρ) (by omega) w)) := by
            intro k₁ k₂ hk ρ w
            subst hk
            rfl
          rw [hxi, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
          rw [latticePath_embed_eq G₁ G₂ π σ τ, latticePath_embed_eq F₁ F₂ π σ τ]
          have h0_eq : (π.flag σ τ) 0 = (s, s') := by
            change (σ (π.pos 0).1, τ (π.pos 0).2) = (σ 0, τ 0)
            rw [π.start]
          have hl_eq : (π.flag σ τ) (Fin.last (p + q)) = (u, u') := by
            change (σ (π.pos (Fin.last (p + q))).1, τ (π.pos (Fin.last (p + q))).2) =
              (σ (Fin.last p), τ (Fin.last q))
            rw [π.stop]
          have hterm : ∀ (a₀ b₀ : S₁ × S₂) (hab : a₀ ≤ b₀)
              (ha₀ : a₀ = (s, s')) (hb₀ : b₀ = (u, u'))
              (e₁ : HA.tensorCx (G₁.obj s u hs) (G₂.obj s' u' hs') =
                HA.tensorCx (G₁.obj a₀.1 b₀.1 hab.1) (G₂.obj a₀.2 b₀.2 hab.2))
              (e₂ : HA.tensorCx (F₁.obj s u hs) (F₂.obj s' u' hs') =
                HA.tensorCx (F₁.obj a₀.1 b₀.1 hab.1) (F₂.obj a₀.2 b₀.2 hab.2))
              (hp1 : i - -v₁ + (p : ℤ) = i + (p : ℤ) - -v₁)
              (hp2 : j - -v₂ + (q : ℤ) = j + (q : ℤ) - -v₂)
              (hp3 : (i + (p : ℤ)) + (j + (q : ℤ)) = n + ((p + q : ℕ) : ℤ))
              (hp4 : n - (-v₁ + -v₂) - -1 + ((p + q : ℕ) : ℤ) = n - -v₃ + ((p + q : ℕ) : ℤ))
              (hp5 : n - -v₃ + ((p + q : ℕ) : ℤ) = n + ((p + q : ℕ) : ℤ) - -v₃)
              (hp6 : n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ) - -1 =
                n - (-v₁ + -v₂) - -1 + ((p + q : ℕ) : ℤ))
              (hp7 : (i - -v₁ + (p : ℤ)) + (j - -v₂ + (q : ℤ)) =
                n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ)),
              (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
                ((ψObs.app a₀ b₀ hab).f (n + ((p + q : ℕ) : ℤ))).hom
                  (((eqToHom e₁).f (n + ((p + q : ℕ) : ℤ))).hom
                    (HA.tensorIn (G₁.obj s u hs) (G₂.obj s' u' hs') (n + ((p + q : ℕ) : ℤ))
                      (i + (p : ℤ)) (j + (q : ℤ)) hp3
                      (((φ₁.app s u hs).f (i + (p : ℤ))).hom (HA.castX (F₁.obj s u hs) hp1 x) ⊗ₜ[R]
                       ((φ₂.app s' u' hs').f (j + (q : ℤ))).hom (HA.castX (F₂.obj s' u' hs') hp2 y)))) =
              HA.shiftSign R ((-v₁) * (j - -v₂)) •
                (HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ)) *
                  (-1 : R) ^ π.invCount) •
                  ((φ₃.app (f a₀) (f b₀) (hf.monotone hab)).f (n + ((p + q : ℕ) : ℤ))).hom
                    (HA.castX (F₃.obj (f a₀) (f b₀) (hf.monotone hab)) hp5
                      (HA.castX (F₃.obj (f a₀) (f b₀) (hf.monotone hab)) hp4
                        (((ψBd.app (f a₀) (f b₀) (hf.monotone hab)).f
                            (n - (-v₁ + -v₂) - -1 + ((p + q : ℕ) : ℤ))).hom
                          (HA.castX (B₃.obj (f a₀) (f b₀) (hf.monotone hab)) hp6
                            (((ψProd.app a₀ b₀ hab).f (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))).hom
                              (((eqToHom e₂).f (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))).hom
                                (HA.tensorIn (F₁.obj s u hs) (F₂.obj s' u' hs')
                                  (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))
                                  (i - -v₁ + (p : ℤ)) (j - -v₂ + (q : ℤ)) hp7
                                  (x ⊗ₜ[R] y)))))))) := by
            intro a₀ b₀ hab ha₀ hb₀ e₁ e₂ hp1 hp2 hp3 hp4 hp5 hp6 hp7
            subst ha₀ hb₀
            simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
            have hcast2 :
                HA.castX (F₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) hp5
                  (HA.castX (F₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) hp4
                    (((ψBd.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)).f
                        (n - (-v₁ + -v₂) - -1 + ((p + q : ℕ) : ℤ))).hom
                      (HA.castX (B₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) hp6
                        (((ψProd.app (s, s') (u, u') ⟨hs, hs'⟩).f
                            (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))).hom
                          (HA.tensorIn (F₁.obj s u hs) (F₂.obj s' u' hs')
                            (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))
                            (i - -v₁ + (p : ℤ)) (j - -v₂ + (q : ℤ)) hp7 (x ⊗ₜ[R] y)))))) =
                HA.castX (F₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩))
                  (show n - (-v₁ + -v₂) - (-1) + ((p + q : ℕ) : ℤ) =
                    n + ((p + q : ℕ) : ℤ) - -v₃ by omega)
                  (((ψBd.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)).f
                      (n - (-v₁ + -v₂) - (-1) + ((p + q : ℕ) : ℤ))).hom
                    (HA.castX (B₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) hp6
                      (((ψProd.app (s, s') (u, u') ⟨hs, hs'⟩).f
                          (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))).hom
                        (HA.tensorIn (F₁.obj s u hs) (F₂.obj s' u' hs')
                          (n - (-v₁ + -v₂) + ((p + q : ℕ) : ℤ))
                          (i - -v₁ + (p : ℤ)) (j - -v₂ + (q : ℤ)) hp7 (x ⊗ₜ[R] y))))) :=
              castX_castX hp4 hp5 _ _
            rw [hcast2]
            have hstep := hgen s u s' u' hs hs' n i j hij p q x y
            rw [mul_comm (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ))),
              mul_comm (HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ))),
              mul_smul, mul_smul, smul_comm (HA.shiftSign R ((-v₁) * (j - -v₂))) ((-1 : R) ^ π.invCount)]
            congr 1
          rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul]
          congr 2
          exact hterm ((π.flag σ τ) 0) ((π.flag σ τ) (Fin.last (p + q)))
            ((π.flag σ τ).monotone (Fin.zero_le _)) h0_eq hl_eq _ _ _ _ _ _ _ _ _

private theorem XIsoOfEq_hom_eq_castX {C : HA.ComplexOf R} {a b : ℤ} (h : a = b) (z : C.X a) :
    (C.XIsoOfEq h).hom.hom z = HA.castX C h z := by
  subst h; rfl

private theorem shiftSign_add_local (i j : ℤ) :
    HA.shiftSign R (i + j) = HA.shiftSign R i * HA.shiftSign R j := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (i : ZMod 2) with h | h <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j : ZMod 2) with h' | h' <;>
    rw [h, h'] <;> simp [show (1 : ZMod 2) + 1 = 0 from by decide]

private theorem exchangeSign_shiftSign_mul (v₁ v₂ i j : ℤ) (q : ℕ) :
    HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) *
      HA.shiftSign R ((-v₁) * ((j + (q : ℤ)) - -v₂)) =
    HA.shiftSign R ((-v₁) * (j - -v₂)) *
      HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ)) := by
  have h0 := sign_sStar_match (R := R) v₁ i 0 (j - -v₂) (q : ℤ) 0
  have hzero : HA.shiftSign R (0 : ℤ) = 1 := by simp [HA.shiftSign, HA.parityOf]
  have hp0 : ((prodSignValue v₁ 0 : ℤ) : R) = 1 := by unfold prodSignValue; simp
  have h1 : v₁ * (j - -v₂ + (q : ℤ)) + (-v₁) * ((j + (q : ℤ)) - -v₂) = 0 := by ring
  have hmul : HA.shiftSign R (v₁ * (j - -v₂ + (q : ℤ))) *
      HA.shiftSign R ((-v₁) * ((j + (q : ℤ)) - -v₂)) = 1 := by
    rw [← shiftSign_add_local, h1, hzero]
  have h2 : HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) =
      HA.shiftSign R (-v₁ * (j - -v₂)) *
        HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ)) *
        HA.shiftSign R (v₁ * (j - -v₂ + (q : ℤ))) := by
    rw [h0]
    simp only [zero_mul, sub_zero, hzero, hp0, one_mul, mul_one]
  rw [h2, mul_assoc, hmul, mul_one]

private theorem castX_eval_eq
    {C₁ C₂ B F : HA.ComplexOf R}
    (g₁ : HA.tensorCx C₁ C₂ ⟶ shiftCx (-1) B) (g₂ : B ⟶ F)
    {m m' a₁ a₁' a₂ a₂' k k' r : ℤ}
    (hm : m = m') (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hk : k = k')
    (h1 : a₁ + a₂ = m) (h1' : a₁' + a₂' = m')
    (h2 : m - (-1) = k) (h3 : k = r) (h4 : k' = r) (h5 : m' - (-1) = k')
    (x : C₁.X a₁) (y : C₂.X a₂) :
    HA.castX F h4 ((g₂.f k').hom (HA.castX B h5 ((g₁.f m').hom
      (HA.tensorIn C₁ C₂ m' a₁' a₂' h1' (HA.castX C₁ ha₁ x ⊗ₜ[R] HA.castX C₂ ha₂ y))))) =
    HA.castX F h3 ((g₂.f k).hom (HA.castX B h2 ((g₁.f m).hom
      (HA.tensorIn C₁ C₂ m a₁ a₂ h1 (x ⊗ₜ[R] y))))) := by
  subst hm; subst ha₁; subst ha₂; subst hk; rfl

theorem comparison
    {S₁ S₂ S₃ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂]
    [PartialOrder S₃] [Fintype S₃]
    (f : S₁ × S₂ → S₃) (hf : StrictMono f)
    (v₁ v₂ v₃ : ℤ) (hv : -v₃ = (-v₁ + -v₂) + -1)
    (F₁ : HA.Diagram R S₁) (F₂ : HA.Diagram R S₂) (F₃ B₃ : HA.Diagram R S₃)
    (G₁ : HA.Diagram R S₁) (G₂ : HA.Diagram R S₂) (G₃ : HA.Diagram R S₃)
    (φ₁ : HA.DiagramHom (shiftDiagram (-v₁) F₁) G₁)
    (φ₂ : HA.DiagramHom (shiftDiagram (-v₂) F₂) G₂)
    (φ₃ : HA.DiagramHom (shiftDiagram (-v₃) F₃) G₃)
    (ψObs : HA.DiagramHom (G₁.tensor G₂) (comapDiagram f hf G₃))
    (ψProd : HA.DiagramHom (F₁.tensor F₂) (comapDiagram f hf (shiftDiagram (-1) B₃)))
    (ψBd : HA.DiagramHom B₃ F₃)
    (hezF : HA.EZCommutes F₁ F₂) (hezG : HA.EZCommutes G₁ G₂)
    (hmap : ∀ (s u : S₁) (s' u' : S₂) (hs : s ≤ u) (hs' : s' ≤ u'),
      HA.tensorMap (φ₁.app s u hs) (φ₂.app s' u' hs') ≫
          ψObs.app (s, s') (u, u') ⟨hs, hs'⟩ =
        shiftTensor (-v₁) (-v₂) (F₁.obj s u hs) (F₂.obj s' u' hs') ≫
          shiftMap (ψProd.app (s, s') (u, u') ⟨hs, hs'⟩ ≫
            shiftMap (ψBd.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) (-1))
            (-v₁ + -v₂) ≫
          unshiftCast (-v₁ + -v₂) (-1) (-v₃) hv
            (F₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) ≫
          φ₃.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) :
    HA.tensorMap (totalUnshift (-v₁) F₁ ≫ HA.totalMap φ₁)
        (totalUnshift (-v₂) F₂ ≫ HA.totalMap φ₂) ≫
      (HA.ezArrow hezG ≫ HA.totalMap ψObs ≫ reindexTotal f hf G₃) =
    shiftTensor (-v₁) (-v₂) (HA.totalDiagram F₁) (HA.totalDiagram F₂) ≫
      shiftMap ((HA.ezArrow hezF ≫ HA.totalMap ψProd ≫
        reindexTotal f hf (shiftDiagram (-1) B₃) ≫ totalShift (-1) B₃) ≫
        shiftMap (HA.totalMap ψBd) (-1)) (-v₁ + -v₂) ≫
      unshiftCast (-v₁ + -v₂) (-1) (-v₃) hv (HA.totalDiagram F₃) ≫
      (totalUnshift (-v₃) F₃ ≫ HA.totalMap φ₃) := by
  refine sStarProd_of_diagrams f hf v₁ v₂ v₃ hv F₁ F₂ F₃ B₃ G₁ G₂ G₃ φ₁ φ₂ φ₃ ψObs ψProd ψBd
    hezF hezG (fun s u s' u' hs hs' n i j hij p q x y => ?_)
  have hpt := congrArg
    (fun (φ : HA.tensorCx (shiftCx (-v₁) (F₁.obj s u hs)) (shiftCx (-v₂) (F₂.obj s' u' hs')) ⟶
        G₃.obj (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)) =>
      (φ.f (n + ((p + q : ℕ) : ℤ))).hom
        (HA.tensorIn (shiftCx (-v₁) (F₁.obj s u hs)) (shiftCx (-v₂) (F₂.obj s' u' hs'))
          (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) (by push_cast; omega)
          (HA.castX (F₁.obj s u hs) (by omega) x ⊗ₜ[R]
           HA.castX (F₂.obj s' u' hs') (by omega) y)))
    (hmap s u s' u' hs hs')
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftTensor_f_apply, shiftMap_f_apply, unshiftCast_f_apply] at hpt
  erw [tensorMap_f_in] at hpt
  rw [shiftTensorAux_in] at hpt
  simp only [map_smul, XIsoOfEq_hom_eq_castX] at hpt
  erw [shiftMap_f_apply] at hpt
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hpt
  erw [shiftMap_f_apply] at hpt
  erw [hpt]
  rw [smul_smul, exchangeSign_shiftSign_mul, ← smul_smul]
  refine congrArg (fun v => HA.shiftSign R ((-v₁) * (j - -v₂)) •
    HA.exchangeSign R (HA.parityOf (i - -v₁)) (HA.parityOf (q : ℤ)) •
      ((φ₃.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩)).f
        (n + ((p + q : ℕ) : ℤ))).hom v) ?_
  exact castX_eval_eq (ψProd.app (s, s') (u, u') ⟨hs, hs'⟩)
    (ψBd.app (f (s, s')) (f (u, u')) (hf.monotone ⟨hs, hs'⟩))
    (by omega) (by omega) (by omega) (by omega)
    (by push_cast; omega) (by push_cast; omega)
    (by omega) (by omega) (by omega) rfl x y

end GenericHelpers
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM.ProductShift
end
