import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdCompInst

/-!
Multiplicativity of `s_*` (Pardon, arXiv:1309.2370v6, §7.3, (7.3.10)):
`HA.tensorMap (sStar ...) (sStar ...) ≫ obsProd ... = shiftTensor ... ≫ shiftMap (prodPush ...) ... ≫ unshiftCast ... ≫ sStar ...`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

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

private theorem eqToHom_castX_eqToHom
    {C B : HA.ComplexOf R} (h : B = C) {k₁ k₂ : ℤ} (hk : k₁ - (-1) = k₂)
    (z : (shiftCx (-1) C).X k₁) :
    ((eqToHom h).f k₂).hom
      (HA.castX B hk (((eqToHom (congrArg (shiftCx (-1)) h.symm)).f k₁).hom z)) =
    HA.castX C hk z := by
  subst h
  simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

private theorem zsmul_hom_apply
    {C D : HA.ComplexOf R} (z : ℤ) (f : C ⟶ D) (n : ℤ) (x : C.X n) :
    (((z • f).f n).hom x) = z • ((f.f n).hom x) := by
  have h1 : (z • f).f n = z • f.f n :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).map_zsmul
  rw [h1]; clear h1
  induction z using Int.induction_on with
  | hz => simp
  | hp k hk =>
    rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, ModuleCat.hom_add, LinearMap.add_apply, hk]
  | hn k hk =>
    rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul,
      ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply, hk]

private theorem comp5_congr_left {C₁ C₂ C₃ C₂' C₃' C₄ C₅ C₆ : HA.ComplexOf R}
    {a₁ : C₁ ⟶ C₂} {b₁ : C₂ ⟶ C₃} {c₁ : C₃ ⟶ C₄}
    {a₂ : C₁ ⟶ C₂'} {b₂ : C₂' ⟶ C₃'} {c₂ : C₃' ⟶ C₄}
    (h : a₁ ≫ b₁ ≫ c₁ = a₂ ≫ b₂ ≫ c₂) (d : C₄ ⟶ C₅) (e : C₅ ⟶ C₆) :
    a₁ ≫ b₁ ≫ c₁ ≫ d ≫ e = a₂ ≫ b₂ ≫ c₂ ≫ d ≫ e := by
  simp only [← Category.assoc]
  rw [show ((a₁ ≫ b₁) ≫ c₁) = ((a₂ ≫ b₂) ≫ c₂) by simpa only [Category.assoc] using h]

private theorem tensorIn_congr {C₁ C₁' C₂ C₂' : HA.ComplexOf R}
    (h₁ : C₁ = C₁') (h₂ : C₂ = C₂')
    (n i j : ℤ) (hij : i + j = n)
    (x : C₁.X i) (y : C₂.X j) (x' : C₁'.X i) (y' : C₂'.X j)
    (hx : HEq x x') (hy : HEq y y') :
    HEq (HA.tensorIn C₁ C₂ n i j hij (x ⊗ₜ[R] y))
      (HA.tensorIn C₁' C₂' n i j hij (x' ⊗ₜ[R] y')) := by
  subst h₁; subst h₂; cases hx; cases hy; rfl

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

private theorem prodComp_castX_apply
    {C₁ C₂ C₃ : HA.ComplexOf R} (c₁ c₂ c₃ : ℤ) (hc : c₁ + c₂ = -1 + c₃)
    (f : HA.tensorCx C₁ C₂ ⟶ C₃) (m k₁ k₂ n d₃ : ℤ)
    (hk : k₁ + k₂ = m) (h1 : m - (-1) = n) (h2 : n - c₃ = d₃)
    (h3 : m - (c₁ + c₂) = d₃) (hk' : (k₁ - c₁) + (k₂ - c₂) = m - (c₁ + c₂))
    (x : C₁.X (k₁ - c₁)) (y : C₂.X (k₂ - c₂)) :
    (C₃.XIsoOfEq h2).hom.hom
      (HA.castX (shiftCx c₃ C₃) h1
        (((shiftTensor c₁ c₂ C₁ C₂ ≫ shiftMap f (c₁ + c₂) ≫ shiftCast (-1) c₃ (c₁ + c₂) hc C₃).f m).hom
          (HA.tensorIn (shiftCx c₁ C₁) (shiftCx c₂ C₂) m k₁ k₂ hk (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (c₁ * (k₂ - c₂)) •
        (C₃.XIsoOfEq h3).hom.hom
          ((f.f (m - (c₁ + c₂))).hom
            (HA.tensorIn C₁ C₂ (m - (c₁ + c₂)) (k₁ - c₁) (k₂ - c₂) hk' (x ⊗ₜ[R] y))) := by
  subst h1
  rw [castX_refl]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (C₃.XIsoOfEq h2).hom.hom
    ((C₃.XIsoOfEq (show m - (c₁ + c₂) = m - (-1) - c₃ by omega)).hom.hom
      ((f.f (m - (c₁ + c₂))).hom
        (shiftTensorAux c₁ c₂ C₁ C₂ m
          (HA.tensorIn (shiftCx c₁ C₁) (shiftCx c₂ C₂) m k₁ k₂ hk (x ⊗ₜ[R] y))))) = _
  rw [shiftTensorAux_in, map_smul, map_smul, map_smul, XIsoOfEq_comp_hom]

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

end GenericHelpers

section MainProof

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R)

private theorem pushApp_apply_eq
    {T : FlowTriple P} {s u : D.X.Strata T} (h : s ≤ u) (a : ℤ)
    (p : a - -T.vdim - (s.codim : ℤ) = (A.atlas T u).baseStrata.dim ⟨s, h⟩ + a)
    (x : (relTerm data T h).X (a - -T.vdim)) :
    ((pushApp data T h).f a).hom x =
      ((VA.virtualPush (closedA data T h) R (data.units T u)).f a).hom
        (((relV data T h).XIsoOfEq p).hom.hom x) := by
  unfold pushApp
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

private theorem obsProdApp_eq
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    HA.tensorMap (vectorTransport (inlFinIso (closedA data X h) (closedA data Y h')
          (pin.atlas h h') (pin.isProduct h h').1) R)
        (vectorTransport (inrFinIso (closedA data X h) (closedA data Y h')
          (pin.atlas h h') (pin.isProduct h h').1) R) ≫
      vectorProduct R (pin.atlas h h').lab (Set.range Sum.inl) ≫
      vectorTransport ((pin.ident h h').fin Finset.univ Finset.univ (pin.ident h h').mem_univ) R ≫
      tensorCycle _
        (vectorMinus R (closedA data T (prodStratum_mono D.X d h h')).lab
          (Finset.univ \ GA.upSet (Set.range (prodIdx A.index d u u')) Finset.univ))
        (pin.cycle u u').val (pin.cycle u u').closed ≫
      vectorProduct R (closedA data T (prodStratum_mono D.X d h h')).lab
        (Set.range (prodIdx A.index d u u')) =
    obsProdApp data pin u u' := by
  have hcongr := obsProd_chain_congr (R := R)
    ((pin.isProduct h h').1.trans (pin.isProduct (le_refl u) (le_refl u')).1.symm)
    (pin.isProduct h h').1 (pin.isProduct (le_refl u) (le_refl u')).1
    ((pin.ident h h').toLabelIso.fin Finset.univ Finset.univ (pin.ident h h').mem_univ)
    ((pin.ident (le_refl u) (le_refl u')).toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp))
    (fun i => Subtype.ext (Subtype.ext
      ((pin.ident_idx h h' i.val).trans (pin.ident_idx (le_refl u) (le_refl u') i.val).symm)))
    (fun i v₁ v₂ hv =>
      ((pin.ident_obs h h' i.val v₁).trans hv).trans
        (pin.ident_obs (le_refl u) (le_refl u') i.val v₂).symm)
  unfold obsProdApp ProductInput.obsSign obsProdSignValue
  rw [Units.val_one, one_zsmul]
  dsimp only [inlFinIso, inrFinIso] at hcongr ⊢
  exact comp5_congr_left hcongr _ _

private theorem pushApp_prodComp_lhs
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u')
    (a b : ℤ)
    (x : (relTerm data X h).X (a - -X.vdim)) (y : (relTerm data Y h').X (b - -Y.vdim))
    (hx_eq : a - -X.vdim - (s.codim : ℤ) = (A.atlas X u).baseStrata.dim ⟨s, h⟩ + a)
    (hy_eq : b - -Y.vdim - (s'.codim : ℤ) = (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b)
    (hdf_eq : (A.atlas X u).baseStrata.dim ⟨s, h⟩ + (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b) =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ + (a + b))
    (hdij_eq : ((A.atlas X u).baseStrata.dim ⟨s, h⟩ + a) +
        ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b) =
      (A.atlas X u).baseStrata.dim ⟨s, h⟩ + (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b)) :
    ((pushApp data T (prodStratum_mono D.X d h h')).f (a + b)).hom
        (HA.castX (relTerm data T (prodStratum_mono D.X d h h'))
          (show (a - -X.vdim + (b - -Y.vdim)) - (-1) = (a + b) - -T.vdim by
            rw [vdim_prod d]; omega)
          (((prodComp pin h h').f (a - -X.vdim + (b - -Y.vdim))).hom
            (HA.tensorIn (relTerm data X h) (relTerm data Y h')
              (a - -X.vdim + (b - -Y.vdim)) (a - -X.vdim) (b - -Y.vdim) rfl (x ⊗ₜ[R] y)))) =
      HA.shiftSign R ((s.codim : ℤ) * (b - -Y.vdim - (s'.codim : ℤ))) •
        (pin.sign h h' : ℤ) •
          ((VA.virtualPush (closedA data T (prodStratum_mono D.X d h h')) R
              (data.units T (prodStratum D.X d u u'))).f (a + b)).hom
            (((relV data T (prodStratum_mono D.X d h h')).XIsoOfEq hdf_eq).hom.hom
              (((prodComponent (closedA data X h) (closedA data Y h') (pin.atlas h h')
                  (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
                  (closedA data T (prodStratum_mono D.X d h h'))
                  (data.units T (prodStratum D.X d u u'))
                  (Set.range (prodIdx A.index d u u')) (pin.valid h h')
                  (fun i => data.units T (prodStratum D.X d u u') i.val) (pin.ident h h')
                  (pin.cycle u u').val (pin.cycle u u').closed).f
                ((A.atlas X u).baseStrata.dim ⟨s, h⟩ +
                  (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b))).hom
                (HA.tensorIn (relV data X h) (relV data Y h')
                  ((A.atlas X u).baseStrata.dim ⟨s, h⟩ +
                    (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b))
                  ((A.atlas X u).baseStrata.dim ⟨s, h⟩ + a)
                  ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b) hdij_eq
                  (((relV data X h).XIsoOfEq hx_eq).hom.hom x ⊗ₜ[R]
                    ((relV data Y h').XIsoOfEq hy_eq).hom.hom y)))) := by
  have hcast_eq : a - -X.vdim + (b - -Y.vdim) - ((s.codim : ℤ) + (s'.codim : ℤ)) =
      (A.atlas X u).baseStrata.dim ⟨s, h⟩ + (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b) := by
    omega
  have hleft_eq : a - -X.vdim + (b - -Y.vdim) - ((s.codim : ℤ) + (s'.codim : ℤ)) =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ + (a + b) :=
    hcast_eq.trans hdf_eq
  have hk'_eq : (a - -X.vdim - (s.codim : ℤ)) + (b - -Y.vdim - (s'.codim : ℤ)) =
      a - -X.vdim + (b - -Y.vdim) - ((s.codim : ℤ) + (s'.codim : ℤ)) := by omega
  have hcodim : (s.codim : ℤ) + (s'.codim : ℤ) = -1 + ((prodStratum D.X d s s').codim : ℤ) := by
    rw [codim_prodStratum]; push_cast; ring
  have hT_eq : (a + b) - -T.vdim - ((prodStratum D.X d s s').codim : ℤ) =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ + (a + b) := by
    rw [vdim_prod d]; omega
  unfold prodComp
  rw [pushApp_apply_eq data (prodStratum_mono D.X d h h') (a + b) hT_eq]
  dsimp only [relTerm]
  rw [prodComp_castX_apply (C₁ := relV data X h) (C₂ := relV data Y h')
    (C₃ := relV data T (prodStratum_mono D.X d h h'))
    (s.codim : ℤ) (s'.codim : ℤ) ((prodStratum D.X d s s').codim : ℤ)
    hcodim (prodVirtual pin h h')
    (a - -X.vdim + (b - -Y.vdim)) (a - -X.vdim) (b - -Y.vdim)
    ((a + b) - -T.vdim) _ rfl
    (show a - -X.vdim + (b - -Y.vdim) - (-1) = (a + b) - -T.vdim by rw [vdim_prod d]; omega)
    hT_eq hleft_eq hk'_eq x y]
  rw [map_smul]
  unfold prodVirtual
  rw [zsmul_hom_apply, map_zsmul, map_zsmul]
  have hcast_in := tensorIn_castX (C := relV data X h) (D := relV data Y h')
    hcast_eq hx_eq hy_eq hk'_eq hdij_eq x y
  rw [← XIsoOfEq_comp_hom (C := relV data T (prodStratum_mono D.X d h h')) hcast_eq hdf_eq]
  rw [hom_XIsoOfEq_nat (C := HA.tensorCx (relV data X h) (relV data Y h'))
    (D := relV data T (prodStratum_mono D.X d h h'))
    (prodComponent (closedA data X h) (closedA data Y h') (pin.atlas h h')
      (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
      (closedA data T (prodStratum_mono D.X d h h')) (data.units T (prodStratum D.X d u u'))
      (Set.range (prodIdx A.index d u u')) (pin.valid h h')
      (fun i => data.units T (prodStratum D.X d u u') i.val) (pin.ident h h')
      (pin.cycle u u').val (pin.cycle u u').closed) hcast_eq]
  exact congrArg (fun z =>
    HA.shiftSign R ((s.codim : ℤ) * (b - -Y.vdim - (s'.codim : ℤ))) •
      (pin.sign h h' : ℤ) •
        ((VA.virtualPush (closedA data T (prodStratum_mono D.X d h h')) R
            (data.units T (prodStratum D.X d u u'))).f (a + b)).hom
          (((relV data T (prodStratum_mono D.X d h h')).XIsoOfEq hdf_eq).hom.hom
            (((prodComponent (closedA data X h) (closedA data Y h') (pin.atlas h h')
                (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
                (closedA data T (prodStratum_mono D.X d h h'))
                (data.units T (prodStratum D.X d u u'))
                (Set.range (prodIdx A.index d u u')) (pin.valid h h')
                (fun i => data.units T (prodStratum D.X d u u') i.val) (pin.ident h h')
                (pin.cycle u u').val (pin.cycle u u').closed).f
              ((A.atlas X u).baseStrata.dim ⟨s, h⟩ +
                (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b))).hom z))) hcast_in

private theorem smul_zsmul_trans {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {a b c : M} {s₁ : R} {k : ℤ} (h1 : a = s₁ • k • b) (h2 : b = c) :
    a = s₁ • k • c := by
  rw [h1, h2]

private theorem pushApp_prodComp_combine2 {R : Type} [CommRing R]
    {C₁ C₂ C₃ : HA.ComplexOf R} {n i j : ℤ} (h : i + j = n)
    {lhs : C₃.X n}
    {f₁ f₂ : HA.tensorCx C₁ C₂ ⟶ C₃}
    {u₁ u₁' : C₁.X i} {u₂ u₂' : C₂.X j}
    {s₁ s₂ s₂' : R} {k : ℤ}
    (h12 : lhs = s₁ • k • s₂ • (f₁.f n).hom (HA.tensorIn C₁ C₂ n i j h (u₁ ⊗ₜ[R] u₂)))
    (h3 : f₁ = f₂)
    (hs2 : s₂ = s₂')
    (hu₁ : u₁ = u₁') (hu₂ : u₂ = u₂') :
    lhs = (s₁ * (k : R) * s₂') •
      (f₂.f n).hom (HA.tensorIn C₁ C₂ n i j h (u₁' ⊗ₜ[R] u₂')) := by
  subst h3 hs2 hu₁ hu₂
  rw [h12, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, mul_assoc]

set_option maxHeartbeats 800000 in
private theorem pushApp_prodComp_12
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u')
    (a b : ℤ)
    (x : (relTerm data X h).X (a - -X.vdim)) (y : (relTerm data Y h').X (b - -Y.vdim))
    (hdim_sum : (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
      (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩)
    (hx_eq : a - -X.vdim - (s.codim : ℤ) = (A.atlas X u).baseStrata.dim ⟨s, h⟩ + a)
    (hy_eq : b - -Y.vdim - (s'.codim : ℤ) = (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b)
    (hdf_eq : (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
      (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b) =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ + (a + b))
    (hdij_eq : ((A.atlas X u).baseStrata.dim ⟨s, h⟩ + a) +
      ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b) =
      (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
        (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b)) :
    ((pushApp data T (prodStratum_mono D.X d h h')).f (a + b)).hom
        (HA.castX (relTerm data T (prodStratum_mono D.X d h h'))
          (show (a - -X.vdim + (b - -Y.vdim)) - (-1) = (a + b) - -T.vdim by
            rw [vdim_prod d]; omega)
          (((prodComp pin h h').f (a - -X.vdim + (b - -Y.vdim))).hom
            (HA.tensorIn (relTerm data X h) (relTerm data Y h')
              (a - -X.vdim + (b - -Y.vdim)) (a - -X.vdim) (b - -Y.vdim) rfl (x ⊗ₜ[R] y)))) =
      HA.shiftSign R ((s.codim : ℤ) * (b - -Y.vdim - (s'.codim : ℤ))) •
        (pin.sign h h' : ℤ) •
          HA.shiftSign R ((A.atlas X u).baseStrata.dim ⟨s, h⟩ *
            ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b)) •
            ((HA.tensorMap (vectorTransport (inlFinIso (closedA data X h) (closedA data Y h')
                  (pin.atlas h h') (pin.isProduct h h').1) R)
                (vectorTransport (inrFinIso (closedA data X h) (closedA data Y h')
                  (pin.atlas h h') (pin.isProduct h h').1) R) ≫
              vectorProduct R (pin.atlas h h').lab (Set.range Sum.inl) ≫
              vectorTransport ((pin.ident h h').fin Finset.univ Finset.univ (pin.ident h h').mem_univ) R ≫
              tensorCycle _
                (vectorMinus R (closedA data T (prodStratum_mono D.X d h h')).lab
                  (Finset.univ \ GA.upSet (Set.range (prodIdx A.index d u u')) Finset.univ))
                (pin.cycle u u').val (pin.cycle u u').closed ≫
              vectorProduct R (closedA data T (prodStratum_mono D.X d h h')).lab
                (Set.range (prodIdx A.index d u u'))).f (a + b)).hom
              (HA.tensorIn (vectorMinus R (closedA data X h).lab Finset.univ)
                (vectorMinus R (closedA data Y h').lab Finset.univ) (a + b) a b rfl
                (((VA.virtualPush (closedA data X h) R (data.units X u)).f a).hom
                    (((relV data X h).XIsoOfEq hx_eq).hom.hom x) ⊗ₜ[R]
                  ((VA.virtualPush (closedA data Y h') R (data.units Y u')).f b).hom
                    (((relV data Y h').XIsoOfEq hy_eq).hom.hom y))) := by
  rw [pushApp_prodComp_lhs data d pin h h' a b x y hx_eq hy_eq hdf_eq hdij_eq]
  congr 2
  dsimp only [relV]
  have hvp := virtualPush_prodComponent hdim_sum (closedA data X h) (closedA data Y h')
    (pin.atlas h h') (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
    (pin.isProduct h h').1 (closedA data T (prodStratum_mono D.X d h h'))
    (data.units T (prodStratum D.X d u u')) (Set.range (prodIdx A.index d u u')) (pin.valid h h')
    (fun i => data.units T (prodStratum D.X d u u') i.val) (pin.ident h h')
    (pin.cycle u u').val (pin.cycle u u').closed (a + b) a b rfl hdf_eq hdij_eq
    ((((virtualRel (closedA data X h) R (data.units X u)).obj (fullSupport _)).XIsoOfEq hx_eq).hom.hom x)
    ((((virtualRel (closedA data Y h') R (data.units Y u')).obj (fullSupport _)).XIsoOfEq hy_eq).hom.hom y)
  convert hvp

set_option maxHeartbeats 800000 in
private theorem pushApp_prodComp
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u')
    (a b a' b' m : ℤ) (ha' : a' = a - -X.vdim) (hb' : b' = b - -Y.vdim) (hm : m = a' + b')
    (x : (relTerm data X h).X a') (y : (relTerm data Y h').X b') :
    ((pushApp data T (prodStratum_mono D.X d h h')).f (a + b)).hom
        (HA.castX (relTerm data T (prodStratum_mono D.X d h h'))
          (show m - (-1) = (a + b) - -T.vdim by rw [vdim_prod d]; omega)
          (((prodComp pin h h').f m).hom
            (HA.tensorIn (relTerm data X h) (relTerm data Y h') m a' b' hm.symm (x ⊗ₜ[R] y)))) =
      (HA.shiftSign R ((s.codim : ℤ) * (b' - (s'.codim : ℤ))) *
        ((pin.sign h h' : ℤ) : R) *
        HA.shiftSign R ((X.vdim - (s.codim : ℤ)) * (b' - (s'.codim : ℤ)))) •
        ((obsProdApp data pin u u').f (a + b)).hom
          (HA.tensorIn (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
            (vectorMinus R (A.atlas Y u').atlas.lab Finset.univ) (a + b) a b rfl
            (((pushApp data X h).f a).hom (HA.castX (relTerm data X h) ha' x) ⊗ₜ[R]
              ((pushApp data Y h').f b).hom (HA.castX (relTerm data Y h') hb' y))) := by
  subst ha' hb' hm
  rw [castX_refl, castX_refl]
  have hdX : (A.atlas X u).baseStrata.dim ⟨s, h⟩ = X.vdim - (s.codim : ℤ) := by
    rw [A.baseStrata_eq]; exact D.stratification_dim X s
  have hdY : (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ = Y.vdim - (s'.codim : ℤ) := by
    rw [A.baseStrata_eq]; exact D.stratification_dim Y s'
  have hdT : (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ =
      T.vdim - ((prodStratum D.X d s s').codim : ℤ) := by
    rw [A.baseStrata_eq]; exact D.stratification_dim T (prodStratum D.X d s s')
  have hdim_sum : (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
      (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ := by
    rw [hdX, hdY, hdT, vdim_prod d, codim_prodStratum]
    push_cast
    ring
  have hx_eq : a - -X.vdim - (s.codim : ℤ) = (A.atlas X u).baseStrata.dim ⟨s, h⟩ + a := by omega
  have hy_eq : b - -Y.vdim - (s'.codim : ℤ) = (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b := by omega
  have hdf_eq : (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
      (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b) =
      (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ + (a + b) := by omega
  have hdij_eq : ((A.atlas X u).baseStrata.dim ⟨s, h⟩ + a) +
      ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b) =
      (A.atlas X u).baseStrata.dim ⟨s, h⟩ +
        (A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + (a + b) := by omega
  rw [pushApp_prodComp_12 data d pin h h' a b x y hdim_sum hx_eq hy_eq hdf_eq hdij_eq]
  have hdx_eq : (A.atlas X u).baseStrata.dim ⟨s, h⟩ * ((A.atlas Y u').baseStrata.dim ⟨s', h'⟩ + b) =
      (X.vdim - (s.codim : ℤ)) * (b - -Y.vdim - (s'.codim : ℤ)) := by
    rw [hdX, hdY]; ring
  exact pushApp_prodComp_combine2 rfl rfl (obsProdApp_eq data d pin h h')
    (congrArg (HA.shiftSign R) hdx_eq)
    (pushApp_apply_eq data h a hx_eq x).symm
    (pushApp_apply_eq data h' b hy_eq y).symm

private theorem pushApp_prodComp_hT
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u')
    (hT : prodStratum D.X d s s' ≤ prodStratum D.X d u u')
    (a b a' b' m N : ℤ) (ha' : a' = a - -X.vdim) (hb' : b' = b - -Y.vdim)
    (hm : a' + b' = m) (hN : a + b = N) (h1 : m - (-1) = N - -T.vdim)
    (x : (relTerm data X h).X a') (y : (relTerm data Y h').X b') :
    ((pushApp data T hT).f N).hom
        (HA.castX (relTerm data T hT) h1
          (((prodComp pin h h').f m).hom
            (HA.tensorIn (relTerm data X h) (relTerm data Y h') m a' b' hm (x ⊗ₜ[R] y)))) =
      (HA.shiftSign R ((s.codim : ℤ) * (b' - (s'.codim : ℤ))) *
        ((pin.sign h h' : ℤ) : R) *
        HA.shiftSign R ((X.vdim - (s.codim : ℤ)) * (b' - (s'.codim : ℤ)))) •
        ((obsProdApp data pin u u').f N).hom
          (HA.tensorIn (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
            (vectorMinus R (A.atlas Y u').atlas.lab Finset.univ) N a b hN
            (((pushApp data X h).f a).hom (HA.castX (relTerm data X h) ha' x) ⊗ₜ[R]
              ((pushApp data Y h').f b).hom (HA.castX (relTerm data Y h') hb' y))) := by
  subst hN
  have hTeq : hT = prodStratum_mono D.X d h h' := rfl
  subst hTeq
  have hpc := pushApp_prodComp data d pin h h' a b a' b' m ha' hb' hm.symm x y
  convert hpc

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

private theorem sStarProd_of_diagrams_map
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

private theorem sStarProd_map
    {T U V : FlowTriple P} (d : ProdDatum T U V) (pin : ProductInput data d)
    {s u : D.X.Strata U} {s' u' : D.X.Strata V} (hs : s ≤ u) (hs' : s' ≤ u') :
    HA.tensorMap (pushApp data U hs) (pushApp data V hs') ≫ obsProdApp data pin u u' =
      shiftTensor (-U.vdim) (-V.vdim) (relTerm data U hs) (relTerm data V hs') ≫
        shiftMap (prodApp pin hs hs' ≫
          shiftMap (bdArrowApp data T (prodStratum_mono D.X d hs hs')) (-1))
          (-U.vdim + -V.vdim) ≫
        unshiftCast (-U.vdim + -V.vdim) (-1) (-T.vdim)
          (by rw [vdim_prod d]; omega)
          (relTerm data T (prodStratum_mono D.X d hs hs')) ≫
        pushApp data T (prodStratum_mono D.X d hs hs') := by
  have hpa : prodApp pin hs hs' ≫
      shiftMap (bdArrowApp data T (prodStratum_mono D.X d hs hs')) (-1) =
      prodComp pin hs hs' := by
    unfold prodApp bdArrowApp
    rw [dif_neg (not_isTopPair_prod s u s' u'), shiftMap_eqToHom]
    simp
  rw [hpa]
  refine tensorCx_hom_ext fun N a b hN x y => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    tensorMap_f_in, shiftTensor_f_apply, shiftMap_f_apply, unshiftCast_f_apply]
  rw [shiftTensorAux_in, map_smul, map_smul, map_smul, XIsoOfEq_hom_eq_castX]
  have hstep := pushApp_prodComp_hT data d pin hs hs' (prodStratum_mono D.X d hs hs')
    a b (a - -U.vdim) (b - -V.vdim) (N - (-U.vdim + -V.vdim)) N
    rfl rfl (by omega) hN (by rw [vdim_prod d]; omega) x y
  rw [castX_refl, castX_refl] at hstep
  rw [hstep, smul_smul]
  have hsign :
      HA.shiftSign R (-U.vdim * (b - -V.vdim)) *
        (HA.shiftSign R ((s.codim : ℤ) * (b - -V.vdim - (s'.codim : ℤ))) *
          ((pin.sign hs hs' : ℤ) : R) *
          HA.shiftSign R ((U.vdim - (s.codim : ℤ)) * (b - -V.vdim - (s'.codim : ℤ)))) = 1 := by
    have h0 := sign_sStar_match (R := R) U.vdim a (s.codim : ℤ) (b - -V.vdim) 0 (s'.codim : ℤ)
    have he0 : ∀ k : ℤ, HA.exchangeSign R (HA.parityOf k) (HA.parityOf (0 : ℤ)) = 1 := fun k => by
      simp [HA.exchangeSign, HA.parityOf]
    rw [he0, he0, mul_one, add_zero] at h0
    unfold ProductInput.sign
    calc _ = HA.shiftSign R (-U.vdim * (b - -V.vdim)) *
          HA.shiftSign R ((s.codim : ℤ) * (b - -V.vdim - (s'.codim : ℤ))) *
          ((prodSignValue U.vdim (s'.codim : ℤ) : ℤ) : R) *
          HA.shiftSign R ((U.vdim - (s.codim : ℤ)) * (b - -V.vdim - (s'.codim : ℤ))) := by ring
      _ = 1 := h0.symm
  rw [hsign, one_smul]

/-- Multiplicativity of `s_*` (Pardon, arXiv:1309.2370v6, §7.3, (7.3.10)). -/
theorem sStarProd
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentedFlow.AugmentationData A R)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    {T U V : FlowTriple P} (d : ProdDatum T U V) (pin : AugmentedFlow.ProductInput data d)
    (hp : AugmentedFlow.ProductCoherent pin) (op : AugmentedFlow.ObsProdCoherent data pin)
    (ez : ImplicitAtlas.Full.HA.EZCommutes (AugmentedFlow.relDiag (coh U))
      (AugmentedFlow.relDiag (coh V)))
    (ezObs : ImplicitAtlas.Full.HA.EZCommutes (AugmentedFlow.obsDiag (oc U))
      (AugmentedFlow.obsDiag (oc V))) :
    AugmentedFlow.SStarProd op (oc U) (oc V) (oc T) (cohX := coh U) (cohY := coh V)
      (cohT := coh T) hp (pc U) (pc V) (pc T) ez ezObs := by
  unfold AugmentedFlow.SStarProd AugmentedFlow.sStar AugmentedFlow.obsProd
    AugmentedFlow.prodPush AugmentedFlow.prodMap AugmentedFlow.augRel AugmentedFlow.augObs
    AugmentedFlow.augBd AugmentedFlow.augArrow
  exact sStarProd_of_diagrams_map
    (fun r : D.X.Strata U × D.X.Strata V => prodStratum D.X d r.1 r.2)
    (prodStratum_strictMono d) U.vdim V.vdim T.vdim (by rw [vdim_prod d]; omega)
    (relDiag (coh U)) (relDiag (coh V)) (relDiag (coh T)) (bdDiag (coh T))
    (obsDiag (oc U)) (obsDiag (oc V)) (obsDiag (oc T))
    (pushHomDiag (pc U) (coh U) (oc U)) (pushHomDiag (pc V) (coh V) (oc V))
    (pushHomDiag (pc T) (coh T) (oc T))
    (obsProdHom op (oc U) (oc V) (oc T)) (prodHom hp (coh U) (coh V) (coh T))
    (bdArrow (coh T)) ez ezObs
    (fun s u s' u' hs hs' => by
      dsimp only [pushHomDiag, obsProdHom, prodHom, bdArrow, obsDiag, relDiag, bdDiag,
        shiftDiagram, comapDiagram, HA.Diagram.tensor, tensorDiagramHom]
      exact sStarProd_map data d pin hs hs')

end MainProof

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
