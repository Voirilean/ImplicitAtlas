/-
XT3_FLOER_AUG_ACT_PROD: a general square for the tensor product of two bilinear maps, used to
compare the two sides of the naturality of the partial exterior product.
-/
import ImplicitAtlas.Impl.Full.VA.ExteriorTwistedShuffle.Basic

open scoped TensorProduct

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full.VA TensorProduct

theorem tensorPair_square {R : Type*} [CommRing R]
    {MA NA MB NB MP NP MA' NA' MB' NB' MP' NP' T₁ T₂ T₁' T₂' : Type*}
    [AddCommGroup MA] [Module R MA] [AddCommGroup NA] [Module R NA]
    [AddCommGroup MB] [Module R MB] [AddCommGroup NB] [Module R NB]
    [AddCommGroup MP] [Module R MP] [AddCommGroup NP] [Module R NP]
    [AddCommGroup MA'] [Module R MA'] [AddCommGroup NA'] [Module R NA']
    [AddCommGroup MB'] [Module R MB'] [AddCommGroup NB'] [Module R NB']
    [AddCommGroup MP'] [Module R MP'] [AddCommGroup NP'] [Module R NP']
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    [AddCommGroup T₁'] [Module R T₁'] [AddCommGroup T₂'] [Module R T₂']
    (s : MA →ₗ[R] MB →ₗ[R] MP) (P : NA →ₗ[R] NB →ₗ[R] NP)
    (s' : MA' →ₗ[R] MB' →ₗ[R] MP') (P' : NA' →ₗ[R] NB' →ₗ[R] NP')
    (rA : MA →ₗ[R] MA') (dA : NA →ₗ[R] NA') (rB : MB →ₗ[R] MB') (dB : NB →ₗ[R] NB')
    (pd : MP →ₗ[R] MP') (dP : NP →ₗ[R] NP')
    (h₁ : ∀ u v, pd (s u v) = s' (rA u) (rB v))
    (h₂ : ∀ u v, dP (P u v) = P' (dA u) (dB v))
    (f' : MP' →ₗ[R] T₁') (g' : T₁' →ₗ[R] T₂') (f : MP →ₗ[R] T₁) (g : T₁ →ₗ[R] T₂)
    (r : T₂ →ₗ[R] T₂') (h₃ : ∀ w, g' (f' (pd w)) = r (g (f w)))
    (a : MA ⊗[R] NA) (b : MB ⊗[R] NB) :
    map g' LinearMap.id (map f' LinearMap.id
        (TwistedShuffle.tensorPair s' P' (map rA dA a) (map rB dB b))) =
      map r dP (map g LinearMap.id (map f LinearMap.id (TwistedShuffle.tensorPair s P a b))) := by
  rw [← TwistedShuffle.tensorPair_map s P s' P' rA dA rB dB pd dP h₁ h₂ a b]
  generalize TwistedShuffle.tensorPair s P a b = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul w y => simp only [map_tmul, LinearMap.id_coe, id_eq, h₃]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorPair_square_smul {R : Type*} [CommRing R]
    {MA NA MB NB MP NP MA' NA' MB' NB' MP' NP' T₁ T₂ T₁' T₂' : Type*}
    [AddCommGroup MA] [Module R MA] [AddCommGroup NA] [Module R NA]
    [AddCommGroup MB] [Module R MB] [AddCommGroup NB] [Module R NB]
    [AddCommGroup MP] [Module R MP] [AddCommGroup NP] [Module R NP]
    [AddCommGroup MA'] [Module R MA'] [AddCommGroup NA'] [Module R NA']
    [AddCommGroup MB'] [Module R MB'] [AddCommGroup NB'] [Module R NB']
    [AddCommGroup MP'] [Module R MP'] [AddCommGroup NP'] [Module R NP']
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    [AddCommGroup T₁'] [Module R T₁'] [AddCommGroup T₂'] [Module R T₂']
    (s : MA →ₗ[R] MB →ₗ[R] MP) (P : NA →ₗ[R] NB →ₗ[R] NP)
    (s' : MA' →ₗ[R] MB' →ₗ[R] MP') (P' : NA' →ₗ[R] NB' →ₗ[R] NP')
    (rA : MA →ₗ[R] MA') (dA : NA →ₗ[R] NA') (rB : MB →ₗ[R] MB') (dB : NB →ₗ[R] NB')
    (pd : MP →ₗ[R] MP') (dP : NP →ₗ[R] NP')
    (h₁ : ∀ u v, pd (s u v) = s' (rA u) (rB v))
    (h₂ : ∀ u v, dP (P u v) = P' (dA u) (dB v))
    (f' : MP' →ₗ[R] T₁') (g' : T₁' →ₗ[R] T₂') (f : MP →ₗ[R] T₁) (g : T₁ →ₗ[R] T₂)
    (r : T₂ →ₗ[R] T₂') (h₃ : ∀ w, g' (f' (pd w)) = r (g (f w)))
    (c c' : R) (hc : c' = c)
    (a' : MA' ⊗[R] NA') (a : MA ⊗[R] NA) (ha : a' = map rA dA a)
    (b' : MB' ⊗[R] NB') (b : MB ⊗[R] NB) (hb : b' = map rB dB b) :
    map g' LinearMap.id (c' • map f' LinearMap.id (TwistedShuffle.tensorPair s' P' a' b')) =
      map r dP (map g LinearMap.id
        (c • map f LinearMap.id (TwistedShuffle.tensorPair s P a b))) := by
  subst hc ha hb
  simp only [map_smul]
  congr 1
  exact tensorPair_square s P s' P' rA dA rB dB pd dP h₁ h₂ f' g' f g r h₃ a b

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
