import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.VA.InvariantComplex
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-! Pardon (4.2.1), (4.2.4). Equivariant maps on the support quotients. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

namespace RelativePartial

theorem pairCongr {R : Type} [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    {f g : C(X,Y)} {hf : Set.MapsTo f S T} {hg : Set.MapsTo g S T}
    (h : ∀ x, f x = g x) :
    HA.pairMap R S T f hf = HA.pairMap R S T g hg := by
  cases ContinuousMap.ext h
  rfl

theorem fixedCongr {R : Type} [CommRing R] {ι : Type} {L : GA.Labels.{0,0} ι} {I : Finset ι}
    {C D : ChainComplex (ModuleCat.{0} R) ℕ} {ρ : GA.Gamma L I → (C ⟶ C)}
    {σ : GA.Gamma L I → (D ⟶ D)} {f g : C ⟶ D}
    {hf : ∀ γ, ρ γ ≫ f = f ≫ σ γ} {hg : ∀ γ, ρ γ ≫ g = g ≫ σ γ}
    (h : f = g) : fixedMap R L I C ρ D σ f hf = fixedMap R L I C ρ D σ g hg := by
  cases h
  rfl

end RelativePartial
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

/-- Relative chains of the deformation space modulo its support complement. -/
abbrev rawChains (K : KSet X) (n : ℕ) : ModuleCat.{0} R :=
  (HA.singularPair R (supp A I J K)ᶜ).X n

def deformChainAct (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    HA.singularPair R (supp A I J K)ᶜ ⟶ HA.singularPair R (supp A I J K)ᶜ :=
  HA.pairMap R (supp A I J K)ᶜ (supp A I J K)ᶜ
    ⟨deformAct A I J g, continuous_deformAct A I J g⟩
    (fun p hp h => hp ((deformAct_mem_supp_iff A I J g K p).mp h))

theorem deformChainAct_one (K : KSet X) : deformChainAct A R I J K 1 = 𝟙 _ := by
  refine Eq.trans ?_ (HA.pairMap_id R (supp A I J K)ᶜ (fun _ h => h))
  exact RelativePartial.pairCongr (deformAct_one A I J)

theorem deformChainAct_mul (K : KSet X) (g h : GA.Gamma A.lab Finset.univ) :
    deformChainAct A R I J K (g * h) = deformChainAct A R I J K h ≫
      deformChainAct A R I J K g := by
  unfold deformChainAct
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformAct_mul A I J g h)

/-- Diagonal action with the inverse dual action on the coefficient line. -/
abbrev twistAction (K : KSet X) (n : ℕ) :=
  diagonal R A.lab Finset.univ (HA.singularPair R (supp A I J K)ᶜ)
    (deformChainAct A R I J K) n

theorem twistAction_one (K : KSet X) (n : ℕ) :
    twistAction A R I J K n 1 = LinearMap.id :=
  diagonal_one R A.lab Finset.univ _ _ (deformChainAct_one A R I J K) n

theorem twistAction_mul (K : KSet X) (n : ℕ) (g h : GA.Gamma A.lab Finset.univ) :
    twistAction A R I J K n (g * h) =
      twistAction A R I J K n g ∘ₗ twistAction A R I J K n h :=
  diagonal_mul R A.lab Finset.univ _ _ (deformChainAct_mul A R I J K) n g h

def twistedChains (K : KSet X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R A.lab Finset.univ
    (HA.singularPair R (supp A I J K)ᶜ) (deformChainAct A R I J K)

theorem twistedChains_obj (K : KSet X) (n : ℕ) :
    (twistedChains A R I J K).X n = asModule R
      (fixedTerm R (rawChains A R I J K n) (GA.ObsLine A.lab Finset.univ R)
        (GA.Gamma A.lab Finset.univ) (twistAction A R I J K n)) := rfl

theorem supp_mono (K L : KSet X) (h : L.1 ⊆ K.1) : supp A I J L ⊆ supp A I J K := by
  rintro p ⟨hp, x, hx, hf⟩
  exact ⟨hp, x, h hx, hf⟩

/-- Restriction descends along the identity between the underlying pairs. -/
def rawRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.singularPair R (supp A I J K)ᶜ ⟶ HA.singularPair R (supp A I J L)ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono A I J K L h hx))

theorem rawRestrict_equivariant (K L : KSet X) (h : L.1 ⊆ K.1)
    (g : GA.Gamma A.lab Finset.univ) :
    deformChainAct A R I J K g ≫ rawRestrict A R I J K L h =
      rawRestrict A R I J K L h ≫ deformChainAct A R I J L g := by
  unfold rawRestrict deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

/-- The map of pairs induced by (4.2.1) for the fixed atlas. -/
def rawTransfer (K : KSet X) :
    HA.singularPair R (supp A I J K)ᶜ ⟶ HA.singularPair R (supp A I' J' K)ᶜ :=
  HA.pairMap R _ _ (deformMap A I J a b c)
    (fun p hp hx => hp ((deformMap_mem_supp_iff A I J a b c K p).mp hx))

theorem deformChain_natural (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    deformChainAct A R I J K g ≫ rawTransfer A R I J a b c K =
      rawTransfer A R I J a b c K ≫ deformChainAct A R I' J' K g := by
  unfold rawTransfer deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformMap_equivariant A I J a b c g)

end ImplicitAtlas.Full.VA
end

