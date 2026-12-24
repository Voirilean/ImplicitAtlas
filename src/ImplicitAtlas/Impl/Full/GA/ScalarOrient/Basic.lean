import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff

/-!
# Extension of scalars for local orientability
(Pardon, Definitions 4.1.1–2 and Convention 4.0.1)

Change of coefficients `K → R` on relative singular chains commutes with the boundary and
with maps of pairs.  The affine simplex generating the top local homology is the same over
every ring, so a stabilizer element acts on the orientation lines over `R` by the image of
the scalar by which it acts over `K`.  Applied with `K = ℤ`, the integral orientability
condition identifies the two scalars, hence the condition holds over `R`.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ScalarOrient

variable (K : Type) [CommRing K] (R : Type) [CommRing R] [Algebra K R]

/-! ## Change of coefficients on chains -/

section Chains

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem coeff_single (n : ℕ) (σ : C(Pt n, Y)) (a : K) :
    VA.absCoeff K R n (single K σ a) = single R σ (algebraMap K R a) :=
  VA.finsuppCoeff_single K R _ σ a

theorem coeff_push (n : ℕ) (f : C(Y, Z)) (x : singularChain K Y n) :
    VA.absCoeff K R n (push K n f x) = push R n f (VA.absCoeff K R n x) := by
  refine chain_induction K n (P := fun x => VA.absCoeff K R n (push K n f x) =
    push R n f (VA.absCoeff K R n x)) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro σ a
    rw [push_single, coeff_single, coeff_single, push_single]

theorem coeff_bd (n : ℕ) (x : singularChain K Y (n+1)) :
    VA.absCoeff K R n (bd K n x) = bd R n (VA.absCoeff K R (n+1) x) := by
  refine chain_induction K (n+1) (P := fun x => VA.absCoeff K R n (bd K n x) =
    bd R n (VA.absCoeff K R (n+1) x)) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro σ a
    rw [coeff_single, bd_single', bd_single', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← single_eq_smul, ← single_eq_smul, coeff_single]
    rw [map_mul, map_pow, map_neg, map_one]

theorem rel_d (B : Set Y) (i j : ℕ) (c : (singularPair K B).X i) :
    (singularPair R B).d i j (VA.relCoeff K R B i c) =
      VA.relCoeff K R B j ((singularPair K B).d i j c) := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : j + 1 = i := h
    obtain ⟨x, rfl⟩ := proj_surjective K B (j+1) c
    calc (singularPair R B).d (j+1) j
          (VA.relCoeff K R B (j+1) ((singularPairProj K B).f (j+1) x))
        = (singularPair R B).d (j+1) j
            ((singularPairProj R B).f (j+1) (VA.absCoeff K R (j+1) x)) :=
          congrArg _ (VA.relCoeff_proj K R B (j+1) x)
      _ = (singularPairProj R B).f j (bd R j (VA.absCoeff K R (j+1) x)) := proj_d R B j _
      _ = (singularPairProj R B).f j (VA.absCoeff K R j (bd K j x)) :=
          congrArg _ (coeff_bd K R j x).symm
      _ = VA.relCoeff K R B j ((singularPairProj K B).f j (bd K j x)) :=
          (VA.relCoeff_proj K R B j _).symm
      _ = _ := congrArg _ (proj_d K B j x).symm
  · rw [(singularPair R B).shape i j h, (singularPair K B).shape i j h]
    exact (map_zero (VA.relCoeff K R B j)).symm

theorem rel_push (B : Set Y) (C' : Set Z) (f : C(Y, Z)) (hf : Set.MapsTo f B C') (n : ℕ)
    (c : (singularPair K B).X n) :
    VA.relCoeff K R C' n ((pairMap K B C' f hf).f n c) =
      (pairMap R B C' f hf).f n (VA.relCoeff K R B n c) := by
  obtain ⟨x, rfl⟩ := proj_surjective K B n c
  have hp : ∀ (S : Type) [CommRing S] (x : singularChain S Y n),
      (pairMap S B C' f hf).f n ((singularPairProj S B).f n x) =
        (singularPairProj S C').f n (push S n f x) := fun S _ x =>
    ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (pairMap_proj S B C' f hf) n) x
  calc VA.relCoeff K R C' n ((pairMap K B C' f hf).f n ((singularPairProj K B).f n x))
      = VA.relCoeff K R C' n ((singularPairProj K C').f n (push K n f x)) :=
        congrArg _ (hp K x)
    _ = (singularPairProj R C').f n (VA.absCoeff K R n (push K n f x)) :=
        VA.relCoeff_proj K R C' n _
    _ = (singularPairProj R C').f n (push R n f (VA.absCoeff K R n x)) :=
        congrArg _ (coeff_push K R n f x)
    _ = (pairMap R B C' f hf).f n ((singularPairProj R B).f n (VA.absCoeff K R n x)) :=
        (hp R _).symm
    _ = _ := congrArg _ (VA.relCoeff_proj K R B n x).symm

/-! ## Change of coefficients on homology -/

/-- `b` is obtained from the class `a` by changing the coefficients of a representative. -/
def Chg (B : Set Y) (n : ℕ) (a : (singularPair K B).homology n)
    (b : (singularPair R B).homology n) : Prop :=
  ∃ (z : (singularPair K B).cycles n) (w : (singularPair R B).cycles n),
    (singularPair K B).homologyπ n z = a ∧ (singularPair R B).homologyπ n w = b ∧
      (singularPair R B).iCycles n w = VA.relCoeff K R B n ((singularPair K B).iCycles n z)

theorem chg_exists (B : Set Y) (n : ℕ) (a : (singularPair K B).homology n) :
    ∃ b, Chg K R B n a b := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((singularPair K B).homologyπ n)) a
  have hz : (singularPair K B).d n ((ComplexShape.down ℕ).next n)
      ((singularPair K B).iCycles n z) = 0 :=
    ConcreteCategory.congr_hom ((singularPair K B).iCycles_d n _) z
  have hz' : (singularPair R B).d n ((ComplexShape.down ℕ).next n)
      (VA.relCoeff K R B n ((singularPair K B).iCycles n z)) = 0 := by
    rw [rel_d, hz, map_zero]
  obtain ⟨w, hw⟩ := lift_cycle _ n _ hz'
  exact ⟨_, z, w, rfl, rfl, hw⟩

theorem chg_unique (B : Set Y) (n : ℕ) (a : (singularPair K B).homology n)
    (b b' : (singularPair R B).homology n) (h : Chg K R B n a b) (h' : Chg K R B n a b') :
    b = b' := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  obtain ⟨z', w', hz', hw', he'⟩ := h'
  have h0 : (singularPair K B).homologyπ n (z - z') = 0 := by
    rw [map_sub, hz, hz', sub_self]
  obtain ⟨u, hu⟩ := (homologyπ_eq_zero _ n _).mp h0
  have h1 : (singularPair R B).homologyπ n (w - w') = 0 := by
    refine (homologyπ_eq_zero _ n _).mpr ⟨VA.relCoeff K R B (n+1) u, ?_⟩
    rw [rel_d, hu, map_sub, map_sub, map_sub, he, he']
  rw [map_sub, sub_eq_zero, hw, hw'] at h1
  exact h1

theorem chg_smul (B : Set Y) (n : ℕ) (a : (singularPair K B).homology n)
    (b : (singularPair R B).homology n) (h : Chg K R B n a b) (s : K) :
    Chg K R B n (s • a) (algebraMap K R s • b) := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  refine ⟨s • z, algebraMap K R s • w, ?_, ?_, ?_⟩
  · rw [map_smul, hz]
  · rw [map_smul, hw]
  · rw [map_smul, map_smul, he, VA.relCoeff_smul]

theorem chg_hom (B : Set Y) (C' : Set Z) (f : C(Y, Z)) (hf : Set.MapsTo f B C') (n : ℕ)
    (a : (singularPair K B).homology n) (b : (singularPair R B).homology n)
    (h : Chg K R B n a b) :
    Chg K R C' n (HomologicalComplex.homologyMap (pairMap K B C' f hf) n a)
      (HomologicalComplex.homologyMap (pairMap R B C' f hf) n b) := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  have nat : ∀ (S : Type) [CommRing S] (u : (singularPair S B).cycles n),
      HomologicalComplex.homologyMap (pairMap S B C' f hf) n
          ((singularPair S B).homologyπ n u) =
        (singularPair S C').homologyπ n
          (HomologicalComplex.cyclesMap (pairMap S B C' f hf) n u) := fun S _ u =>
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (pairMap S B C' f hf) n) u
  have iN : ∀ (S : Type) [CommRing S] (u : (singularPair S B).cycles n),
      (singularPair S C').iCycles n (HomologicalComplex.cyclesMap (pairMap S B C' f hf) n u) =
        (pairMap S B C' f hf).f n ((singularPair S B).iCycles n u) := fun S _ u =>
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (pairMap S B C' f hf) n) u
  refine ⟨HomologicalComplex.cyclesMap (pairMap K B C' f hf) n z,
    HomologicalComplex.cyclesMap (pairMap R B C' f hf) n w, ?_, ?_, ?_⟩
  · rw [← hz]; exact (nat K z).symm
  · rw [← hw]; exact (nat R w).symm
  · rw [iN R, iN K, he, rel_push]

end Chains

/-! ## Point local homology -/

section Point

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem chg_homeo (e : Y ≃ₜ Z) (x : Y) (n : ℕ) (a : pointH K x n) (b : pointH R x n)
    (h : Chg K R _ n a b) :
    Chg K R _ n (pointHomeomorph K e x n a) (pointHomeomorph R e x n b) := by
  have hf : Set.MapsTo (⟨e, e.continuous⟩ : C(Y, Z)) ({x}ᶜ : Set Y) ({e x}ᶜ : Set Z) :=
    fun _ h he => h (e.injective he)
  exact chg_hom K R ({x}ᶜ : Set Y) ({e x}ᶜ : Set Z) ⟨e, e.continuous⟩ hf n a b h

theorem chg_incl (U : Set Y) (x : Y) (hx : x ∈ U) (n : ℕ) (a : pointH K (⟨x, hx⟩ : U) n)
    (b : pointH R (⟨x, hx⟩ : U) n) (h : Chg K R _ n a b) :
    Chg K R _ n (pointInclusion K U x hx n a) (pointInclusion R U x hx n b) := by
  unfold pointInclusion pointMap
  exact chg_hom K R _ _ _ _ n a b h

theorem chg_symm (x : Y) (z : Z) (n : ℕ) (E₁ : pointH K x n ≃ₗ[K] pointH K z n)
    (E₂ : pointH R x n ≃ₗ[R] pointH R z n)
    (H : ∀ a b, Chg K R _ n a b → Chg K R _ n (E₁ a) (E₂ b))
    (a : pointH K z n) (b : pointH R z n) (h : Chg K R _ n a b) :
    Chg K R _ n (E₁.symm a) (E₂.symm b) := by
  obtain ⟨b', hb'⟩ := chg_exists K R _ n (E₁.symm a)
  have h2 := H _ _ hb'
  rw [E₁.apply_symm_apply] at h2
  have := chg_unique K R _ n _ _ _ h2 h
  rw [← this, E₂.symm_apply_apply]
  exact hb'

theorem chg_transport [T2Space Y] [T2Space Z] (e : PartialHomeomorph Y Z) (x : Y)
    (hx : x ∈ e.source) (n : ℕ) (a : pointH K x n) (b : pointH R x n)
    (h : Chg K R _ n a b) :
    Chg K R _ n (pointTransport K (pointExcision K) e x hx n a)
      (pointTransport R (pointExcision R) e x hx n b) := by
  have h1 := chg_symm K R (⟨x, hx⟩ : e.source) x n
    (LinearEquiv.ofBijective _ (pointExcision K Y e.source e.open_source x hx n))
    (LinearEquiv.ofBijective _ (pointExcision R Y e.source e.open_source x hx n))
    (fun a b h => chg_incl K R e.source x hx n a b h) a b h
  have h2 := chg_homeo K R e.toHomeomorphSourceTarget ⟨x, hx⟩ n _ _ h1
  exact chg_incl K R e.target (e x) (e.map_source hx) n _ _ h2

/-- The top local homology over `K` and over `R` has compatible free generators. -/
def Good (y : Y) (n : ℕ) : Prop :=
  ∃ (a : pointH K y n) (b : pointH R y n), Chg K R _ n a b ∧
    Function.Bijective (fun s : K => s • a) ∧ Function.Bijective (fun r : R => r • b)

theorem bij_equiv {S M N : Type*} [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
    [Module S M] [Module S N] (E : M ≃ₗ[S] N) (a : M)
    (h : Function.Bijective (fun s : S => s • a)) :
    Function.Bijective (fun s : S => s • E a) := by
  have e : (fun s : S => s • E a) = E ∘ (fun s : S => s • a) := by
    funext s
    exact (map_smul E s a).symm
  rw [e]
  exact E.bijective.comp h

theorem good_zero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (hn : Module.finrank ℝ V = n) : Good K R (0 : V) n := by
  let b : Basis (Fin n) ℝ V := Module.finBasisOfFinrankEq ℝ V hn
  let v : Fin (n+1) → V := Fin.cons (-∑ i, b i) b
  have hv : AffineIndependent ℝ v := by
    apply affineIndependent_iff.mpr
    intro s c hs hc i hi
    classical
    let c' : Fin (n+1) → ℝ := fun j => if j ∈ s then c j else 0
    have h1 : ∑ j, c' j = 0 := by
      simp only [c']
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hs
    have h2 : ∑ j, c' j • v j = 0 := by
      have e : ∀ j, c' j • v j = if j ∈ s then c j • v j else 0 := fun j => by
        simp only [c']
        split
        · rfl
        · exact zero_smul _ _
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hc
    rw [Fin.sum_univ_succ] at h1 h2
    simp only [v, Fin.cons_zero, Fin.cons_succ] at h2
    have h3 : ∑ j : Fin n, (c' j.succ - c' 0) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [← h2, smul_neg]
      abel
    have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h3
    have h5 : ∀ j : Fin n, c' j.succ = c' 0 := fun j => sub_eq_zero.mp (h4 j)
    simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h6 : c' 0 = 0 := by
      have : ((n : ℝ) + 1) * c' 0 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h7 : ∀ j, c' j = 0 := by
      intro j
      refine Fin.cases h6 (fun j => ?_) j
      rw [h5, h6]
    have := h7 i
    simpa [c', hi] using this
  let w : Pt n := ⟨fun _ => ((n+1 : ℕ) : NNReal)⁻¹, by
    change (∑ _j : Fin (n+1), ((n+1 : ℕ) : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
  have hw : ∀ i, w.val i ≠ 0 := fun _ =>
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hsum : ∑ j, v j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    exact neg_add_cancel _
  have h0 : affE v w = 0 := by
    have e : affE v w = ∑ j : Fin (n+1), ((((n+1 : ℕ) : NNReal)⁻¹ : NNReal) : ℝ) • v j := rfl
    rw [e, ← Finset.smul_sum, hsum, smul_zero]
  obtain ⟨z, hz, hzb⟩ :=
    HA.affineSimplex_generates K V n hn v hv (affE v) (fun _ => rfl) w hw h0
  obtain ⟨z', hz', hzb'⟩ :=
    HA.affineSimplex_generates R V n hn v hv (affE v) (fun _ => rfl) w hw h0
  have e : VA.relCoeff K R ({0}ᶜ : Set V) n ((singularPair K ({0}ᶜ : Set V)).iCycles n z) =
      (singularPair R ({0}ᶜ : Set V)).iCycles n z' := by
    have h1 : (singularPair K ({0}ᶜ : Set V)).iCycles n z =
        (singularPairProj K ({0}ᶜ : Set V)).f n (single K (affE v : C(Pt n, V)) 1) := hz
    have h2 : (singularPair R ({0}ᶜ : Set V)).iCycles n z' =
        (singularPairProj R ({0}ᶜ : Set V)).f n (single R (affE v : C(Pt n, V)) 1) := hz'
    rw [h1, h2]
    refine (VA.relCoeff_proj K R _ n _).trans ?_
    have h3 : VA.absCoeff K R n (single K (affE v : C(Pt n, V)) 1) =
        single R (affE v : C(Pt n, V)) 1 := by
      rw [coeff_single, map_one]
    exact congrArg _ h3
  exact ⟨_, _, ⟨z, z', rfl, rfl, e.symm⟩, hzb, hzb'⟩

theorem good_homeo (e : Y ≃ₜ Z) (x : Y) (n : ℕ) (h : Good K R x n) : Good K R (e x) n := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  exact ⟨_, _, chg_homeo K R e x n a b hab, bij_equiv (pointHomeomorph K e x n) a ha,
    bij_equiv (pointHomeomorph R e x n) b hb⟩

theorem good_chart [T2Space Y] (n : ℕ)
    (e : PartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (y : Y) (hy : y ∈ e.source) :
    Good K R y n := by
  have h0 : Good K R (e y) n := by
    have h := good_homeo K R (Homeomorph.addRight (e y)) 0 n
      (good_zero K R (EuclideanSpace ℝ (Fin n)) n finrank_euclideanSpace_fin)
    have he : (Homeomorph.addRight (e y)) (0 : EuclideanSpace ℝ (Fin n)) = e y := by simp
    rwa [he] at h
  obtain ⟨a, b, hab, ha, hb⟩ := h0
  exact ⟨_, _, chg_symm K R _ _ n (pointTransport K (pointExcision K) e y hy n)
      (pointTransport R (pointExcision R) e y hy n)
      (fun a b h => chg_transport K R e y hy n a b h) a b hab,
    bij_equiv (pointTransport K (pointExcision K) e y hy n).symm a ha,
    bij_equiv (pointTransport R (pointExcision R) e y hy n).symm b hb⟩

/-- A map of pairs fixing the point acts by the same scalar over `K` and over `R`. -/
theorem scalar_of_good (y : Y) (n : ℕ) (G : Good K R y n) (f : C(Y, Y))
    (hf : Set.MapsTo f {y}ᶜ {y}ᶜ) :
    ∃ m : K, (∀ a : pointH K y n, pointMap K y y n f hf a = m • a) ∧
      ∀ b : pointH R y n, pointMap R y y n f hf b = algebraMap K R m • b := by
  obtain ⟨a₀, b₀, hab, ha, hb⟩ := G
  obtain ⟨m, hm⟩ := ha.2 (pointMap K y y n f hf a₀)
  simp only at hm
  have hm' : pointMap R y y n f hf b₀ = algebraMap K R m • b₀ := by
    have h1 : Chg K R _ n (pointMap K y y n f hf a₀) (pointMap R y y n f hf b₀) :=
      chg_hom K R _ _ f hf n a₀ b₀ hab
    rw [← hm] at h1
    exact chg_unique K R _ n _ _ _ h1 (chg_smul K R _ n _ _ hab m)
  refine ⟨m, fun a => ?_, fun b => ?_⟩
  · obtain ⟨s, rfl⟩ := ha.2 a
    simp only [map_smul]
    rw [← hm, smul_comm]
  · obtain ⟨r, rfl⟩ := hb.2 b
    simp only [map_smul]
    rw [hm', smul_comm]

end Point

/-! ## The orientation lines -/

theorem good_obs {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι) :
    Good K R (0 : E L I) (dimE L I) := by
  refine good_zero K R (E L I) (dimE L I) ?_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort I (fun a => L.dim a)

theorem transfer_action {S : Type} [CommRing S] {M N : ModuleCat.{0} S} (h : M = N)
    (T : N ⟶ N) (s : S) (hT : ∀ c : N, T c = s • c) (c : M) :
    (eqToHom h ≫ T ≫ eqToHom h.symm) c = s • c := by
  subst h
  simpa using hT c

section Atlas

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d)

theorem chart_data (I : Finset ι) (x : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) :
    ∃ m : K, (∃ a : chartLine A I x K, Function.Bijective (fun s : K => s • a)) ∧
      (∀ a : chartLine A I x K, chartLineAction A I x g h a = m • a) ∧
      ∀ b : chartLine A I x R, chartLineAction A I x g h b = algebraMap K R m • b := by
  by_cases hx : x.val ∈ A.charts.bd I
  · obtain ⟨e, he⟩ := LineRank.boundary_chart A I x hx
    have G := good_chart K R (regDim A I - 1) e ⟨x, hx⟩ he
    obtain ⟨m, hK, hR⟩ := scalar_of_good K R _ _ G (bdCont A I g) (bdCont_mapsTo A I x hx g h)
    refine ⟨m, ?_, fun a => ?_, fun b => ?_⟩
    · obtain ⟨a, _, _, ha, _⟩ := G
      rw [chartLine_of_bd A I x hx K]
      exact ⟨a, ha⟩
    · unfold chartLineAction
      rw [dif_pos hx]
      exact transfer_action (chartLine_of_bd A I x hx K) _ m (fun c => hK c) a
    · unfold chartLineAction
      rw [dif_pos hx]
      exact transfer_action (chartLine_of_bd A I x hx R) _ _ (fun c => hR c) b
  · obtain ⟨e, he⟩ := LineRank.interior_chart A I x hx
    have G := good_chart K R (regDim A I) e x he
    obtain ⟨m, hK, hR⟩ := scalar_of_good K R _ _ G (regCont A I g) (regCont_mapsTo A I x g h)
    refine ⟨m, ?_, fun a => ?_, fun b => ?_⟩
    · obtain ⟨a, _, _, ha, _⟩ := G
      rw [chartLine_of_not_bd A I x hx K]
      exact ⟨a, ha⟩
    · unfold chartLineAction
      rw [dif_neg hx]
      exact transfer_action (chartLine_of_not_bd A I x hx K) _ m (fun c => hK c) a
    · unfold chartLineAction
      rw [dif_neg hx]
      exact transfer_action (chartLine_of_not_bd A I x hx R) _ _ (fun c => hR c) b

theorem compare (I : Finset ι) (x : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val)
    (hK : ∀ f : ObsLine A.lab I K ⟶ chartLine A I x K,
      obsLineAction A.lab I g ≫ f = f ≫ chartLineAction A I x g h)
    (f : ObsLine A.lab I R ⟶ chartLine A I x R) :
    obsLineAction A.lab I g ≫ f = f ≫ chartLineAction A I x g h := by
  obtain ⟨a₀, _, _, ha, _⟩ := good_obs K R A.lab I
  obtain ⟨m, hmK, hmR⟩ := scalar_of_good K R _ _ (good_obs K R A.lab I) (rhoMap A.lab I g)
    (rhoMap_mapsTo A.lab I g)
  obtain ⟨k, ⟨c₀, hc⟩, hkK, hkR⟩ := chart_data K R A I x g h
  have hmk : m = k := by
    let E₀ := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton K (ObsLine A.lab I K) a₀) ha
    let f₀ : ObsLine A.lab I K →ₗ[K] chartLine A I x K :=
      (LinearMap.toSpanSingleton K (chartLine A I x K) c₀).comp E₀.symm.toLinearMap
    have hf₀ : f₀ a₀ = c₀ := by
      have e : E₀.symm a₀ = 1 := by
        rw [LinearEquiv.symm_apply_eq]
        exact (one_smul K a₀).symm
      show (E₀.symm a₀) • c₀ = c₀
      rw [e, one_smul]
    have H := ConcreteCategory.congr_hom (hK (ModuleCat.ofHom f₀)) a₀
    have H1 : f₀ (obsLineAction A.lab I g a₀) = chartLineAction A I x g h (f₀ a₀) := H
    have H2 : obsLineAction A.lab I g a₀ = m • a₀ := hmK a₀
    rw [H2, map_smul, hf₀, hkK] at H1
    exact hc.1 H1
  ext b
  have e1 : obsLineAction A.lab I g b = algebraMap K R m • b := hmR b
  change f (obsLineAction A.lab I g b) = chartLineAction A I x g h (f b)
  rw [e1, hkR, map_smul, hmk]

end Atlas

/-- **Extension of scalars for local orientability**: integral local orientability implies
local orientability over any coefficient ring. -/
theorem scalarExtension (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] :
    ScalarExtensionStatement A R := by
  intro _ hA I x hx g h f
  exact compare ℤ R A I x g h (hA I x hx g h) f

end ImplicitAtlas.Full.GA.Impl.ScalarOrient
end
