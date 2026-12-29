import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Chain
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Interchange
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

/-!
# The obstruction lines of an exterior product

The orientation class of the product splitting is the product of the orientation classes of the
two splittings, up to the Koszul sign of the middle exchange.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.NormalProduct
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp)

theorem mapsTo_compl {U V : Type} (f : U → V) (hf : Function.Injective f) (x : U) (y : V)
    (h : f x = y) : Set.MapsTo f {x}ᶜ {y}ᶜ :=
  fun _ ha hb => ha (hf (hb.trans h.symm))

theorem degCast_eq_rec {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] (y : Y) {r s : ℕ}
    (h : r = s) (a : HA.pointH R y r) : degCast R y h a = h ▸ a := by
  subst h
  rfl

section One

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

/-- Reassembly of obstruction coordinates. -/
def joinMap (I : Finset ι) :
    C(GA.E A.lab I × GA.E A.lab (Finset.univ \ I), GA.E A.lab Finset.univ) :=
  ⟨(coordinates A.lab (Finset.subset_univ I)).symm,
    (coordinates A.lab (Finset.subset_univ I)).symm.continuous⟩

theorem joinMap_injective (I : Finset ι) : Function.Injective (joinMap A I) :=
  (coordinates A.lab (Finset.subset_univ I)).symm.injective

theorem joinMap_zero (I : Finset ι) : joinMap A I (0, 0) = 0 :=
  coords_symm_zero A I Finset.univ (Finset.subset_univ I)

theorem joinMap_mem (I : Finset ι) (a : GA.E A.lab I) (c : GA.E A.lab (Finset.univ \ I))
    (s : ι) (h : s ∈ I) (h' : s ∈ (Finset.univ : Finset ι)) :
    joinMap A I (a, c) ⟨s, h'⟩ = a ⟨s, h⟩ := dif_pos h

theorem joinMap_not_mem (I : Finset ι) (a : GA.E A.lab I) (c : GA.E A.lab (Finset.univ \ I))
    (s : ι) (h : s ∉ I) (h' : s ∈ (Finset.univ : Finset ι)) :
    joinMap A I (a, c) ⟨s, h'⟩ = c ⟨s, Finset.mem_sdiff.2 ⟨h', h⟩⟩ := dif_neg h

theorem pointMap_congr_map {R : Type} [CommRing R] {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] {x : U} {y : V} {n : ℕ} {f g : C(U, V)} (h : f = g)
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (z : HA.pointH R x n) :
    HA.pointMap R x y n f hf z = HA.pointMap R x y n g hg z := by
  subst h
  rfl

theorem obsCross_eq (u : GA.NormalProductLaws A R) (l : HA.RelativeShuffleLeibniz R)
    (I : Finset ι) (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (h : GA.dimE A.lab I + GA.dimE A.lab (Finset.univ \ I) = GA.dimE A.lab Finset.univ)
    (hm : Set.MapsTo (joinMap A I) {(0, 0)}ᶜ {0}ᶜ) :
    obsCross A R u I w v =
      HA.pointMap R ((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I)))
        (0 : GA.E A.lab Finset.univ) (GA.dimE A.lab Finset.univ) (joinMap A I) hm
        (crossN R l (0 : GA.E A.lab I) (0 : GA.E A.lab (Finset.univ \ I)) (GA.dimE A.lab I)
          (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE A.lab Finset.univ) h w v) := by
  unfold obsCross
  rw [obsDecomposition_symm_tmul]
  unfold coordsSymm
  rw [degCast_eq_rec]
  rfl

end One

section Two

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {dA dB : ℤ}
  (A : GA.Atlas X ι dA) (B : GA.Atlas Y κ dB) (P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB))
  (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)

/-- The obstruction coordinates of the product chart. -/
def prodIn (I : Finset ι) (J : Finset κ) :
    C(GA.E A.lab I × GA.E B.lab J, GA.E P.lab (productIndex I J)) :=
  ⟨fun p => (coordinates P.lab (Finset.subset_univ (productIndex I J))
      (Φ (joinMap A I (p.1, 0), joinMap B J (p.2, 0)))).1,
    continuous_fst.comp ((coordinates P.lab (Finset.subset_univ (productIndex I J))).continuous.comp
      (Φ.continuous.comp (Continuous.prod_mk
        ((joinMap A I).continuous.comp (continuous_fst.prod_mk continuous_const))
        ((joinMap B J).continuous.comp (continuous_snd.prod_mk continuous_const)))))⟩

/-- The complementary obstruction coordinates of the product chart. -/
def prodOut (I : Finset ι) (J : Finset κ) :
    C(GA.E A.lab (Finset.univ \ I) × GA.E B.lab (Finset.univ \ J),
      GA.E P.lab (Finset.univ \ productIndex I J)) :=
  ⟨fun p => (coordinates P.lab (Finset.subset_univ (productIndex I J))
      (Φ (joinMap A I (0, p.1), joinMap B J (0, p.2)))).2,
    continuous_snd.comp ((coordinates P.lab (Finset.subset_univ (productIndex I J))).continuous.comp
      (Φ.continuous.comp (Continuous.prod_mk
        ((joinMap A I).continuous.comp (continuous_const.prod_mk continuous_fst))
        ((joinMap B J).continuous.comp (continuous_const.prod_mk continuous_snd)))))⟩

theorem prod_coords (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (a : GA.E A.lab I) (c : GA.E A.lab (Finset.univ \ I)) (b : GA.E B.lab J)
    (e : GA.E B.lab (Finset.univ \ J)) :
    Φ (joinMap A I (a, c), joinMap B J (b, e)) =
      joinMap P (productIndex I J) (prodIn A B P Φ I J (a, b), prodOut A B P Φ I J (c, e)) := by
  apply (coordinates P.lab (Finset.subset_univ (productIndex I J))).injective
  change coordinates P.lab (Finset.subset_univ (productIndex I J))
      (Φ (joinMap A I (a, c), joinMap B J (b, e))) =
    coordinates P.lab (Finset.subset_univ (productIndex I J))
      ((coordinates P.lab (Finset.subset_univ (productIndex I J))).symm
        (prodIn A B P Φ I J (a, b), prodOut A B P Φ I J (c, e)))
  rw [Homeomorph.apply_symm_apply]
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
  · obtain ⟨s, hs⟩ := s
    change Φ (joinMap A I (a, c), joinMap B J (b, e)) ⟨s, Finset.mem_univ _⟩ =
      Φ (joinMap A I (a, 0), joinMap B J (b, 0)) ⟨s, Finset.mem_univ _⟩
    cases s with
    | inl α =>
      have hα : α ∈ I := by simpa [productIndex] using hs
      apply eq_of_heq
      refine (hΦ.1 _ α).trans ((heq_of_eq ?_).trans (hΦ.1 _ α).symm)
      change joinMap A I (a, c) ⟨α, Finset.mem_univ _⟩ = joinMap A I (a, 0) ⟨α, Finset.mem_univ _⟩
      rw [joinMap_mem A I a c α hα, joinMap_mem A I a 0 α hα]
    | inr β =>
      have hβ : β ∈ J := by simpa [productIndex] using hs
      apply eq_of_heq
      refine (hΦ.2 _ β).trans ((heq_of_eq ?_).trans (hΦ.2 _ β).symm)
      change joinMap B J (b, e) ⟨β, Finset.mem_univ _⟩ = joinMap B J (b, 0) ⟨β, Finset.mem_univ _⟩
      rw [joinMap_mem B J b e β hβ, joinMap_mem B J b 0 β hβ]
  · obtain ⟨s, hs⟩ := s
    change Φ (joinMap A I (a, c), joinMap B J (b, e)) ⟨s, Finset.mem_univ _⟩ =
      Φ (joinMap A I (0, c), joinMap B J (0, e)) ⟨s, Finset.mem_univ _⟩
    cases s with
    | inl α =>
      have hα : α ∉ I := fun h => (Finset.mem_sdiff.1 hs).2 (by simpa [productIndex] using h)
      apply eq_of_heq
      refine (hΦ.1 _ α).trans ((heq_of_eq ?_).trans (hΦ.1 _ α).symm)
      change joinMap A I (a, c) ⟨α, Finset.mem_univ _⟩ = joinMap A I (0, c) ⟨α, Finset.mem_univ _⟩
      rw [joinMap_not_mem A I a c α hα, joinMap_not_mem A I 0 c α hα]
    | inr β =>
      have hβ : β ∉ J := fun h => (Finset.mem_sdiff.1 hs).2 (by simpa [productIndex] using h)
      apply eq_of_heq
      refine (hΦ.2 _ β).trans ((heq_of_eq ?_).trans (hΦ.2 _ β).symm)
      change joinMap B J (b, e) ⟨β, Finset.mem_univ _⟩ = joinMap B J (0, e) ⟨β, Finset.mem_univ _⟩
      rw [joinMap_not_mem B J b e β hβ, joinMap_not_mem B J 0 e β hβ]

theorem prodIn_zero (I : Finset ι) (J : Finset κ) : prodIn A B P Φ I J (0, 0) = 0 := by
  change (coordinates P.lab (Finset.subset_univ (productIndex I J))
    (Φ (joinMap A I (0, 0), joinMap B J (0, 0)))).1 = 0
  rw [joinMap_zero, joinMap_zero, show ((0 : GA.E A.lab Finset.univ),
    (0 : GA.E B.lab Finset.univ)) = 0 from rfl, map_zero, coordinates_zero]

theorem prodOut_zero (I : Finset ι) (J : Finset κ) : prodOut A B P Φ I J (0, 0) = 0 := by
  change (coordinates P.lab (Finset.subset_univ (productIndex I J))
    (Φ (joinMap A I (0, 0), joinMap B J (0, 0)))).2 = 0
  rw [joinMap_zero, joinMap_zero, show ((0 : GA.E A.lab Finset.univ),
    (0 : GA.E B.lab Finset.univ)) = 0 from rfl, map_zero, coordinates_zero]

theorem prodIn_injective (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ) :
    Function.Injective (prodIn A B P Φ I J) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 : Φ (joinMap A I (a, 0), joinMap B J (b, 0)) =
      Φ (joinMap A I (a', 0), joinMap B J (b', 0)) := by
    rw [prod_coords A B P Φ hΦ, prod_coords A B P Φ hΦ, h]
  have h2 := Φ.injective h1
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  have ha := (Prod.mk.inj (joinMap_injective A I h3)).1
  have hb := (Prod.mk.inj (joinMap_injective B J h4)).1
  subst ha hb
  rfl

theorem prodOut_injective (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ) :
    Function.Injective (prodOut A B P Φ I J) := by
  rintro ⟨c, e⟩ ⟨c', e'⟩ h
  have h1 : Φ (joinMap A I (0, c), joinMap B J (0, e)) =
      Φ (joinMap A I (0, c'), joinMap B J (0, e')) := by
    rw [prod_coords A B P Φ hΦ, prod_coords A B P Φ hΦ, h]
  have h2 := Φ.injective h1
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  have ha := (Prod.mk.inj (joinMap_injective A I h3)).2
  have hb := (Prod.mk.inj (joinMap_injective B J h4)).2
  subst ha hb
  rfl

variable (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)

/-- The orientation class of the product splitting. -/
theorem obsCross_prod (uA : GA.NormalProductLaws A R) (uB : GA.NormalProductLaws B R)
    (uP : GA.NormalProductLaws P R) (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (hdI : GA.dimE A.lab I + GA.dimE B.lab J = GA.dimE P.lab (productIndex I J))
    (hdc : GA.dimE A.lab (Finset.univ \ I) + GA.dimE B.lab (Finset.univ \ J) =
      GA.dimE P.lab (Finset.univ \ productIndex I J))
    (wA : GA.ObsLine A.lab I R) (vA : GA.ObsLine A.lab (Finset.univ \ I) R)
    (wB : GA.ObsLine B.lab J R) (vB : GA.ObsLine B.lab (Finset.univ \ J) R)
    (hmI : Set.MapsTo (prodIn A B P Φ I J) {(0, 0)}ᶜ {0}ᶜ)
    (hmc : Set.MapsTo (prodOut A B P Φ I J) {(0, 0)}ᶜ {0}ᶜ)
    (hmΦ : Set.MapsTo (ExteriorDual.prodMapC Φ)
      {((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))}ᶜ {0}ᶜ) :
    HA.pointMap R ((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))
        (0 : GA.E P.lab Finset.univ) (GA.dimE P.lab Finset.univ) (ExteriorDual.prodMapC Φ) hmΦ
        (crossN R l (0 : GA.E A.lab Finset.univ) (0 : GA.E B.lab Finset.univ)
          (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ)
          hdim (obsCross A R uA I wA vA) (obsCross B R uB J wB vB)) =
      (-1 : R) ^ (GA.dimE A.lab (Finset.univ \ I) * GA.dimE B.lab J) •
        obsCross P R uP (productIndex I J)
          (HA.pointMap R ((0 : GA.E A.lab I), (0 : GA.E B.lab J))
            (0 : GA.E P.lab (productIndex I J)) (GA.dimE P.lab (productIndex I J))
            (prodIn A B P Φ I J) hmI
            (crossN R l (0 : GA.E A.lab I) (0 : GA.E B.lab J) (GA.dimE A.lab I)
              (GA.dimE B.lab J) (GA.dimE P.lab (productIndex I J)) hdI wA wB))
          (HA.pointMap R
            ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J)))
            (0 : GA.E P.lab (Finset.univ \ productIndex I J))
            (GA.dimE P.lab (Finset.univ \ productIndex I J)) (prodOut A B P Φ I J) hmc
            (crossN R l (0 : GA.E A.lab (Finset.univ \ I)) (0 : GA.E B.lab (Finset.univ \ J))
              (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE B.lab (Finset.univ \ J))
              (GA.dimE P.lab (Finset.univ \ productIndex I J)) hdc vA vB)) := by
  have hsA := (sum_dim A.lab (Finset.subset_univ I)).symm
  have hsB := (sum_dim B.lab (Finset.subset_univ J)).symm
  have hsP := (sum_dim P.lab (Finset.subset_univ (productIndex I J))).symm
  have hmA : Set.MapsTo (joinMap A I) {(0, 0)}ᶜ {0}ᶜ :=
    mapsTo_compl _ (joinMap_injective A I) _ _ (joinMap_zero A I)
  have hmB : Set.MapsTo (joinMap B J) {(0, 0)}ᶜ {0}ᶜ :=
    mapsTo_compl _ (joinMap_injective B J) _ _ (joinMap_zero B J)
  have hmP : Set.MapsTo (joinMap P (productIndex I J)) {(0, 0)}ᶜ {0}ᶜ :=
    mapsTo_compl _ (joinMap_injective P _) _ _ (joinMap_zero P _)
  rw [obsCross_eq A R uA l I wA vA hsA hmA, obsCross_eq B R uB l J wB vB hsB hmB,
    obsCross_eq P R uP l (productIndex I J) _ _ hsP hmP]
  -- the two maps of the square
  set jj := ContinuousMap.prodMap (joinMap A I) (joinMap B J) with hjj
  have hmjj : Set.MapsTo jj
      {(((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I))),
        ((0 : GA.E B.lab J), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ
      {((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))}ᶜ :=
    mapsTo_compl _ (fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (show (joinMap A I a.1, joinMap B J a.2) = (joinMap A I b.1, joinMap B J b.2) from h)
      exact Prod.ext (joinMap_injective A I h1) (joinMap_injective B J h2)) _ _
      (Prod.ext (joinMap_zero A I) (joinMap_zero B J))
  rw [← crossN_natural R l _ _ _ _ (joinMap A I) (joinMap B J) hmA hmB hmjj
    (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ) hdim]
  set γ : C((GA.E A.lab I × GA.E A.lab (Finset.univ \ I)) ×
        (GA.E B.lab J × GA.E B.lab (Finset.univ \ J)),
      (GA.E A.lab I × GA.E B.lab J) ×
        (GA.E A.lab (Finset.univ \ I) × GA.E B.lab (Finset.univ \ J))) :=
    ⟨fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)),
      ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_fst.comp continuous_snd)).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk
        (continuous_snd.comp continuous_snd))⟩ with hγ
  have hmγ : Set.MapsTo γ
      {(((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I))),
        ((0 : GA.E B.lab J), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ
      {(((0 : GA.E A.lab I), (0 : GA.E B.lab J)),
        ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ :=
    mapsTo_compl _ (fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (show ((a.1.1, a.2.1), (a.1.2, a.2.2)) = ((b.1.1, b.2.1), (b.1.2, b.2.2)) from h)
      obtain ⟨p, q⟩ := Prod.mk.inj h1
      obtain ⟨r, t⟩ := Prod.mk.inj h2
      exact Prod.ext (Prod.ext p r) (Prod.ext q t)) _ _ rfl
  set ko := ContinuousMap.prodMap (prodIn A B P Φ I J) (prodOut A B P Φ I J) with hko
  have hmko : Set.MapsTo ko
      {(((0 : GA.E A.lab I), (0 : GA.E B.lab J)),
        ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ
      {((0 : GA.E P.lab (productIndex I J)),
        (0 : GA.E P.lab (Finset.univ \ productIndex I J)))}ᶜ :=
    mapsTo_compl _ (fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (show (prodIn A B P Φ I J a.1, prodOut A B P Φ I J a.2) =
          (prodIn A B P Φ I J b.1, prodOut A B P Φ I J b.2) from h)
      exact Prod.ext (prodIn_injective A B P Φ hΦ I J h1)
        (prodOut_injective A B P Φ hΦ I J h2)) _ _
      (Prod.ext (prodIn_zero A B P Φ I J) (prodOut_zero A B P Φ I J))
  have hsq : (ExteriorDual.prodMapC Φ).comp jj =
      (joinMap P (productIndex I J)).comp (ko.comp γ) :=
    ContinuousMap.ext fun t => prod_coords A B P Φ hΦ I J t.1.1 t.1.2 t.2.1 t.2.2
  have hfinal : ∀ z, HA.pointMap R _ _ (GA.dimE P.lab Finset.univ) (ExteriorDual.prodMapC Φ) hmΦ
        (HA.pointMap R _ _ (GA.dimE P.lab Finset.univ) jj hmjj z) =
      HA.pointMap R _ _ (GA.dimE P.lab Finset.univ) (joinMap P (productIndex I J)) hmP
        (HA.pointMap R _ _ (GA.dimE P.lab Finset.univ) ko hmko
          (HA.pointMap R _ _ (GA.dimE P.lab Finset.univ) γ hmγ z)) := by
    intro z
    rw [← pointMap_comp R _ _ _ _ jj (ExteriorDual.prodMapC Φ) hmjj hmΦ,
      ← pointMap_comp R _ _ _ _ γ ko hmγ hmko,
      ← pointMap_comp R _ _ _ _ (ko.comp γ) (joinMap P (productIndex I J)) (hmko.comp hmγ) hmP]
    exact pointMap_congr_map hsq _ _ _
  rw [hfinal]
  have hk1 : GA.dimE P.lab (productIndex I J) +
      GA.dimE P.lab (Finset.univ \ productIndex I J) = GA.dimE P.lab Finset.univ := hsP
  rw [crossN_interchange R l (0 : GA.E A.lab I) (0 : GA.E A.lab (Finset.univ \ I))
    (0 : GA.E B.lab J) (0 : GA.E B.lab (Finset.univ \ J)) (GA.dimE A.lab I)
    (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE B.lab J) (GA.dimE B.lab (Finset.univ \ J))
    (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ) (GA.dimE P.lab (productIndex I J))
    (GA.dimE P.lab (Finset.univ \ productIndex I J)) (GA.dimE P.lab Finset.univ) hsA hsB hdim
    hdI hdc hk1 wA vA wB vB γ (fun _ => rfl) hmγ]
  rw [LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  rw [crossN_natural R l _ _ _ _ (prodIn A B P Φ I J) (prodOut A B P Φ I J) hmI hmc hmko
    (GA.dimE P.lab (productIndex I J)) (GA.dimE P.lab (Finset.univ \ productIndex I J))
    (GA.dimE P.lab Finset.univ) hk1]

/-- The product of two obstruction duals on a product class. -/
theorem dualProd_apply
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (u : Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (v : Module.Dual R (GA.ObsLine B.lab Finset.univ R))
    (x : GA.ObsLine A.lab Finset.univ R) (y : GA.ObsLine B.lab Finset.univ R)
    (hmΦ : Set.MapsTo (ExteriorDual.prodMapC Φ)
      {((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))}ᶜ {0}ᶜ) :
    dualProd (A := A) (B := B) (P := P) (R := R) Φ hdim u v
        (HA.pointMap R ((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))
          (0 : GA.E P.lab Finset.univ) (GA.dimE P.lab Finset.univ) (ExteriorDual.prodMapC Φ) hmΦ
          (crossN R l (0 : GA.E A.lab Finset.univ) (0 : GA.E B.lab Finset.univ)
            (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ)
            hdim x y)) = u x * v y := by
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((HA.singularPair R ({0}ᶜ : Set (GA.E A.lab Finset.univ))).homologyπ
      (GA.dimE A.lab Finset.univ))) x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((HA.singularPair R ({0}ᶜ : Set (GA.E B.lab Finset.univ))).homologyπ
      (GA.dimE B.lab Finset.univ))) y
  have key : ∀ (n : ℕ) (h : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = n)
      (z : HA.pointH R ((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))
        (GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ)),
      HEq (HA.pointMap R _ (0 : GA.E P.lab Finset.univ) n (ExteriorDual.prodMapC Φ) hmΦ (h ▸ z))
        (HA.pointMap R _ (0 : GA.E P.lab Finset.univ)
          (GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ)
          (ExteriorDual.prodMapC Φ) hmΦ z) := by
    intro n h z
    subst h
    rfl
  have e := eq_of_heq ((key _ hdim _).trans
    (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct.pointMap_pointCross_prod R l Φ (GA.dimE A.lab Finset.univ)
      (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ) hdim x' y' hmΦ))
  unfold crossN
  rw [e]
  exact ExteriorDual.prodDual_apply R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
    (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _) u v x' y'

end Two

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
