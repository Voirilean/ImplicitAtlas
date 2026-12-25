import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.ProjectStatement.Projections

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full.SA

noncomputable section

namespace XT3Counter

/-! ### 1. The discrete space ℕ satisfies `IsFiniteCWComplex` -/

abbrev S0 : TopCat.{0} := TopCat.sphere (((0:ℕ):ℤ) - 1)
abbrev D0 : TopCat.{0} := TopCat.disk (((0:ℕ):ℤ) - 1 + 1)

instance : IsEmpty S0 := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨p, hp⟩⟩ := x
  have h0 : p = 0 := PiLp.ext fun i => Fin.elim0 i
  subst h0
  simp at hp

instance : IsEmpty ((forget TopCat.{0}).obj S0) := inferInstanceAs (IsEmpty S0)

instance : Subsingleton D0 := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, ha⟩⟩ := x
  obtain ⟨⟨b, hb⟩⟩ := y
  have h0 : a = b := PiLp.ext fun i => Fin.elim0 i
  subst h0
  rfl

instance : Subsingleton ((forget TopCat.{0}).obj D0) := inferInstanceAs (Subsingleton D0)

instance : DiscreteTopology (TopCat.of ℕ) := inferInstanceAs (DiscreteTopology ℕ)

instance : DiscreteTopology (TopCat.of PEmpty.{1}) := inferInstanceAs (DiscreteTopology PEmpty)

def center : D0 := ULift.up ⟨0, by simp⟩

def att0 (_ : ℕ) : S0 ⟶ TopCat.of PEmpty.{1} :=
  ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩

abbrev f0 : (∐ fun _ : ℕ => S0) ⟶ TopCat.of PEmpty.{1} := Limits.Sigma.desc att0
abbrev g0 : (∐ fun _ : ℕ => S0) ⟶ ∐ fun _ : ℕ => D0 :=
  Limits.Sigma.map fun _ => RelativeCWComplex.sphereInclusion (((0:ℕ):ℤ) - 1)

def X1 : TopCat.{0} := pushout f0 g0

def sk : ℕ → TopCat.{0}
  | 0 => TopCat.of PEmpty.{1}
  | _+1 => X1

theorem isIso_emptyMap {A B : PEmpty.{1} → TopCat.{0}} (h : ∀ e, A e ⟶ B e) :
    IsIso (Limits.Sigma.map h) :=
  ⟨Limits.Sigma.desc (fun e => e.elim), Limits.Sigma.hom_ext _ _ (fun e => e.elim),
    Limits.Sigma.hom_ext _ _ (fun e => e.elim)⟩

def cellsSucc (n : ℕ) : RelativeCWComplex.AttachCells (((n+1:ℕ):ℤ) - 1) X1 X1 := by
  haveI : IsIso (Limits.Sigma.map (fun _ : PEmpty.{1} =>
      RelativeCWComplex.sphereInclusion.{0} (((n+1:ℕ):ℤ) - 1))) := isIso_emptyMap _
  exact
    { cells := PEmpty.{1}
      attachMaps := fun e => e.elim
      iso_pushout := asIso (pushout.inl _ _) }

def K : CWComplex.{0} where
  sk := sk
  attachCells n := match n with
    | 0 => { cells := ℕ, attachMaps := att0, iso_pushout := Iso.refl _ }
    | m+1 => cellsSucc m
  isEmpty_sk_zero := show IsEmpty PEmpty.{1} from inferInstance

def toFun (k : ℕ) : X1 := (Limits.Sigma.ι (fun _ : ℕ => D0) k ≫ pushout.inr f0 g0) center

def toX : TopCat.of ℕ ⟶ X1 :=
  (⟨toFun, continuous_of_discreteTopology⟩ : C(ℕ, X1))

def aMap : TopCat.of PEmpty.{1} ⟶ TopCat.of ℕ :=
  (⟨fun x => x.elim, continuous_of_discreteTopology⟩ : C(PEmpty.{1}, ℕ))

def bMap : (∐ fun _ : ℕ => D0) ⟶ TopCat.of ℕ :=
  Limits.Sigma.desc fun k => ⟨fun _ => k, continuous_const⟩

def ofX : X1 ⟶ TopCat.of ℕ :=
  pushout.desc aMap bMap (by
    refine Limits.Sigma.hom_ext _ _ (fun k => ?_)
    ext x
    exact isEmptyElim x)

theorem ofX_toX (k : ℕ) : ofX (toX k) = k := by
  have h : (Limits.Sigma.ι (fun _ : ℕ => D0) k ≫ pushout.inr f0 g0) ≫ ofX =
      (⟨fun _ => k, continuous_const⟩ : D0 ⟶ TopCat.of ℕ) := by
    rw [Category.assoc]
    unfold ofX
    rw [pushout.inr_desc]
    unfold bMap
    rw [Limits.Sigma.ι_desc]
  exact congrArg (fun f : D0 ⟶ TopCat.of ℕ => (f : C(D0, ℕ)) center) h

theorem toX_ofX : ofX ≫ toX = 𝟙 X1 := by
  unfold X1
  apply pushout.hom_ext
  · ext x
    exact isEmptyElim (show PEmpty.{1} from x)
  · refine Limits.Sigma.hom_ext _ _ (fun k => ?_)
    have h1 : pushout.inr f0 g0 ≫ ofX = bMap := pushout.inr_desc _ _ _
    have h2 : Limits.Sigma.ι (fun _ : ℕ => D0) k ≫ bMap =
        (⟨fun _ => k, continuous_const⟩ : D0 ⟶ TopCat.of ℕ) := Limits.Sigma.ι_desc _ _
    change Limits.Sigma.ι (fun _ : ℕ => D0) k ≫ (pushout.inr f0 g0 ≫ ofX ≫ toX) =
      Limits.Sigma.ι (fun _ : ℕ => D0) k ≫ (pushout.inr f0 g0 ≫ 𝟙 (pushout f0 g0))
    rw [← Category.assoc (pushout.inr f0 g0), h1, ← Category.assoc, h2]
    refine ContinuousMap.ext (fun (d : D0) => ?_)
    rw [Subsingleton.elim d center]
    rfl

def homeo : ℕ ≃ₜ X1 where
  toFun := toX
  invFun := ofX
  left_inv := ofX_toX
  right_inv y := congrArg (fun f : X1 ⟶ X1 => (f : C(X1, X1)) y) toX_ofX
  continuous_toFun := ContinuousMap.continuous (toX : C(ℕ, X1))
  continuous_invFun := ContinuousMap.continuous (ofX : C(X1, ℕ))

theorem isFiniteCW : IsFiniteCWComplex ℕ := by
  refine ⟨K, 1, ⟨homeo⟩, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨Homeomorph.refl X1⟩

/-! ### 2. Finitely additive measures give distinct Steenrod 0-classes -/

def L : (ℕ → ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  (LinearMap.exists_leftInverse_of_injective (Finsupp.lcoeFun : (ℕ →₀ ℚ) →ₗ[ℚ] ℕ → ℚ)
    (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)).choose

theorem L_coe (f : ℕ →₀ ℚ) : L f = f :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective
    (Finsupp.lcoeFun : (ℕ →₀ ℚ) →ₗ[ℚ] ℕ → ℚ)
    (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)).choose_spec f

def ev : (ℕ →₀ ℚ) →ₗ[ℚ] ((ℕ → ℚ) →ₗ[ℚ] ℚ) :=
  Finsupp.linearCombination ℚ (fun n : ℕ => (LinearMap.proj n : (ℕ → ℚ) →ₗ[ℚ] ℚ))

def meas (E : Set ℕ) : (ℕ → ℚ) →ₗ[ℚ] ℚ := ev (L (E.indicator 1))

theorem meas_single (k : ℕ) (c : ℕ → ℚ) : meas {k} c = c k := by
  have h : (({k} : Set ℕ).indicator 1 : ℕ → ℚ) = ⇑(Finsupp.single k (1:ℚ)) := by
    funext x
    by_cases hx : x = k
    · subst hx
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hx)]
      simp [hx]
  unfold meas
  rw [h, L_coe]
  simp [ev]

def faceSet {P : Pieces ℕ} (T : nerveFaces P 0) : Set ℕ := ⋃ E ∈ T.val, (E : Set ℕ)

instance (P : Pieces ℕ) : Finite (nerveFaces P 0) := by
  unfold nerveFaces
  infer_instance

instance (P : Pieces ℕ) : Fintype (nerveFaces P 0) := Fintype.ofFinite _

def vertN (P : Pieces ℕ) : (ℕ → ℚ) →ₗ[ℚ] NerveGroup ℚ P 0 :=
  (Finsupp.linearEquivFunOnFinite ℚ ℚ (nerveFaces P 0)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun T => meas (faceSet T))

theorem vertN_apply (P : Pieces ℕ) (c : ℕ → ℚ) (T : nerveFaces P 0) :
    vertN P c T = meas (faceSet T) c := rfl

theorem face_eq {P : Pieces ℕ} (T : nerveFaces P 0) : ∃ F : ↥P.parts, T.val = {F} :=
  Finset.card_eq_one.mp T.2.1

theorem faceSet_of {P : Pieces ℕ} {T : nerveFaces P 0} {F : ↥P.parts} (h : T.val = {F}) :
    faceSet T = (F : Set ℕ) := by
  unfold faceSet
  rw [h]
  simp

theorem part_eq {P : Pieces ℕ} (E F : ↥P.parts) {x : ℕ} (hE : x ∈ (E : Set ℕ))
    (hF : x ∈ (F : Set ℕ)) : E = F := by
  apply Subtype.ext
  by_contra h
  exact Set.disjoint_left.mp (P.pairwiseDisjoint E.2 F.2 h) hE hF

theorem pullSign_single {I J : Type} [LinearOrder I] [LinearOrder J] (g : I → J) (a : I) :
    pullSign g {a} = 1 := by
  unfold pullSign inversions
  rw [Finset.singleton_product_singleton, Finset.filter_singleton,
    if_neg (fun hh => absurd hh.1 (lt_irrefl _)), Finset.card_empty, pow_zero]

theorem compat {P Q : Pieces ℕ} (h : P ≤ Q) (c : ℕ → ℚ) :
    ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.refine h) 0 (vertN Q c) = vertN P c := by
  classical
  have inj : ∀ T : nerveFaces Q 0, Set.InjOn (NerveArrow.refine h).vertex T.val := by
    intro T a ha b hb _
    obtain ⟨F, hF⟩ := face_eq T
    rw [hF] at ha hb
    simp at ha hb
    rw [ha, hb]
  let img : nerveFaces Q 0 → nerveFaces P 0 := fun T =>
    (NerveArrow.refine h).imageFace T (inj T)
  have imgval : ∀ (T : nerveFaces Q 0) (F : ↥Q.parts), T.val = {F} →
      (img T).val = {Pieces.coarseOf h F} := by
    intro T F hF
    letI := nerveOrder P
    change (NerveArrow.refine h).imageSet T = _
    unfold NerveArrow.imageSet
    rw [hF]
    rfl
  have expand : vertN Q c = ∑ T, Finsupp.single T (meas (faceSet T) c) := by
    conv_lhs => rw [← Finsupp.univ_sum_single (vertN Q c)]
    rfl
  have key : ∀ T : nerveFaces Q 0,
      ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.refine h) 0 (Finsupp.single T (meas (faceSet T) c)) =
        Finsupp.single (img T) (meas (faceSet T) c) := by
    intro T
    letI := nerveOrder Q
    letI := nerveOrder P
    have hs : pullSign (NerveArrow.refine h).vertex T.val = 1 := by
      obtain ⟨F, hF⟩ := face_eq T
      rw [hF]
      exact pullSign_single _ F
    unfold ImplicitAtlas.Full.SA.nerveMap
    rw [Finsupp.linearCombination_single]
    rw [dif_pos (inj T), hs]
    simp [img]
  rw [expand, map_sum, Finset.sum_congr rfl (fun T _ => key T)]
  ext S
  rw [vertN_apply, Finsupp.finset_sum_apply]
  have add : (faceSet S).indicator (1 : ℕ → ℚ) =
      ∑ T ∈ Finset.univ.filter (fun T => img T = S), (faceSet T).indicator 1 := by
    funext x
    rw [Finset.sum_apply]
    obtain ⟨E, hE⟩ := face_eq S
    by_cases hx : x ∈ faceSet S
    · rw [Set.indicator_of_mem hx]
      rw [faceSet_of hE] at hx
      obtain ⟨F, hF, hxF⟩ := Q.covers x
      let T0 : nerveFaces Q 0 :=
        ⟨{⟨F, hF⟩}, Finset.card_singleton _, x, fun G hG => by
          rw [Finset.mem_singleton] at hG
          subst hG
          exact subset_closure hxF⟩
      have hT0 : img T0 = S := by
        apply Subtype.ext
        rw [imgval T0 ⟨F, hF⟩ rfl, hE]
        congr 1
        exact part_eq _ _ (Pieces.subset_coarseOf h ⟨F, hF⟩ hxF) hx
      rw [Finset.sum_eq_single T0]
      · have : x ∈ faceSet T0 := by
          rw [faceSet_of (T := T0) (F := ⟨F, hF⟩) rfl]
          exact hxF
        rw [Set.indicator_of_mem this]
      · intro T _ hne
        apply Set.indicator_of_not_mem
        intro hxT
        obtain ⟨G, hG⟩ := face_eq T
        rw [faceSet_of hG] at hxT
        apply hne
        apply Subtype.ext
        rw [hG]
        show {G} = ({⟨F, hF⟩} : Finset ↥Q.parts)
        rw [part_eq G ⟨F, hF⟩ hxT hxF]
      · intro hn
        exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩)).elim
    · rw [Set.indicator_of_not_mem hx]
      symm
      refine Finset.sum_eq_zero (fun T hT => ?_)
      apply Set.indicator_of_not_mem
      intro hxT
      obtain ⟨G, hG⟩ := face_eq T
      rw [faceSet_of hG] at hxT
      have himg := (Finset.mem_filter.mp hT).2
      apply hx
      rw [← himg, faceSet_of (imgval T G hG)]
      exact Pieces.subset_coarseOf h G hxT
  have hm : meas (faceSet S) c =
      ∑ T ∈ Finset.univ.filter (fun T => img T = S), meas (faceSet T) c := by
    unfold meas
    rw [add, map_sum, map_sum, LinearMap.sum_apply]
  rw [hm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finsupp.single_apply]

abbrev Sys : InverseComplex ℚ (Pieces ℕ) := nerveSystem ℚ ℕ

def vertL (P : Pieces ℕ) : (ℕ → ℚ) →ₗ[ℚ] (Sys.obj P).X (0 - ((0:ℕ):ℤ)) := vertN P

theorem step_vert {P Q : Pieces ℕ} (h : P ≤ Q) (c : ℕ → ℚ) :
    (Sys.step h).f (0 - ((0:ℕ):ℤ)) (vertL Q c) = vertL P c := by
  have e := nerveChainMap_apply ℚ (NerveArrow.refine h) 0 (vertN Q c)
  exact e.trans (compat h c)

def col0 : (ℕ → ℚ) →ₗ[ℚ] Sys.Column 0 (0 - ((0:ℕ):ℤ)) :=
  LinearMap.pi (fun σ => vertL (σ 0))

def Zq : (q : ℕ) → (ℕ → ℚ) →ₗ[ℚ] Sys.Column q (0 - (q:ℤ))
  | 0 => col0
  | _+1 => 0

def Z : (ℕ → ℚ) →ₗ[ℚ] Sys.Total 0 := LinearMap.pi Zq

theorem hStep_zero (q : ℕ) {i j : ℤ} (e : i = j) (y : Sys.Column q i)
    (h : Sys.horizontal q i y = 0) : Sys.hStep q e y = 0 := by
  subst e
  exact h

theorem horizontal_col0 (c : ℕ → ℚ) :
    Sys.horizontal 0 (0 - ((0:ℕ):ℤ)) (col0 c) = 0 := by
  funext σ
  change (∑ k : Fin 2, (-1 : ℚ)^k.val •
    (Sys.step (first_le_face σ k)).f (0 - ((0:ℕ):ℤ))
      (vertL ((faceChain σ k) 0) c)) = 0
  rw [Finset.sum_congr rfl (fun k _ => by
    rw [step_vert (first_le_face σ k) c])]
  rw [Fin.sum_univ_two]
  simp

theorem cocycle (c : ℕ → ℚ) : Sys.totalD 0 (Z c) = 0 := by
  have h1 : Sys.internal 0 (Z c) = 0 := by
    funext q
    rw [InverseComplex.internal_apply]
    cases q with
    | zero =>
      funext σ
      have : Subsingleton ((Sys.obj (σ 0)).X (0 + 1 - ((0:ℕ):ℤ))) :=
        nerveComplex_positive ℚ (σ 0) _ (by norm_num)
      exact Subsingleton.elim _ _
    | succ m =>
      change Sys.vertical (m+1) _ _ 0 = 0
      exact map_zero _
  have h2 : Sys.nerve 0 (Z c) = 0 := by
    funext q
    cases q with
    | zero => rfl
    | succ m =>
      rw [InverseComplex.nerve_succ]
      cases m with
      | zero => exact hStep_zero 0 _ _ (horizontal_col0 c)
      | succ m =>
        change Sys.hStep (m+1) _ 0 = 0
        exact map_zero _
  unfold InverseComplex.totalD
  rw [LinearMap.add_apply, h1, h2, add_zero]

theorem faces_empty (P : Pieces ℕ) (p : ℕ) : IsEmpty (nerveFaces P (p+1)) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨x, hx⟩ := T.2.2
  have h1 : 1 < T.val.card := by
    rw [T.2.1]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  have xa := hx a ha
  have xb := hx b hb
  rw [closure_discrete] at xa xb
  exact hab (part_eq a b xa xb)

theorem total_neg_one : Subsingleton (Sys.Total (-1)) := by
  refine ⟨fun x y => ?_⟩
  funext q σ
  have : Subsingleton ((Sys.obj (σ 0)).X (-1 - (q:ℤ))) := by
    have e : (-1 - (q:ℤ)) = -((q+1 : ℕ) : ℤ) := by omega
    rw [e]
    have := faces_empty (σ 0) q
    have : Subsingleton (NerveGroup ℚ (σ 0) (q+1)) :=
      ⟨fun a b => Finsupp.ext fun t => isEmptyElim t⟩
    exact (nerveCoordinates ℚ (σ 0) (q+1)).toEquiv.subsingleton
  exact Subsingleton.elim _ _

abbrev C : CochainComplex (ModuleCat.{0} ℚ) ℤ := derivedLimit Sys

def kMap : ModuleCat.of ℚ (ℕ → ℚ) ⟶ C.X 0 := ModuleCat.ofHom Z

theorem kMap_d : kMap ≫ C.d 0 1 = 0 := by
  have e : C.d 0 1 = ModuleCat.ofHom (Sys.totalD 0) := CochainComplex.of_d _ _ _ 0
  rw [e]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun c => cocycle c

theorem d_in : C.d (-1) 0 = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have : Subsingleton (C.X (-1)) := total_neg_one
  rw [Subsingleton.elim x 0, map_zero, map_zero]

def φ : ModuleCat.of ℚ (ℕ → ℚ) ⟶ C.homology 0 :=
  C.liftCycles kMap 1 (by simp) kMap_d ≫ C.homologyπ 0

def sing (n : ℕ) : Pieces ℕ where
  parts := by
    classical
    exact {{n}, {n}ᶜ}
  pairwiseDisjoint := by
    intro E hE F hF hne
    simp at hE hF
    rcases hE with rfl | rfl <;> rcases hF with rfl | rfl
    · exact (hne rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hne rfl).elim
  covers x := by
    by_cases h : x = n
    · exact ⟨{n}, by simp, h⟩
    · exact ⟨{n}ᶜ, by simp, h⟩

theorem φ_injective : Function.Injective φ := by
  intro c c' h
  have hiso : IsIso (C.homologyπ 0) := C.isIso_homologyπ (-1) 0 (by simp) d_in
  have hinj : Function.Injective (C.homologyπ 0) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h1 := hinj h
  have h2 := congrArg (C.iCycles 0) h1
  have key : ∀ a, C.iCycles 0 (C.liftCycles kMap 1 (by simp) kMap_d a) = Z a := by
    intro a
    exact CategoryTheory.congr_fun (C.liftCycles_i kMap 1 (by simp) kMap_d) a
  replace h2 : Z c = Z c' := (key c).symm.trans (h2.trans (key c'))
  funext n
  have hm : ({n} : Set ℕ) ∈ (sing n).parts := by
    simp [sing]
  let T : nerveFaces (sing n) 0 :=
    ⟨{⟨{n}, hm⟩}, Finset.card_singleton _, n, fun G hG => by
      rw [Finset.mem_singleton] at hG
      subst hG
      exact subset_closure rfl⟩
  let σ : Fin 1 →o Pieces ℕ := ⟨fun _ => sing n, fun _ _ _ => le_refl _⟩
  have h3 : vertN (sing n) c = vertN (sing n) c' := congrFun (congrFun h2 0) σ
  have h4 := congrArg (fun v : NerveGroup ℚ (sing n) 0 => v T) h3
  simp only [vertN_apply] at h4
  rw [faceSet_of (T := T) (F := ⟨{n}, hm⟩) rfl] at h4
  change meas {n} c = meas {n} c' at h4
  rwa [meas_single, meas_single] at h4

/-! ### 3. Singular H₀ of ℕ is countable -/

theorem singular_countable : Countable (singularH ℚ ℕ 0) := by
  let D := singularChainComplex ℚ ℕ
  have hpt : Subsingleton (SimplexCategory.toTop.obj (SimplexCategory.mk 0)) := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have key : ∀ c : SimplexCategory.toTop.obj (SimplexCategory.mk 0), c.1 (0 : Fin 1) = 1 :=
      fun c => by
        have h : ∑ j : Fin 1, c.1 j = 1 := c.2
        rwa [Fin.sum_univ_one] at h
    exact (key a).trans (key b).symm
  have hX : Countable (D.X 0) := by
    let A := (TopCat.toSSet.obj (TopCat.of ℕ)).obj (Opposite.op (SimplexCategory.mk 0))
    have hA : Countable A := by
      change Countable (SimplexCategory.toTop.obj (SimplexCategory.mk 0) ⟶ TopCat.of ℕ)
      by_cases hne : Nonempty (SimplexCategory.toTop.obj (SimplexCategory.mk 0))
      · obtain ⟨p⟩ := hne
        refine Function.Injective.countable (β := ℕ) (f := fun g => g p) (fun g g' hg => ?_)
        ext q
        rw [Subsingleton.elim q p]
        exact hg
      · have : IsEmpty (SimplexCategory.toTop.obj (SimplexCategory.mk 0)) :=
          not_nonempty_iff.1 hne
        have : Subsingleton (SimplexCategory.toTop.obj (SimplexCategory.mk 0) ⟶ TopCat.of ℕ) :=
          ⟨fun g g' => by
            ext q
            exact isEmptyElim q⟩
        infer_instance
    change Countable (A →₀ ℚ)
    infer_instance
  have hc : Countable (D.cycles 0) :=
    Function.Injective.countable (f := D.iCycles 0)
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Function.Surjective.countable (f := D.homologyπ 0)
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

theorem not_finiteCW : ¬ SteenrodFiniteCWStatement ℚ := by
  intro h
  obtain ⟨e⟩ := h ℕ isFiniteCW 0
  have h1 := singular_countable
  have h2 : Countable (SteenrodH ℚ ℕ ((0:ℕ):ℤ)) := e.injective.countable
  have h3 : Countable (C.homology 0) := h2
  have h4 : Countable (ℕ → ℚ) := φ_injective.countable
  have h5 : Countable (Set ℕ) := by
    refine Function.Injective.countable (β := ℕ → ℚ) (f := fun s => s.indicator 1) ?_
    intro s t hst
    ext x
    have := congrFun hst x
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht] at this ⊢
  obtain ⟨g, hg⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective g hg

theorem not_XT3_STEENROD : ¬ ImplicitAtlas.Full.SA.SteenrodAndComparison :=
  fun h => not_finiteCW h.1.2.2

#print axioms not_XT3_STEENROD

theorem not_projectTheorem : ¬ ImplicitAtlas.Full.XP.ProjectTheorem :=
  fun H => not_XT3_STEENROD (ImplicitAtlas.Full.XP.ProjectTheorem.steenrod H)

#print axioms not_projectTheorem

end XT3Counter

end
