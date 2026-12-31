import ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Sheaf
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Normal

/-!
Pardon, arXiv:1309.2370v6, Definition 4.1.3. Local orientability, equivariance and normal
compatibility of the identification induced on an open restriction of an atlas. A normal model
of the small atlas is pushed to a normal model of the large one.
-/

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom obsAbstract)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (chartNat mapsTo_homeo)
open ImplicitAtlas.Full.HA.Impl.LocalCross (mapsTo_punctured)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata (pbSystem pbFib)

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ### Pushing the inverse point product along a map of local product charts -/

theorem chartPush {R : Type} [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    (exA exB : HA.PointExcision R)
    {Z Z' B B' F F' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace F] [T2Space Z] [T2Space Z'] [T2Space B]
    [T2Space B'] [T2Space F] [Zero F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : PartialHomeomorph Z (B × F)) (e' : PartialHomeomorph Z' (B' × F'))
    (φ : C(Z, Z')) (ψ : C(B, B')) (ρ : F ≃ₜ F') (hψ : Function.Injective ψ) (hρ0 : ρ 0 = 0)
    (z : Z) (hz : z ∈ e.source) (y : B) (hez : e z = (y, 0))
    (z' : Z') (hφz : φ z = z') (hz' : z' ∈ e'.source) (y' : B') (hψy : ψ y = y')
    (hez' : e' z' = (y', 0))
    (hcompat : ∀ w ∈ e.source, φ w ∈ e'.source → e' (φ w) = (ψ (e w).1, ρ (e w).2))
    (p m n p' m' n' : ℕ) (hp : p = m + n) (hp' : p' = m' + n') (ep : p = p') (em : m = m')
    (en : n = n')
    (hb : Function.Bijective (HA.pointCross R l y (0 : F) m n))
    (hb' : Function.Bijective (HA.pointCross R l y' (0 : F') m' n'))
    (hφ : Set.MapsTo φ {z}ᶜ {z'}ᶜ) (hψm : Set.MapsTo ψ {y}ᶜ {y'}ᶜ)
    (hρm : Set.MapsTo (⟨ρ, ρ.continuous⟩ : C(F, F')) {(0 : F)}ᶜ {(0 : F')}ᶜ)
    (a : HA.pointH R y m) (a' : HA.pointH R y' m') (ha : HEq a' (HA.pointMap R y y' m ψ hψm a))
    (b : HA.pointH R (0 : F) n) (b' : HA.pointH R (0 : F') n')
    (hbb : HEq b' (HA.pointMap R (0 : F) (0 : F') n ⟨ρ, ρ.continuous⟩ hρm b)) :
    HEq (HA.pointMap R z z' p φ hφ
          ((HA.pointTransport R exB e z hz p).symm
            ((GA.NormalProduct.inverseCross R l (e z) y 0 hez p m n hp hb).symm (a ⊗ₜ[R] b))))
      ((HA.pointTransport R exA e' z' hz' p').symm
          ((GA.NormalProduct.inverseCross R l (e' z') y' 0 hez' p' m' n' hp' hb').symm
            (a' ⊗ₜ[R] b'))) := by
  subst em en ep
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hbb
  let k : (B × F) ≃ₜ (B × F') := Homeomorph.prodCongr (Homeomorph.refl B) ρ
  let e1 : PartialHomeomorph Z (B × F') := e.transHomeomorph k
  have hz1 : z ∈ e1.source := hz
  have hez1 : e1 z = (y, 0) := by
    show ((e z).1, ρ (e z).2) = (y, 0)
    rw [hez]
    exact Prod.ext rfl hρ0
  have hbρ : Function.Bijective (HA.pointCross R l y (0 : F') m n) :=
    (HA.Impl.LocalCross.pointCross_bijective_iff R l y (0 : F) y (0 : F') (ContinuousMap.id B)
      ⟨ρ, ρ.continuous⟩ IsOpenEmbedding.id ρ.isOpenEmbedding rfl hρ0 m n).1 hb
  have hmZ : Set.MapsTo (⟨Homeomorph.refl Z, (Homeomorph.refl Z).continuous⟩ : C(Z, Z))
      {z}ᶜ {z}ᶜ := fun _ h => h
  have hmB : Set.MapsTo (⟨Homeomorph.refl B, (Homeomorph.refl B).continuous⟩ : C(B, B))
      {y}ᶜ {y}ᶜ := fun _ h => h
  have h1 := chartNat (R := R) l exA exB (Homeomorph.refl Z) (Homeomorph.refl B) ρ e e1
    (fun _ => Iff.rfl) (fun _ _ => rfl) z z rfl hz hz1 y y 0 0 rfl hρ0 hez hez1 p m n p m n hp
    hp rfl rfl rfl hb hbρ hmZ hmB hρm a a
    (heq_of_eq (GA.Impl.ComparisonComp.cc_pointMap_id R y m
      ⟨Homeomorph.refl B, (Homeomorph.refl B).continuous⟩ (fun _ => rfl) hmB a).symm)
    b (HA.pointMap R (0 : F) (0 : F') n ⟨ρ, ρ.continuous⟩ hρm b) HEq.rfl
  rw [GA.Impl.ComparisonComp.cc_pointMap_id R z p
    ⟨Homeomorph.refl Z, (Homeomorph.refl Z).continuous⟩ (fun _ => rfl) hmZ] at h1
  have hid : Set.MapsTo (ContinuousMap.id F') {(0 : F')}ᶜ {(0 : F')}ᶜ := fun _ h => h
  have h2 := GA.Impl.ComparisonModel.cm_cross_square R exA l e1 e' φ ψ (ContinuousMap.id F') hψ
    (fun _ _ h => h) rfl z hz1 y hez1 z' hφz hz' y' hψy hez'
    (fun w hw hw' => congrArg Prod.snd (hcompat w hw hw'))
    (fun w hw hw' _ => congrArg Prod.fst (hcompat w hw hw'))
    p m n hp hbρ hb' hφ hψm hid a (HA.pointMap R (0 : F) (0 : F') n ⟨ρ, ρ.continuous⟩ hρm b)
  rw [GA.Impl.ComparisonComp.cc_pointMap_id R (0 : F') n (ContinuousMap.id F') (fun _ => rfl)
    hid] at h2
  rw [eq_of_heq h1]
  exact heq_of_eq h2

/-! ### The restriction -/

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X₀]
  [CompactSpace X₀] [T2Space X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
  {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀} {r : ι₀ ≃ ι} {j : X₀ → X}
  {V : ∀ I, Set (M.charts.space I)} (H : GA.OpenRestriction M r N.toPre j V)

theorem act_fixed (I : Finset ι₀) (c : GA.Gamma N.lab I) (y : N.charts.space I)
    (hc : N.charts.act I c y = y) :
    M.charts.act (I.image r) (gph H (memI I) c) (H.e I y) = H.e I y := by
  have h1 : H.e I (N.charts.act I c y) =
      M.charts.act (I.image r) (gph H (memI I) c) (H.e I y) :=
    H.act I c (gph H (memI I) c) (fun a => gph_heq H (memI I) c a) y
  rw [hc] at h1
  exact h1.symm

theorem coord_eq (J : Finset ι₀) (a : ↥J) (w : N.charts.space J) :
    M.charts.coord (J.image r) ⟨r a.1, Finset.mem_image_of_mem r a.2⟩ (H.e J w) =
      eps H a.1 (N.charts.coord J a w) :=
  eq_of_heq ((H.coord J a w).trans (eps_heq H a.1 _).symm)

theorem extraZero_iff (I J : Finset ι₀) (w : N.charts.space J) :
    w ∈ GA.extraZero N.charts I J ↔
      H.e J w ∈ GA.extraZero M.charts (I.image r) (J.image r) := by
  constructor
  · intro hw b hb
    obtain ⟨c, hc⟩ := b
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.1 hc
    have haI : a ∉ I := fun ha => hb (Finset.mem_image_of_mem r ha)
    rw [coord_eq H J ⟨a, haJ⟩ w, hw ⟨a, haJ⟩ haI, map_zero]
  · intro hw a ha
    have h1 := hw ⟨r a.1, Finset.mem_image_of_mem r a.2⟩
      (fun h => ha ((r.injective.mem_finset_image).1 h))
    rw [coord_eq H J a w] at h1
    exact (eps H a.1).injective (h1.trans (map_zero (eps H a.1)).symm)

/-! ### Local orientability and equivariance -/

variable (hd : d₀ = d)

include H hd in
theorem orientable_restrict {R : Type} [CommRing R] (hlo : GA.LocallyOrientableOver M R) :
    GA.LocallyOrientableOver N R := by
  intro I x hx c hc f
  have hx' : (chi H I x).val ∈ GA.extraZero M.charts ∅ (I.image r) := by
    have h1 := (extraZero_iff H ∅ I x.val).1 hx
    rwa [Finset.image_empty] at h1
  have hc' : M.charts.act (I.image r) (gph H (memI I) c) (chi H I x).val = (chi H I x).val :=
    act_fixed H I c x.val hc
  let f' : GA.ObsLine M.lab (I.image r) R ⟶ GA.chartLine M (I.image r) (chi H I x) R :=
    ModuleCat.ofHom ((chartEq H hd I x).toLinearMap ∘ₗ f.hom ∘ₗ
      (obsEq (R := R) H (memI I)).symm.toLinearMap)
  have key := hlo (I.image r) (chi H I x) hx' (gph H (memI I) c) hc' f'
  have hf' : ∀ w : GA.ObsLine N.lab I R,
      f'.hom (obsEq H (memI I) w) = chartEq H hd I x (f.hom w) := by
    intro w
    change chartEq H hd I x (f.hom ((obsEq H (memI I)).symm (obsEq H (memI I) w))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have k := congrArg (fun m => m.hom (obsEq (R := R) H (memI I) w)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
  rw [← obsEq_action H (memI I) c w, hf', hf'] at k
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  apply (chartEq (R := R) H hd I x).injective
  rw [chartEq_action H hd I x c hc hc']
  exact k

section Equivariant

variable (hj : IsOpenEmbedding j) {R : Type} [CommRing R] (O : GA.OrientationSystem X R)
  (e : GA.OrientationIdentification M R O)

theorem ident_congr_point {J : Finset ι} (x : X) (y1 y2 : M.Regular J) (hy : y1 = y2)
    (p1 : GA.Foot M.transitions ∅ J y1.val (M.base x))
    (p2 : GA.Foot M.transitions ∅ J y2.val (M.base x)) (v : O.fiber x)
    (w : GA.ObsLine M.lab J R) :
    HEq (e J x y1 p1 v w) (e J x y2 p2 v w) := by
  subst hy
  rfl

theorem equivariant_ident (he : GA.EquivariantIdentification M R O e) :
    GA.EquivariantIdentification N R (pbSystem O j hj.continuous) (ident H hd hj O e) := by
  constructor
  · intro I x y p c p' v w
    apply (chartEq H hd I (N.regularAct I c y)).injective
    rw [chartEq_ident, obsEq_action]
    have h1 := chartEq_transport H hd I y c (ident H hd hj O e I x y p v w)
    rw [chartEq_ident] at h1
    have hact := chi_act H I c y
    have p'' : GA.Foot M.transitions ∅ (I.image r)
        (M.regularAct (I.image r) (gph H (memI I) c) (chi H I y)).val (M.base (j x)) := by
      rw [← hact]
      exact footPush H I x _ p'
    have h2 := he.1 (I.image r) (j x) (chi H I y) (footPush H I x y p)
      (gph H (memI I) c) p'' (pbFib O j hj.continuous x v) (obsEq H (memI I) w)
    apply eq_of_heq
    refine (ident_congr_point O e (j x) _ _ hact _ p'' _ _).trans ?_
    exact (heq_of_eq h2).trans h1.symm
  · intro I x y p c hc v w
    have hc' : M.charts.act (I.image r) (gph H (memI I) c) (chi H I y).val = (chi H I y).val :=
      act_fixed H I c y.val hc
    apply (chartEq H hd I y).injective
    rw [chartEq_ident, chartEq_action H hd I y c hc hc', chartEq_ident, obsEq_action]
    exact he.2 (I.image r) (j x) (chi H I y) (footPush H I x y p) (gph H (memI I) c) hc'
      (pbFib O j hj.continuous x v) (obsEq H (memI I) w)

end Equivariant

/-! ### Normal models -/

omit [CompactSpace X] [T2Space X] [CompactSpace X₀] [T2Space X₀] in
theorem memN (I J : Finset ι₀) : ∀ a, a ∈ J \ I ↔ r a ∈ J.image r \ I.image r := fun a => by
  rw [Finset.mem_sdiff, Finset.mem_sdiff, r.injective.mem_finset_image,
    r.injective.mem_finset_image]

theorem coordinates_natural {I J : Finset ι₀} (hIJ : I ⊆ J) (w : GA.E N.lab J) :
    GA.NormalProduct.coordinates M.lab (Finset.image_subset_image (f := r) hIJ)
        (phi H (memI J) w) =
      (phi H (memI I) (GA.NormalProduct.coordinates N.lab hIJ w).1,
        phi H (memN I J) (GA.NormalProduct.coordinates N.lab hIJ w).2) := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨a, rfl⟩ := (idx (memI (r := r) I)).surjective b
    exact (phi_apply H (memI J) w ⟨a.1, hIJ a.2⟩).trans
      (phi_apply H (memI I) (GA.NormalProduct.coordinates N.lab hIJ w).1 a).symm
  · obtain ⟨a, rfl⟩ := (idx (memN (r := r) I J)).surjective b
    exact (phi_apply H (memI J) w ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩).trans
      (phi_apply H (memN I J) (GA.NormalProduct.coordinates N.lab hIJ w).2 a).symm

theorem added_natural (I J : Finset ι₀) (z : N.charts.space J) :
    phi H (memN I J) (GA.added N.charts I J z) =
      GA.added M.charts (I.image r) (J.image r) (H.e J z) := by
  funext b
  obtain ⟨a, rfl⟩ := (idx (memN (r := r) I J)).surjective b
  rw [phi_apply]
  apply eq_of_heq
  exact (eps_heq H a.1 _).trans (H.coord J ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩ z).symm

/-- A normal model of the small atlas, pushed to the large atlas. -/
def pushModel {I J : Finset ι₀} (hIJ : I ⊆ J) {y : N.Regular I} {z : N.Regular J}
    (pA : GA.Foot M.transitions (I.image r) (J.image r) (chi H J z).val (chi H I y).val)
    (c : GA.NormalModel N I J y z) :
    GA.NormalModel M (I.image r) (J.image r) (chi H I y) (chi H J z) :=
  haveI : Nonempty (N.Regular J) := ⟨z⟩
  haveI : Nonempty (N.Regular I) := ⟨y⟩
  let eJ := IsOpenEmbedding.toPartialHomeomorph _ (chi_open H J)
  let eI := IsOpenEmbedding.toPartialHomeomorph _ (chi_open H I)
  let k : PartialHomeomorph (M.Regular (J.image r))
      (M.Regular (I.image r) × GA.E M.lab (J.image r \ I.image r)) :=
    eJ.symm.trans (c.chart.trans (eI.prod (phi H (memN I J)).toPartialHomeomorph))
  have hsrc : ∀ w, w ∈ k.source → ∃ z' ∈ c.chart.source, chi H J z' = w := by
    intro w hw
    exact ⟨eJ.symm w, hw.2.1, eJ.right_inv hw.1⟩
  have hmem : ∀ z' ∈ c.chart.source, chi H J z' ∈ k.source := by
    intro z' hz'
    have e1 : eJ.symm (chi H J z') = z' := eJ.left_inv (Set.mem_univ _)
    refine ⟨eJ.map_source (Set.mem_univ z'), ?_, ?_⟩
    · show eJ.symm (chi H J z') ∈ c.chart.source
      rw [e1]
      exact hz'
    · exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hval : ∀ z' : N.Regular J,
      k (chi H J z') = (chi H I (c.chart z').1, phi H (memN I J) (c.chart z').2) := by
    intro z'
    have e1 : eJ.symm (chi H J z') = z' := eJ.left_inv (Set.mem_univ _)
    change (eI (c.chart (eJ.symm (chi H J z'))).1,
      phi H (memN I J) (c.chart (eJ.symm (chi H J z'))).2) = _
    rw [e1]
    rfl
  { projection := (M.lifts (I.image r) (J.image r) (Finset.image_subset_image hIJ)
      (chi H J z).val (chi H I y).val pA (chi H I y).property).2.1
    chart := k
    atSource := hmem z c.atSource
    atPoint := by
      rw [hval, c.atPoint]
      exact Prod.ext rfl (phi_zero H _)
    normal := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      show phi H (memN I J) (c.chart z').2 =
        GA.added M.charts (I.image r) (J.image r) (H.e J z'.val)
      rw [c.normal z' hz', added_natural]
    slice := by
      intro w hw h0
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      have h0' : z'.val ∈ GA.extraZero N.charts I J := (extraZero_iff H I J z'.val).2 h0
      exact (H.foot_iff I J z'.val (c.chart z').1.val).1 (c.slice z' hz' h0')
    boundary := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact (H.bd J z'.val).symm.trans ((c.boundary z' hz').trans (H.bd I (c.chart z').1.val)) }

theorem pushModel_apply {I J : Finset ι₀} (hIJ : I ⊆ J) {y : N.Regular I} {z : N.Regular J}
    (pA : GA.Foot M.transitions (I.image r) (J.image r) (chi H J z).val (chi H I y).val)
    (c : GA.NormalModel N I J y z) (w : N.Regular J) :
    (pushModel H hIJ pA c).chart (chi H J w) =
      (chi H I (c.chart w).1, phi H (memN I J) (c.chart w).2) := by
  haveI : Nonempty (N.Regular J) := ⟨z⟩
  haveI : Nonempty (N.Regular I) := ⟨y⟩
  have e1 : (IsOpenEmbedding.toPartialHomeomorph _ (chi_open H J)).symm (chi H J w) = w :=
    (IsOpenEmbedding.toPartialHomeomorph _ (chi_open H J)).left_inv (Set.mem_univ _)
  change (IsOpenEmbedding.toPartialHomeomorph _ (chi_open H I)
      (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (chi_open H J)).symm (chi H J w))).1,
    phi H (memN I J) (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (chi_open H J)).symm
      (chi H J w))).2) = _
  rw [e1]
  rfl

/-! ### Naturality of the two decompositions -/

variable {R : Type} [CommRing R]

theorem obs_natural (uA : GA.NormalProductLaws M R) (uB : GA.NormalProductLaws N R)
    {I J : Finset ι₀} (hIJ : I ⊆ J) (o : GA.ObsLine N.lab J R) :
    GA.obsDecomposition M R uA (I.image r) (J.image r) (Finset.image_subset_image hIJ)
        (obsEq H (memI J) o) =
      TensorProduct.map (obsEq (R := R) H (memI I)).toLinearMap
        (obsEq (R := R) H (memN I J)).toLinearMap
        (GA.obsDecomposition N R uB I J hIJ o) := by
  unfold GA.obsDecomposition
  simp only [LinearEquiv.trans_apply]
  exact obsAbstract (R := R) uA.leibniz
    (GA.NormalProduct.coordinates N.lab hIJ)
    (GA.NormalProduct.coordinates M.lab (Finset.image_subset_image hIJ))
    (phi H (memI J)) (phi H (memI I)) (phi H (memN I J))
    (fun w => coordinates_natural H hIJ w) 0 0 0 0 0 0
    (GA.NormalProduct.coordinates_zero _ hIJ)
    (GA.NormalProduct.coordinates_zero _ (Finset.image_subset_image hIJ))
    (phi_zero H (memI J)) (phi_zero H (memI I)) (phi_zero H (memN I J))
    (GA.dimE N.lab J) (GA.dimE N.lab I) (GA.dimE N.lab (J \ I))
    (GA.dimE M.lab (J.image r)) (GA.dimE M.lab (I.image r))
    (GA.dimE M.lab (J.image r \ I.image r))
    (GA.NormalProduct.sum_dim _ hIJ)
    (GA.NormalProduct.sum_dim _ (Finset.image_subset_image hIJ))
    (dim_eq H (memI J)) (dim_eq H (memI I)) (dim_eq H (memN I J))
    (uB.obs I J hIJ) (uA.obs _ _ (Finset.image_subset_image hIJ))
    (obsEq (R := R) H (memI J)).toLinearMap (obsEq (R := R) H (memI I)).toLinearMap
    (obsEq (R := R) H (memN I J)).toLinearMap
    (mapsTo_homeo _ _ _ (phi_zero H (memI J))) (mapsTo_homeo _ _ _ (phi_zero H (memI I)))
    (mapsTo_homeo _ _ _ (phi_zero H (memN I J)))
    (fun a => obsEq_heq H (memI J) a) (fun a => obsEq_heq H (memI I) a)
    (fun a => obsEq_heq H (memN I J) a) o

theorem chart_natural (uA : GA.NormalProductLaws M R) (uB : GA.NormalProductLaws N R)
    {I J : Finset ι₀} (hIJ : I ⊆ J) (y : N.Regular I) (z : N.Regular J)
    (pB : GA.Foot N.transitions I J z.val y.val)
    (pA : GA.Foot M.transitions (I.image r) (J.image r) (chi H J z).val (chi H I y).val)
    (c : GA.NormalModel N I J y z)
    (a : GA.chartLine N I y R) (b : GA.ObsLine N.lab (J \ I) R) :
    chartEq H hd J z ((GA.chartDecomposition N R uB I J hIJ y z pB c).symm (a ⊗ₜ[R] b)) =
      (GA.chartDecomposition M R uA (I.image r) (J.image r) (Finset.image_subset_image hIJ)
          (chi H I y) (chi H J z) pA (pushModel H hIJ pA c)).symm
        (chartEq H hd I y a ⊗ₜ[R] obsEq H (memN I J) b) := by
  apply eq_of_heq
  have hbd : z.val ∈ N.charts.bd J ↔ y.val ∈ N.charts.bd I := by
    have h := c.boundary z c.atSource
    rw [c.atPoint] at h
    exact h
  by_cases hy : y.val ∈ N.charts.bd I
  · have hz : z.val ∈ N.charts.bd J := hbd.2 hy
    have hy' : (chi H I y).val ∈ M.charts.bd (I.image r) := (chi_bd H I y).1 hy
    have hz' : (chi H J z).val ∈ M.charts.bd (J.image r) := (chi_bd H J z).1 hz
    have heA : (⟨chi H J z, hz'⟩ : GA.BoundaryRegular M (J.image r)) ∈
        ((pushModel H hIJ pA c).edgeAt hz').source :=
      ((pushModel H hIJ pA c).edgeAtSource hz' _).2 (pushModel H hIJ pA c).atSource
    have hqA : ((pushModel H hIJ pA c).edgeAt hz') ⟨chi H J z, hz'⟩ =
        ((⟨chi H I y, hy'⟩ : GA.BoundaryRegular M (I.image r)),
          (0 : GA.E M.lab (J.image r \ I.image r))) := by
      have eq := ((pushModel H hIJ pA c).edgeAtEq hz' _ heA).trans (pushModel H hIJ pA c).atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    have heB : (⟨z, hz⟩ : GA.BoundaryRegular N J) ∈ (c.edgeAt hz).source :=
      (c.edgeAtSource hz _).2 c.atSource
    have hqB : (c.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : GA.BoundaryRegular N I), (0 : GA.E N.lab (J \ I))) := by
      have eq := (c.edgeAtEq hz _ heB).trans c.atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    refine (chartEq_heq_bd H hd J z hz _).trans ?_
    rw [GA.Impl.BoundaryExact.chartDecomposition_symm_boundary N R uB I J hIJ y z pB c hy hz
        heB hqB (GA.Impl.BoundaryExact.regDim_split_boundary _ I J hIJ y hy),
      GA.Impl.BoundaryExact.chartDecomposition_symm_boundary M R uA _ _ _ _ _ pA
        (pushModel H hIJ pA c) hy' hz' heA hqA
        (GA.Impl.BoundaryExact.regDim_split_boundary _ _ _ (Finset.image_subset_image hIJ)
          _ hy')]
    erw [GA.Impl.BoundaryExact.eqToHom_cancel]
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    have hcompat : ∀ w ∈ (c.edgeAt hz).source,
        beta H J w ∈ ((pushModel H hIJ pA c).edgeAt hz').source →
        ((pushModel H hIJ pA c).edgeAt hz') (beta H J w) =
          (beta H I ((c.edgeAt hz) w).1, phi H (memN I J) ((c.edgeAt hz) w).2) := by
      intro w hw hw'
      have e1 := c.edgeAtEq hz w hw
      have e2 := ((pushModel H hIJ pA c).edgeAtEq hz' _ hw').trans
        (pushModel_apply H hIJ pA c w.val)
      obtain ⟨e21, e22⟩ := Prod.mk.inj e2
      obtain ⟨e11, e12⟩ := Prod.mk.inj (e1.trans (rfl : c.chart w.val =
        ((c.chart w.val).1, (c.chart w.val).2)))
      refine Prod.ext (Subtype.ext ?_) (e22.trans (congrArg (phi H (memN I J)) e12.symm))
      exact e21.trans (congrArg (chi H I) e11.symm)
    exact chartPush (R := R) uA.leibniz uA.excision uB.excision (c.edgeAt hz)
      ((pushModel H hIJ pA c).edgeAt hz') (beta H J) (beta H I) (phi H (memN I J))
      (beta_open H I).injective (phi_zero H _) ⟨z, hz⟩ heB ⟨y, hy⟩ hqB ⟨chi H J z, hz'⟩ rfl
      heA ⟨chi H I y, hy'⟩ rfl hqA hcompat
      (GA.regDim N J - 1) (GA.regDim N I - 1) (GA.dimE N.lab (J \ I))
      (GA.regDim M (J.image r) - 1) (GA.regDim M (I.image r) - 1)
      (GA.dimE M.lab (J.image r \ I.image r))
      (GA.Impl.BoundaryExact.regDim_split_boundary _ I J hIJ y hy)
      (GA.Impl.BoundaryExact.regDim_split_boundary _ _ _ (Finset.image_subset_image hIJ) _ hy')
      (congrArg (· - 1) (regDim_img H hd J)) (congrArg (· - 1) (regDim_img H hd I))
      (dim_eq H (memN I J)) (uB.boundary I J hIJ y z pB c hy)
      (uA.boundary _ _ (Finset.image_subset_image hIJ) _ _ pA (pushModel H hIJ pA c) hy')
      (mapsTo_punctured _ (beta_open H J).injective _ _ rfl)
      (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
      (mapsTo_homeo _ _ _ (phi_zero H (memN I J))) _ _
      ((heq_eqToHom _ _).trans (chartEq_heq_bd H hd I y hy a))
      b _ (obsEq_heq H (memN I J) b)
  · have hz : z.val ∉ N.charts.bd J := fun hz => hy (hbd.1 hz)
    have hy' : (chi H I y).val ∉ M.charts.bd (I.image r) := mt (chi_bd H I y).2 hy
    have hz' : (chi H J z).val ∉ M.charts.bd (J.image r) := mt (chi_bd H J z).2 hz
    refine (chartEq_heq_int H hd J z hz _).trans ?_
    rw [GA.Impl.BoundaryExact.chartDecomposition_symm_interior N R uB I J hIJ y z pB c hy hz
        (GA.Impl.BoundaryExact.regDim_split _ I J hIJ y),
      GA.Impl.BoundaryExact.chartDecomposition_symm_interior M R uA _ _ _ _ _ pA
        (pushModel H hIJ pA c) hy' hz'
        (GA.Impl.BoundaryExact.regDim_split _ _ _ (Finset.image_subset_image hIJ) (chi H I y))]
    erw [GA.Impl.BoundaryExact.eqToHom_cancel]
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    exact chartPush (R := R) uA.leibniz uA.excision uB.excision c.chart
      (pushModel H hIJ pA c).chart (chi H J) (chi H I) (phi H (memN I J))
      (chi_open H I).injective (phi_zero H _) z c.atSource y c.atPoint (chi H J z) rfl
      (pushModel H hIJ pA c).atSource (chi H I y) rfl (pushModel H hIJ pA c).atPoint
      (fun w _ _ => pushModel_apply H hIJ pA c w)
      (GA.regDim N J) (GA.regDim N I) (GA.dimE N.lab (J \ I))
      (GA.regDim M (J.image r)) (GA.regDim M (I.image r))
      (GA.dimE M.lab (J.image r \ I.image r))
      (GA.Impl.BoundaryExact.regDim_split _ I J hIJ y)
      (GA.Impl.BoundaryExact.regDim_split _ _ _ (Finset.image_subset_image hIJ) (chi H I y))
      (regDim_img H hd J) (regDim_img H hd I) (dim_eq H (memN I J))
      (uB.interior I J hIJ y z pB c hy)
      (uA.interior _ _ (Finset.image_subset_image hIJ) _ _ pA (pushModel H hIJ pA c) hy')
      (mapsTo_punctured _ (chi_open H J).injective _ _ rfl)
      (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
      (mapsTo_homeo _ _ _ (phi_zero H (memN I J))) _ _
      ((heq_eqToHom _ _).trans (chartEq_heq_int H hd I y hy a))
      b _ (obsEq_heq H (memN I J) b)

/-! ### Normal compatibility -/

theorem normal_ident (hj : IsOpenEmbedding j) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification M R O) (he : GA.NormalCompatible M R O e) :
    GA.NormalCompatible N R (pbSystem O j hj.continuous) (ident H hd hj O e) := by
  obtain ⟨uA, _, _, _, _, _, compat⟩ := he
  let uB : GA.NormalComparisonLaws N R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws ι₀ X₀ d₀ N R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne N R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι₀ X₀ d₀ N R).1⟩
  refine ⟨uB, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence N,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent N R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant N R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp N R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity N R, ?_⟩
  intro I J hIJ y z x pI pJI c v
  have pA : GA.Foot M.transitions (I.image r) (J.image r) (chi H J z).val (chi H I y).val :=
    (H.foot_iff I J z.val y.val).1 pJI
  have pJ := (N.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ z.val (N.base x)).mpr
    ⟨y.val, pJI, pI⟩
  have key : GA.normalExtension N R uB.toNormalProductLaws I J hIJ y z pJI c
      (ident H hd hj O e I x y pI v) = ident H hd hj O e J x z pJ v := by
    apply LinearMap.ext
    intro o
    have hA := compat (I.image r) (J.image r) (Finset.image_subset_image hIJ) (chi H I y)
      (chi H J z) (j x) (footPush H I x y pI) pA (pushModel H hIJ pA c)
      (pbFib O j hj.continuous x v)
    have hA' : GA.normalExtension M R uA.toNormalProductLaws (I.image r) (J.image r)
        (Finset.image_subset_image hIJ) (chi H I y) (chi H J z) pA (pushModel H hIJ pA c)
        (e (I.image r) (j x) (chi H I y) (footPush H I x y pI) (pbFib O j hj.continuous x v)) =
        e (J.image r) (j x) (chi H J z) (footPush H J x z pJ) (pbFib O j hj.continuous x v) := by
      rw [hA]
      exact (LinearEquiv.ofBijective _
        (uA.extension_bijective _ _ _ _ _ pA (pushModel H hIJ pA c))).apply_symm_apply _
    have hA'' := LinearMap.congr_fun hA' (obsEq H (memI J) o)
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply,
      obs_natural H uA.toNormalProductLaws uB.toNormalProductLaws hIJ o] at hA''
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply]
    apply (chartEq H hd J z).injective
    rw [chartEq_ident, ← hA'']
    generalize GA.obsDecomposition N R uB.toNormalProductLaws I J hIJ o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul w n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      erw [chart_natural H hd uA.toNormalProductLaws uB.toNormalProductLaws hIJ y z pJI pA c]
      rw [chartEq_ident]
  rw [← key]
  exact ((LinearEquiv.ofBijective _
    (uB.extension_bijective I J hIJ y z pJI c)).symm_apply_apply _).symm

theorem compatible_ident (hj : IsOpenEmbedding j) (O : GA.OrientationSystem X ℤ)
    (e : GA.OrientationIdentification M ℤ O) (he : GA.CompatibleIdentification M ℤ O e) :
    GA.CompatibleIdentification N ℤ (pbSystem O j hj.continuous) (ident H hd hj O e) :=
  ⟨sheaf_ident H hd hj O e he.1, equivariant_ident H hd hj O e he.2.1,
    normal_ident H hd hj O e he.2.2⟩

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification
end
