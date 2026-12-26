import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.StalkIso

/-!
# Absolute classes extending a germ across the boundary

Pardon, arXiv:1309.2370v6, (4.3.1) and Lemma 4.3.2, at a point of `∂X` in the regular image of
the chart `X_I`.  A section `σ` of the orientation sheaf near a boundary point `x0` is the value,
at all nearby interior points, of one degree zero class of the cone (4.2.5) over a compact
neighbourhood.  The class is built from one relief cycle of the germ of `σ`: its cross product with
the normal class is excised into a stabilizer invariant neighbourhood and averaged over `Γ_A`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Stokes

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (castPt pointMap_deg' edgeSwap edgeSwapMap
  edgeSwap_mapsTo edgeLine edgeLine_eqToHom viaEdge regDim_boundaryAtlas)
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint (cls csupp iCycles_lift map_cls
  map_cycle hmap_comb toPoint_proj obsCross_equivariant cross_bij sliceAct_injective fib_trans)
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont (exists_rep slice_square
  sliceRestrict sliceRawRestrict sliceRawRestrict_equivariant sliceSupport_mono)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Stabilizer invariant neighbourhoods -/

section Nhds

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι)

theorem stab_nhd (Y0 : A.Regular I) (W0 : Set (A.Regular I)) (hW0 : IsOpen W0) (hY0 : Y0 ∈ W0) :
    ∃ U K2 : Set (A.Regular I), IsOpen U ∧ IsCompact K2 ∧ Y0 ∈ interior K2 ∧ K2 ⊆ U ∧ U ⊆ W0 ∧
      (∀ g : GA.Gamma A.lab I, A.regularAct I g Y0 = Y0 → ∀ y ∈ K2, A.regularAct I g y ∈ K2) ∧
      (∀ g : GA.Gamma A.lab I, A.regularAct I g Y0 ≠ Y0 → ∀ y ∈ U, A.regularAct I g y ∉ U) := by
  classical
  haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
  have sep : ∀ g : GA.Gamma A.lab I, ∃ W : Set (A.Regular I), IsOpen W ∧ Y0 ∈ W ∧
      (A.regularAct I g Y0 ≠ Y0 → ∀ y ∈ W, A.regularAct I g y ∉ W) := by
    intro g
    by_cases h : A.regularAct I g Y0 = Y0
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h' => (h' h).elim⟩
    · obtain ⟨V, V', hV, hV', h1, h2, hd⟩ := t2_separation (Ne.symm h)
      refine ⟨V ∩ GA.regCont A I g ⁻¹' V', hV.inter (hV'.preimage (GA.regCont A I g).continuous),
        ⟨h1, h2⟩, fun _ y hy hgy => ?_⟩
      exact Set.disjoint_left.1 hd hgy.1 hy.2
  choose W hWo hWY hWd using sep
  have hU0 : IsOpen (W0 ∩ ⋂ g, W g) := hW0.inter (isOpen_iInter_of_finite hWo)
  obtain ⟨U, hUdef⟩ : ∃ U : Set (A.Regular I), U =
      ⋂ s : {s : GA.Gamma A.lab I // A.regularAct I s Y0 = Y0},
        GA.regCont A I s.1 ⁻¹' (W0 ∩ ⋂ g, W g) := ⟨_, rfl⟩
  have hmemU : ∀ y, y ∈ U ↔ ∀ s : GA.Gamma A.lab I, A.regularAct I s Y0 = Y0 →
      A.regularAct I s y ∈ W0 ∩ ⋂ g, W g := by
    intro y
    rw [hUdef, mem_iInter]
    exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩
  have hU : IsOpen U := by
    rw [hUdef]
    exact isOpen_iInter_of_finite fun s => hU0.preimage (GA.regCont A I s.1).continuous
  have hYU : Y0 ∈ U := (hmemU Y0).2 fun s hs => by
    rw [hs]
    exact ⟨hY0, mem_iInter.2 hWY⟩
  have hUU0 : U ⊆ W0 ∩ ⋂ g, W g := fun y hy => by
    have h := (hmemU y).1 hy 1 (GA.regularAct_one A I Y0)
    rwa [GA.regularAct_one] at h
  obtain ⟨K', hK'c, hYK', hK'U⟩ := exists_compact_nhd_in A I Y0 U hU hYU
  obtain ⟨K2, hK2def⟩ : ∃ K2 : Set (A.Regular I), K2 =
      ⋂ s : {s : GA.Gamma A.lab I // A.regularAct I s Y0 = Y0},
        GA.regCont A I s.1 ⁻¹' K' := ⟨_, rfl⟩
  have hmemK : ∀ y, y ∈ K2 ↔ ∀ s : GA.Gamma A.lab I, A.regularAct I s Y0 = Y0 →
      A.regularAct I s y ∈ K' := by
    intro y
    rw [hK2def, mem_iInter]
    exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩
  have hK2K' : K2 ⊆ K' := fun y hy => by
    have h := (hmemK y).1 hy 1 (GA.regularAct_one A I Y0)
    rwa [GA.regularAct_one] at h
  have hK2c : IsCompact K2 := by
    refine hK'c.of_isClosed_subset ?_ hK2K'
    rw [hK2def]
    exact isClosed_iInter fun s => hK'c.isClosed.preimage (GA.regCont A I s.1).continuous
  have hYK2 : Y0 ∈ interior K2 := by
    refine mem_interior.2 ⟨⋂ s : {s : GA.Gamma A.lab I // A.regularAct I s Y0 = Y0},
      GA.regCont A I s.1 ⁻¹' interior K', ?_,
      isOpen_iInter_of_finite fun s => isOpen_interior.preimage (GA.regCont A I s.1).continuous,
      mem_iInter.2 fun s => ?_⟩
    · rw [hK2def]
      exact iInter_mono fun s => preimage_mono interior_subset
    · show A.regularAct I s.1 Y0 ∈ interior K'
      rw [s.2]
      exact hYK'
  refine ⟨U, K2, hU, hK2c, hYK2, hK2K'.trans hK'U, hUU0.trans inter_subset_left, ?_, ?_⟩
  · intro g hg y hy
    refine (hmemK _).2 fun s hs => ?_
    have hsg : A.regularAct I (s * g) Y0 = Y0 := by rw [← GA.regularAct_mul, hg, hs]
    have h := (hmemK y).1 hy _ hsg
    rwa [GA.regularAct_mul]
  · intro g hg y hy hgy
    have h1 := mem_iInter.1 (hUU0 hy).2 g
    have h2 := mem_iInter.1 (hUU0 hgy).2 g
    exact hWd g hg y h1 h2

end Nhds

/-! ## Algebraic preliminaries -/

section Algebra

variable {R : Type} [CommRing R]

/-- The differential of a chain cycle vanishes in the regraded complex. -/
theorem extend_d_zero (C : ChainComplex (ModuleCat.{0} R) ℕ) (m q q' : ℤ) (n : ℕ)
    (hn : (chainIndex m).f n = q) (hq : q + 1 = q') (a : C.X n) (ha : C.d n (n-1) a = 0) :
    (C.extend (chainIndex m)).d q q' ((C.extendXIso (chainIndex m) hn).inv a) = 0 := by
  have hn' : m - (n : ℤ) = q := hn
  by_cases h : 1 ≤ n
  · have hj : (chainIndex m).f (n-1) = q' := by
      show m - ((n-1 : ℕ) : ℤ) = q'
      omega
    rw [C.extend_d_eq (chainIndex m) hn hj]
    simp only [ModuleCat.comp_apply]
    rw [show (C.extendXIso (chainIndex m) hn).hom ((C.extendXIso (chainIndex m) hn).inv a) = a from
      (C.extendXIso (chainIndex m) hn).inv_hom_id_apply a, ha, map_zero]
  · have hz : IsZero ((C.extend (chainIndex m)).X q') := by
      apply C.isZero_extend_X
      intro i hi
      have hi' : m - (i : ℤ) = q' := hi
      omega
    have h0 : 𝟙 ((C.extend (chainIndex m)).X q') = 0 := hz.eq_of_src _ _
    have key : ∀ b : (C.extend (chainIndex m)).X q', b = 0 := fun b =>
      ConcreteCategory.congr_hom h0 b
    exact (key _).trans (key _).symm

/-- A degree zero element with vanishing differential is a cycle. -/
theorem exists_cycle0 (K : HA.ComplexOf R) (z : K.X 0) (hz : K.d 0 1 z = 0) :
    ∃ zc : K.cycles 0, K.iCycles 0 zc = z := by
  have hk : ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) z) ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change K.d 0 1 (r • z) = 0
    rw [map_smul, hz, smul_zero]
  refine ⟨(K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) z)) 1
    (by simp) hk).hom (1 : R), ?_⟩
  have h := ConcreteCategory.congr_hom
    (K.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) z)) 1 (by simp) hk)
    (1 : R)
  refine h.trans ?_
  show (1 : R) • z = z
  rw [one_smul]

theorem iCycles0_inj (K : HA.ComplexOf R) : Function.Injective (K.iCycles 0) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem map_cycle0 {K L : HA.ComplexOf R} (f : K ⟶ L) (zc : K.cycles 0) :
    L.iCycles 0 (HomologicalComplex.cyclesMap f 0 zc) = f.f 0 (K.iCycles 0 zc) :=
  congrArg (fun g : K.cycles 0 ⟶ L.X 0 => g zc) (HomologicalComplex.cyclesMap_i f 0)

theorem map_pi0 {K L : HA.ComplexOf R} (f : K ⟶ L) (zc : K.cycles 0) :
    HomologicalComplex.homologyMap f 0 (K.homologyπ 0 zc) =
      L.homologyπ 0 (HomologicalComplex.cyclesMap f 0 zc) :=
  congrArg (fun g : K.cycles 0 ⟶ L.homology 0 => g zc)
    (HomologicalComplex.homologyπ_naturality f 0)

/-- The class of a chain cycle in the regraded complex. -/
theorem ext_inv_cls (C : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (n : ℕ)
    (hn : (chainIndex m).f n = 0) (c : C.X n)
    (hc : C.d n ((ComplexShape.down ℕ).next n) c = 0) :
    ∃ zc : (C.extend (chainIndex m)).cycles 0,
      (C.extend (chainIndex m)).iCycles 0 zc = (C.extendXIso (chainIndex m) hn).inv c ∧
      (C.extendHomologyIso (chainIndex m) hn).inv (cls C n c hc) =
        (C.extend (chainIndex m)).homologyπ 0 zc := by
  obtain ⟨z', hz'⟩ : ∃ z' : C.cycles n, z' = (ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
      C n c hc).choose := ⟨_, rfl⟩
  have hi : C.iCycles n z' = c := by rw [hz']; exact iCycles_lift C n c hc
  have hcls : cls C n c hc = C.homologyπ n z' := by rw [hz']; rfl
  refine ⟨(C.extendCyclesIso (chainIndex m) hn).inv z', ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (C.extendCyclesIso_inv_iCycles (chainIndex m) hn) z'
    refine h.trans ?_
    change (C.extendXIso (chainIndex m) hn).inv (C.iCycles n z') = _
    rw [hi]
  · rw [hcls]
    have h := ConcreteCategory.congr_hom
      (C.homologyπ_extendHomologyIso_inv (chainIndex m) hn) z'
    simpa only [ModuleCat.comp_apply] using h

theorem cls_pr {M : Type} [TopologicalSpace M] (B : Set M) (n : ℕ) (c : singularChain R M n)
    (hc : (singularPair R B).d n ((ComplexShape.down ℕ).next n) (pr R B n c) = 0) :
    cls (singularPair R B) n (pr R B n c) hc = cl R B n c := by
  have hc' : RelC R B n c := hc
  rw [cl_of hc']
  exact (chainClass_eq (singularPair R B) n (pr R B n c) hc' _ (iCycles_lift _ n _ hc)).symm

/-- Class of a product chain written in another total degree. -/
theorem cl_sh_cast {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (w : U × V) (p q r : ℕ)
    (h : p + q = r) (a : singularChain R U p) (b : singularChain R V q) :
    cl R ({w}ᶜ : Set (U × V)) r (sh R p q r h a b) =
      castPt R w h (cl R ({w}ᶜ : Set (U × V)) (p+q) (sh R p q (p+q) rfl a b)) := by
  subst h
  rfl

theorem rel_sh_cast {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (S : Set (U × V))
    (p q r : ℕ) (h : p + q = r) (a : singularChain R U p) (b : singularChain R V q)
    (hr : RelC R S (p+q) (sh R p q (p+q) rfl a b)) : RelC R S r (sh R p q r h a b) := by
  subst h
  exact hr

theorem castPt_smul {Y : Type} [TopologicalSpace Y] (x : Y) {m n : ℕ} (h : m = n) (r : R)
    (a : pointH R x m) : castPt R x h (r • a) = r • castPt R x h a := by
  subst h
  rfl

theorem castPt_inj {Y : Type} [TopologicalSpace Y] (x : Y) {m n : ℕ} (h : m = n)
    {a b : pointH R x m} (e : castPt R x h a = castPt R x h b) : a = b := by
  subst h
  exact e

theorem castPt_castPt {Y : Type} [TopologicalSpace Y] (x : Y) {m n k : ℕ} (h : m = n) (h' : n = k)
    (a : pointH R x m) : castPt R x h' (castPt R x h a) = castPt R x (h.trans h') a := by
  subst h
  subst h'
  rfl

theorem pointCross_castPt {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (l : HA.RelativeShuffleLeibniz R) (x : U) (v : V) {m m' n : ℕ} (h : m = m') (hs : m + n = m' + n)
    (a : pointH R x m) (b : pointH R v n) :
    HA.pointCross R l x v m' n (castPt R x h a ⊗ₜ[R] b) =
      castPt R (x, v) hs (HA.pointCross R l x v m n (a ⊗ₜ[R] b)) := by
  subst h
  rfl

theorem eqToHom_hom_symm {M N : ModuleCat.{0} R} (h : M = N) (u : N) :
    (eqToHom h).hom ((eqToHom h.symm).hom u) = u := by
  subst h
  rfl

theorem line_eq {M : Type} [AddCommGroup M] [Module R M] (f : M ≃ₗ[R] R) (x : M) :
    x = f x • f.symm 1 := by
  rw [← map_smul, smul_eq_mul, mul_one, f.symm_apply_apply]

/-- Evaluation of the average of a chain at a class of the obstruction line. -/
theorem avg_eval {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (J : Finset ι)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))
    (θ : Module.Dual R (GA.ObsLine L J R) ≃ₗ[R] R)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) (hu : IsUnit (Fintype.card (GA.Gamma L J) : R))
    (ω : GA.ObsLine L J R) (n : ℕ) (z : C.X n) :
    ((evalChains L J C ρ ω).f n).hom (((fixedAvg R L J C ρ θ hm hu).f n).hom z) =
      (↑hu.unit⁻¹ : R) • ∑ g : GA.Gamma L J,
        (θ.symm 1) ((GA.obsLineAction (R := R) L J g⁻¹).hom ω) • ((ρ g).f n).hom z := by
  change TensorProduct.rid R (C.X n) (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L J R) ω) (avg R L J C ρ θ hu n z)) = _
  rw [avg_apply, map_smul, map_smul, map_sum, map_sum]
  congr 1

end Algebra

/-! ## The slices -/

section Slices

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

theorem snd_eq_zero (q : SliceSpace A I) (h : VA.sliceVec A I q.1 q.2 = 0) : q.2 = 0 := by
  funext a
  have h2 := congrFun h ⟨a.val, Finset.mem_univ _⟩
  have ha : a.val ∉ I := (Finset.mem_sdiff.1 a.property).2
  unfold VA.sliceVec at h2
  rw [dif_neg ha] at h2
  exact h2

theorem boundarySliceChainAct_mul (K : KSet X) (g h : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K (g * h) =
      boundarySliceChainAct A R I K h ≫ boundarySliceChainAct A R I K g := by
  unfold boundarySliceChainAct
  rw [HA.pairMap_comp]
  refine RelativePartial.pairCongr fun m => ?_
  have e : boundarySliceIncl A I (boundarySliceAct A I (g * h) m) =
      boundarySliceIncl A I (boundarySliceAct A I g (boundarySliceAct A I h m)) :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceAct_mul A I g h
      (boundarySliceIncl A I m)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)

/-- The boundary inclusion of the slices on relative chains. -/
def jraw (K : KSet X) : HA.singularPair R (boundarySliceSupport A I K)ᶜ ⟶
    HA.singularPair R (sliceSupport A I K)ᶜ :=
  HA.pairMap R _ _ (boundarySliceIncl A I) (fun _ hm h => hm h)

theorem jraw_equivariant (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K g ≫ jraw A R I K =
      jraw A R I K ≫ sliceChainAct A R I K g := by
  unfold boundarySliceChainAct jraw sliceChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

def jfix (K : KSet X) : boundarySliceChains A R I K ⟶ sliceChains A R I K :=
  fixedMap R A.lab Finset.univ _ (boundarySliceChainAct A R I K) _ (sliceChainAct A R I K)
    (jraw A R I K) (jraw_equivariant A R I K)

theorem jfix_square (K : KSet X) :
    jfix A R I K ≫ sliceChainMap A R I K =
      boundarySliceChainMap A R I K ≫ boundaryChainIncl A R I I K := by
  unfold jfix sliceChainMap boundarySliceChainMap boundaryChainIncl
  rw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold jraw sliceRawMap boundarySliceRawMap rawBoundaryIncl
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

end Slices

/-! ## Averaging over the stabilizer -/

section Average

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

/-- A value of the orientation sheaf is determined by the local homology class it gives at a
regular point of the slice. -/
theorem value_inj (u : GA.NormalProductLaws A R) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) (I : Finset ι)
    (fI : GA.ObsLine A.lab I R ≃ₗ[R] R) (fc : GA.ObsLine A.lab (Finset.univ \ I) R ≃ₗ[R] R)
    (yb : X) (y1 : A.Regular I) (p1 : GA.Foot A.transitions ∅ I y1.val (A.base yb))
    (hy1bd : y1.val ∉ A.charts.bd I) (N : ℕ)
    (hr : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = N) (v v' : O.fiber yb)
    (h : castPt R (y1, (0 : GA.E A.lab (Finset.univ \ I))) hr
          (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
              (e I yb y1 p1 v (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) =
        castPt R (y1, (0 : GA.E A.lab (Finset.univ \ I))) hr
          (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
              (e I yb y1 p1 v' (fI.symm 1)) ⊗ₜ[R] fc.symm 1))) : v = v' := by
  have h1 := (cross_bij A R I u y1 hy1bd).1 (castPt_inj _ hr h)
  have h2 := congrArg (fun t => (TensorProduct.rid R _)
    (TensorProduct.map LinearMap.id fc.toLinearMap t)) h1
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] at h2
  have h3 : e I yb y1 p1 v (fI.symm 1) = e I yb y1 p1 v' (fI.symm 1) := by
    have hinj := (ConcreteCategory.isIso_iff_bijective
      (eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R))).1 inferInstance
    exact hinj.1 h2
  apply (e I yb y1 p1).injective
  refine LinearMap.ext fun w => ?_
  rw [line_eq fI w, map_smul, map_smul, h3]

/-- The class of the average of a slice chain at a regular point `(y1, 0)`: every element of the
stabilizer contributes the value `s`, every other element contributes nothing. -/
theorem avg_value (u : GA.NormalProductLaws A R) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
    (I : Finset ι) (hU' : IsUnit (Fintype.card (GA.Gamma A.lab Finset.univ) : R))
    (fI : GA.ObsLine A.lab I R ≃ₗ[R] R) (fc : GA.ObsLine A.lab (Finset.univ \ I) R ≃ₗ[R] R)
    (fω : GA.ObsLine A.lab Finset.univ R ≃ₗ[R] R)
    (hfω : fω (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) = 1)
    (θω : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R)
    (hθω : θω.symm 1 = (fω : GA.ObsLine A.lab Finset.univ R →ₗ[R] R))
    (yb : X) (Y : KSet X) (hY1 : Y.1 = {yb}) (y1 : A.Regular I)
    (p1 : GA.Foot A.transitions ∅ I y1.val (A.base yb)) (hy1bd : y1.val ∉ A.charts.bd I)
    (s : O.fiber yb) (H : Subgroup (GA.Gamma A.lab Finset.univ)) (U : Set (A.Regular I))
    (N : ℕ) (hr : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = N)
    (b : singularChain R (SliceSpace A I) N)
    (hbU : b ∈ csupp R (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))) N)
    (hbrel : (singularPair R (sliceSupport A I Y)ᶜ).d N ((ComplexShape.down ℕ).next N)
      (pr R (sliceSupport A I Y)ᶜ N b) = 0)
    (hout : ∀ g : GA.Gamma A.lab Finset.univ, g ∉ H → ∀ m ∈ U,
      A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g) m ≠ y1)
    (hin : ∀ g ∈ H, ∀ (y2 : A.Regular I),
      y2 = A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ y1 →
      ∀ (p2 : GA.Foot A.transitions ∅ I y2.val (A.base yb)) (hy2bd : y2.val ∉ A.charts.bd I),
        RelC R ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N b ∧
          cl R ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N b =
            castPt R (y2, (0 : GA.E A.lab (Finset.univ \ I))) hr
              (HA.pointCross R u.leibniz y2 (0 : GA.E A.lab (Finset.univ \ I))
                (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom
                  (e I yb y2 p2 s (fI.symm 1)) ⊗ₜ[R] fc.symm 1)))
    (By : (sliceChains A R I Y).X N)
    (hBy : By = ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω
        (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I Y)
        hU').f N).hom (pr R (sliceSupport A I Y)ᶜ N b))
    (hByc : (sliceChains A R I Y).d N ((ComplexShape.down ℕ).next N) By = 0)
    (hmem0 : (y1, (0 : GA.E A.lab (Finset.univ \ I))) ∈ VA.sliceSupport A I Y) :
    (HomologicalComplex.homologyMap
        (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I Y)
            (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
          VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0) N).hom
        (cls (sliceChains A R I Y) N By hByc) =
      ((↑hU'.unit⁻¹ : R) * (Nat.card H : R)) •
        castPt R (y1, (0 : GA.E A.lab (Finset.univ \ I))) hr
          (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
              (e I yb y1 p1 s (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) := by
  classical
  obtain ⟨Fs, hFs⟩ : ∃ Fs : pointH R (y1, (0 : GA.E A.lab (Finset.univ \ I))) N,
      Fs = castPt R (y1, (0 : GA.E A.lab (Finset.univ \ I))) hr
        (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
            (e I yb y1 p1 s (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) := ⟨_, rfl⟩
  rw [← hFs]
  have hmsY := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I Y
  -- each term of the average
  have hterm : ∀ g : GA.Gamma A.lab Finset.univ,
      RelC R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
        (push R N (sliceAct A I g) b) ∧
      fω ((GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom
          (VA.obsCross A R u I (fI.symm 1) (fc.symm 1))) •
        cl R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
          (push R N (sliceAct A I g) b) = if g ∈ H then Fs else 0 := by
    intro g
    obtain ⟨g1, hg1⟩ : ∃ g1 : GA.Gamma A.lab I,
        g1 = GA.gammaRes A.lab (Finset.subset_univ I) g := ⟨_, rfl⟩
    obtain ⟨g2, hg2⟩ : ∃ g2 : GA.Gamma A.lab (Finset.univ \ I),
        g2 = GA.gammaRes A.lab Finset.sdiff_subset g := ⟨_, rfl⟩
    have hact : ∀ m : SliceSpace A I, sliceAct A I g m =
        (A.regularAct I g1 m.1, GA.rhoI A.lab (Finset.univ \ I) g2 m.2) := by
      intro m
      rw [hg1, hg2]
      rfl
    by_cases hmem : g ∈ H
    swap
    · have hsupp : push R N (sliceAct A I g) b ∈
          csupp R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N := by
        refine ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_supp _
          (A := U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))) ?_ hbU
        intro m hm h
        have h' : (sliceAct A I g m).1 = y1 := congrArg Prod.fst h
        rw [hact] at h'
        have h'' : A.regularAct I g1 m.1 = y1 := h'
        exact hout g hmem m.1 hm.1 (by rw [← hg1]; exact h'')
      have hrel := rel_of_supp hsupp
      refine ⟨hrel, ?_⟩
      have h0 : cl R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
          (push R N (sliceAct A I g) b) = 0 := by
        rw [cl_eq_zero_iff hrel]
        exact ⟨0, by rw [map_zero, sub_zero]; exact hsupp⟩
      rw [h0, smul_zero, if_neg hmem]
    · obtain ⟨y2, hy2⟩ : ∃ y2 : A.Regular I, y2 = A.regularAct I g1⁻¹ y1 := ⟨_, rfl⟩
      have hy12 : A.regularAct I g1 y2 = y1 := by
        rw [hy2, GA.regularAct_mul, mul_inv_cancel, GA.regularAct_one]
      have p2 : GA.Foot A.transitions ∅ I y2.val (A.base yb) := by
        rw [hy2]
        exact GA.footTransport A I y1 yb p1 g1⁻¹
      have hy2bd : y2.val ∉ A.charts.bd I := by
        rw [hy2]
        exact (GA.regularAct_mem_bd_iff A I y1 g1⁻¹).not.mpr hy1bd
      obtain ⟨hrelb, hclb⟩ := hin g hmem y2 (by rw [← hg1]; exact hy2) p2 hy2bd
      have hmaps : Set.MapsTo (sliceAct A I g)
          ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I))
          ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) := by
        intro m hm h
        apply hm
        apply sliceAct_injective A I g
        refine (show sliceAct A I g m = (y1, 0) from h).trans ?_
        rw [hact, hy12, map_zero]
      have h1 := pm_cl (R := R) (sliceAct A I g) hmaps hrelb
      refine ⟨h1.1, ?_⟩
      -- transport by `g`
      have hline : HA.pointMap R y2 y1 (GA.regDim A I) (GA.regCont A I g1)
          (hy12 ▸ GA.regCont_mapsTo_any A I y2 g1)
          ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom (e I yb y2 p2 s (fI.symm 1))) =
          (eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
            (e I yb y1 p1 s ((GA.obsLineAction (R := R) A.lab I g1).hom (fI.symm 1))) := by
        have key : ∀ (y1' : A.Regular I) (h : A.regularAct I g1 y2 = y1')
            (p1' : GA.Foot A.transitions ∅ I y1'.val (A.base yb))
            (hy1' : y1'.val ∉ A.charts.bd I)
            (hm : Set.MapsTo (GA.regCont A I g1) ({y2}ᶜ : Set (A.Regular I)) {y1'}ᶜ),
            HA.pointMap R y2 y1' (GA.regDim A I) (GA.regCont A I g1) hm
              ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom
                (e I yb y2 p2 s (fI.symm 1))) =
            (eqToHom (GA.chartLine_of_not_bd A I y1' hy1' R)).hom
              (e I yb y1' p1' s ((GA.obsLineAction (R := R) A.lab I g1).hom (fI.symm 1))) := by
          intro y1' h p1' hy1' hm
          subst h
          have heq := he.2.1.1 I yb y2 p2 g1 p1' s (fI.symm 1)
          rw [heq, GA.chartTransport_of_not_bd A R I y2 hy2bd g1]
          simp only [LinearMap.comp_apply]
          rw [eqToHom_hom_symm]
          rfl
        exact key y1 hy12 p1 hy1bd _
      obtain ⟨αg, hαg⟩ : ∃ αg : R, αg = fI ((GA.obsLineAction (R := R) A.lab I g1).hom (fI.symm 1)) :=
        ⟨_, rfl⟩
      obtain ⟨βg, hβg⟩ : ∃ βg : R, βg =
          fc ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2).hom (fc.symm 1)) := ⟨_, rfl⟩
      have hg1w : (GA.obsLineAction (R := R) A.lab I g1).hom (fI.symm 1) = αg • fI.symm 1 := by
        rw [hαg]; exact line_eq fI _
      have hg2v : (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2).hom (fc.symm 1) =
          βg • fc.symm 1 := by
        rw [hβg]; exact line_eq fc _
      have hcl4 : cl R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
          (push R N (sliceAct A I g) b) = (αg * βg) • Fs := by
        rw [← h1.2, hclb]
        change HA.pointMap R (y2, (0 : GA.E A.lab (Finset.univ \ I)))
          (y1, (0 : GA.E A.lab (Finset.univ \ I))) N (sliceAct A I g) hmaps _ = _
        rw [pointMap_deg']
        have hf : Set.MapsTo (GA.regCont A I g1) ({y2}ᶜ : Set (A.Regular I)) {y1}ᶜ :=
          hy12 ▸ GA.regCont_mapsTo_any A I y2 g1
        have hfg : Set.MapsTo (ContinuousMap.prodMap (GA.regCont A I g1)
            (GA.rhoMap A.lab (Finset.univ \ I) g2))
            ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I))
            ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) := by
          intro m hm h
          exact hmaps hm (by rw [hact]; exact h)
        have hnat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz y2
          (0 : GA.E A.lab (Finset.univ \ I)) y1 (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regCont A I g1) (GA.rhoMap A.lab (Finset.univ \ I) g2) hf
          (GA.rhoMap_mapsTo A.lab (Finset.univ \ I) g2) hfg (GA.regDim A I)
          (GA.dimE A.lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom
            (e I yb y2 p2 s (fI.symm 1))) (fc.symm 1)
        have hmapeq : HA.pointMap R (y2, (0 : GA.E A.lab (Finset.univ \ I)))
            (y1, (0 : GA.E A.lab (Finset.univ \ I)))
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) (sliceAct A I g) hmaps =
            HA.pointMap R (y2, (0 : GA.E A.lab (Finset.univ \ I)))
            (y1, (0 : GA.E A.lab (Finset.univ \ I)))
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
            (ContinuousMap.prodMap (GA.regCont A I g1)
              (GA.rhoMap A.lab (Finset.univ \ I) g2)) hfg :=
          ImplicitAtlas.Full.GA.Impl.BoundaryExact.pointMap_congr' _ _ _
            (ContinuousMap.ext fun m => hact m) _ _
        rw [hmapeq, hnat, hline, hg1w]
        change castPt R _ hr (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
              (e I yb y1 p1 s (αg • fI.symm 1)) ⊗ₜ[R]
            (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2).hom (fc.symm 1))) = _
        rw [hg2v, map_smul, map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul, map_smul, castPt_smul, hFs]
      rw [hcl4, if_pos hmem, smul_smul]
      have hinvI : fI ((GA.obsLineAction (R := R) A.lab I g1⁻¹).hom (fI.symm 1)) * αg = 1 := by
        have h0 : (GA.obsLineAction (R := R) A.lab I g1⁻¹).hom
            ((GA.obsLineAction (R := R) A.lab I g1).hom (fI.symm 1)) = fI.symm 1 := by
          have hh := GA.obsLineAction_mul (R := R) A.lab I g1⁻¹ g1
          rw [inv_mul_cancel, GA.obsLineAction_one] at hh
          exact (ConcreteCategory.congr_hom hh (fI.symm 1)).symm
        rw [hg1w, map_smul] at h0
        have := congrArg fI h0
        rw [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] at this
        rwa [mul_comm]
      have hinvc : fc ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2⁻¹).hom
          (fc.symm 1)) * βg = 1 := by
        have h0 : (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2⁻¹).hom
            ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2).hom (fc.symm 1)) =
              fc.symm 1 := by
          have hh := GA.obsLineAction_mul (R := R) A.lab (Finset.univ \ I) g2⁻¹ g2
          rw [inv_mul_cancel, GA.obsLineAction_one] at hh
          exact (ConcreteCategory.congr_hom hh (fc.symm 1)).symm
        rw [hg2v, map_smul] at h0
        have := congrArg fc h0
        rw [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] at this
        rwa [mul_comm]
      have hlam : fω ((GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom
          (VA.obsCross A R u I (fI.symm 1) (fc.symm 1))) =
          fI ((GA.obsLineAction (R := R) A.lab I g1⁻¹).hom (fI.symm 1)) *
            fc ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2⁻¹).hom (fc.symm 1)) := by
        rw [obsCross_equivariant A R I u, map_inv, map_inv, ← hg1, ← hg2]
        have hbil : ∀ (a b : R), VA.obsCross A R u I (a • fI.symm 1) (b • fc.symm 1) =
            (a * b) • VA.obsCross A R u I (fI.symm 1) (fc.symm 1) := by
          intro a b
          unfold VA.obsCross
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
        conv_lhs => rw [line_eq fI ((GA.obsLineAction (R := R) A.lab I g1⁻¹).hom (fI.symm 1)),
          line_eq fc ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2⁻¹).hom (fc.symm 1))]
        rw [hbil, map_smul, hfω, smul_eq_mul, mul_one]
      rw [hlam]
      have h1' : fI ((GA.obsLineAction (R := R) A.lab I g1⁻¹).hom (fI.symm 1)) *
          fc ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) g2⁻¹).hom (fc.symm 1)) *
          (αg * βg) = 1 := by
        rw [mul_mul_mul_comm, hinvI, hinvc, one_mul]
      rw [h1', one_smul]
  -- the average
  have hcC : (singularPair R (VA.sliceSupport A I Y)ᶜ).d N ((ComplexShape.down ℕ).next N)
      (pr R (VA.sliceSupport A I Y)ᶜ N b) = 0 := hbrel
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : singularPair R (VA.sliceSupport A I Y)ᶜ ⟶
      singularPair R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)),
      Φ = fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU' ≫
        evalChains A.lab Finset.univ _ (sliceChainAct A R I Y)
          (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
        VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0 := ⟨_, rfl⟩
  have h1 : (HomologicalComplex.homologyMap
      (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I Y)
          (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
        VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0) N).hom
        (cls (sliceChains A R I Y) N By hByc) =
      HomologicalComplex.homologyMap Φ N
        (cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
          (pr R (VA.sliceSupport A I Y)ᶜ N b) hcC) := by
    have hmc := map_cycle (singularPair R (VA.sliceSupport A I Y)ᶜ) N
      (fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU') _ hcC
    have h2 := map_cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
      (fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU') _ hcC hmc
    have h3 : cls (sliceChains A R I Y) N By hByc = HomologicalComplex.homologyMap
        (fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU') N
        (cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
          (pr R (VA.sliceSupport A I Y)ᶜ N b) hcC) := by
      rw [h2]
      subst hBy
      rfl
    rw [h3, hΦ]
    simp only [HomologicalComplex.homologyMap_comp]
    rfl
  have h4 : HomologicalComplex.homologyMap Φ N
      (cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
        (pr R (VA.sliceSupport A I Y)ᶜ N b) hcC) =
      ∑ g : GA.Gamma A.lab Finset.univ, ((↑hU'.unit⁻¹ : R) *
        fω ((GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom
          (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)))) •
        HomologicalComplex.homologyMap
          (sliceChainAct A R I Y g ≫ VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0) N
          (cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
            (pr R (VA.sliceSupport A I Y)ᶜ N b) hcC) := by
    refine hmap_comb (singularPair R (VA.sliceSupport A I Y)ᶜ) N Finset.univ _ _ Φ
      (fun z => ?_) _
    rw [hΦ]
    change ((VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0).f N)
      (((evalChains A.lab Finset.univ _ (sliceChainAct A R I Y)
        (VA.obsCross A R u I (fI.symm 1) (fc.symm 1))).f N)
        (((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU').f N) z)) = _
    rw [show ((evalChains A.lab Finset.univ _ (sliceChainAct A R I Y)
        (VA.obsCross A R u I (fI.symm 1) (fc.symm 1))).f N)
        (((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU').f N) z) = _
      from avg_eval A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU'
        (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) N z]
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, hθω, smul_smul]
    rfl
  rw [h1, h4]
  have h5 : ∀ g : GA.Gamma A.lab Finset.univ, ((↑hU'.unit⁻¹ : R) *
      fω ((GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom
        (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)))) •
      HomologicalComplex.homologyMap
        (sliceChainAct A R I Y g ≫ VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0) N
        (cls (singularPair R (VA.sliceSupport A I Y)ᶜ) N
          (pr R (VA.sliceSupport A I Y)ᶜ N b) hcC) =
      (↑hU'.unit⁻¹ : R) • (if g ∈ H then Fs else 0) := by
    intro g
    have hch : ((sliceChainAct A R I Y g ≫ VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0).f
        N) (pr R (VA.sliceSupport A I Y)ᶜ N b) =
        pr R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
          (push R N (sliceAct A I g) b) := by
      change ((VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0).f N)
        (((sliceChainAct A R I Y g).f N) (pr R (VA.sliceSupport A I Y)ᶜ N b)) = _
      rw [show ((sliceChainAct A R I Y g).f N) (pr R (VA.sliceSupport A I Y)ᶜ N b) =
          pr R (VA.sliceSupport A I Y)ᶜ N (push R N (sliceAct A I g) b) from
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr _ _ _ _ _ _ _]
      exact toPoint_proj R (VA.sliceSupport A I Y) (y1, 0) hmem0 N _
    have hmc := map_cycle (singularPair R (VA.sliceSupport A I Y)ᶜ) N
      (sliceChainAct A R I Y g ≫ VA.toPoint (VA.sliceSupport A I Y) (y1, 0) hmem0) _ hcC
    have hmc' : (singularPair R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ :
        Set (SliceSpace A I))).d N ((ComplexShape.down ℕ).next N)
        (pr R ({(y1, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) N
          (push R N (sliceAct A I g) b)) = 0 := (hterm g).1
    rw [map_cls _ _ _ _ hcC hmc,
      ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.cls_congr _ _ hmc hmc' hch,
      cls_pr, mul_smul, (hterm g).2]
  rw [Finset.sum_congr rfl fun g _ => h5 g, ← Finset.smul_sum, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  congr 3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Average

/-! ## The slices of the boundary atlas -/

theorem pointMap_self {Y : Type} [TopologicalSpace Y] (R : Type) [CommRing R] (y : Y) (n : ℕ)
    (h : Set.MapsTo (ContinuousMap.id Y) ({y}ᶜ : Set Y) ({y}ᶜ : Set Y)) (v : HA.pointH R y n) :
    HA.pointMap R y y n (ContinuousMap.id Y) h v = v := by
  unfold HA.pointMap
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem mpr_eq_castPt {Y : Type} [TopologicalSpace Y] (R : Type) [CommRing R] (y : Y) {m n : ℕ}
    (h : n = m) (v : HA.pointH R y m) :
    Eq.mpr (congrArg (fun k => ↥((HA.singularPair R ({y}ᶜ : Set Y)).homology k)) h) v =
      castPt R y h.symm v := by
  subst h
  rfl

theorem pointCross_castPt' {R : Type} [CommRing R] {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (l : HA.RelativeShuffleLeibniz R) (x : U) (v : V) {m m' n : ℕ} (h : m = m')
    (a : pointH R x m) (b : pointH R v n) :
    HA.pointCross R l x v m' n (castPt R x h a ⊗ₜ[R] b) =
      castPt R (x, v) (congrArg (· + n) h) (HA.pointCross R l x v m n (a ⊗ₜ[R] b)) :=
  pointCross_castPt l x v h _ a b

section Swap

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

/-- The boundary slice of `A` is the slice of the boundary atlas. -/
def swapMap : C(BoundarySliceSpace A I, SliceSpace (BdStalk.dA A) I) :=
  ContinuousMap.prodMap (edgeSwapMap A (GA.boundaryRestrictionValid A) I) (ContinuousMap.id _)

theorem sliceMap_swap (m : BoundarySliceSpace A I) :
    sliceMap (BdStalk.dA A) I (swapMap A I m) = BdStalk.bdMap A I I (boundarySliceMap A I m) :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))

theorem swap_mapsTo (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    Set.MapsTo (swapMap A I) (boundarySliceSupport A I K)ᶜ
      (sliceSupport (BdStalk.dA A) I K')ᶜ := by
  intro m hm hm'
  apply hm
  have h1 : BdStalk.bdMap A I I (boundarySliceMap A I m) ∈ VA.supp (BdStalk.dA A) I I K' := by
    rw [← sliceMap_swap]
    exact hm'
  let K0 : KSet X := ⟨Subtype.val '' K'.1, K'.2.image continuous_subtype_val⟩
  have hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K0.1 :=
    fun x => ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨w, hw, e⟩ => Subtype.ext e ▸ hw⟩
  have h2 := (BdStalk.bdMap_mem_supp_iff A I I K0 K' hK _).mp h1
  obtain ⟨he, x, ⟨⟨w, hw, rfl⟩, hxb⟩, hf⟩ := (mem_boundarySupport A I I _ _).mp h2
  exact (mem_boundarySupport A I I _ _).mpr ⟨he, w.val, ⟨h w hw, hxb⟩, hf⟩

def swapRaw (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    HA.singularPair R (boundarySliceSupport A I K)ᶜ ⟶
      HA.singularPair R (sliceSupport (BdStalk.dA A) I K')ᶜ :=
  HA.pairMap R _ _ (swapMap A I) (swap_mapsTo A I K K' h)

theorem swapRaw_equivariant (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1)
    (g : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K g ≫ swapRaw A R I K K' h =
      swapRaw A R I K K' h ≫ sliceChainAct (BdStalk.dA A) R I K' g := by
  unfold boundarySliceChainAct swapRaw sliceChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

def swapFix (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    boundarySliceChains A R I K ⟶ sliceChains (BdStalk.dA A) R I K' :=
  fixedMap R A.lab Finset.univ _ (boundarySliceChainAct A R I K) _
    (sliceChainAct (BdStalk.dA A) R I K') (swapRaw A R I K K' h)
    (swapRaw_equivariant A R I K K' h)

theorem swapFix_square (K Y : KSet X) (K' : KSet ↥A.boundary) (hY : Y.1 ⊆ K.1)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ Y.1) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    swapFix A R I K K' h ≫ sliceChainMap (BdStalk.dA A) R I K' =
      boundarySliceChainMap A R I K ≫ boundaryRestrict A R I I K Y hY ≫
        BdStalk.chainFwd A R I I Y K' hK := by
  unfold swapFix sliceChainMap boundarySliceChainMap boundaryRestrict BdStalk.chainFwd
  rw [fixedMap_comp, fixedMap_comp]
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold swapRaw sliceRawMap boundarySliceRawMap boundaryRawRestrict BdStalk.fwdRaw
  rw [HA.pairMap_comp, HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => sliceMap_swap A I m

/-- `shF` on a chain written in chain degree. -/
theorem shF_inv (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (N : ℕ)
    (hN1 : (chainIndex (VA.chainShift A)).f N = 0+1)
    (hN0 : (chainIndex (VA.chainShift (BdStalk.dA A))).f N = 0)
    (z : (boundaryChains A R I I K).X N) :
    BdStalk.shF A R I I K K' hK 0 (0+1) rfl
        (((boundaryChains A R I I K).extendXIso (chainIndex (VA.chainShift A)) hN1).inv z) =
      ((twistedChains (BdStalk.dA A) R I I K').extendXIso
          (chainIndex (VA.chainShift (BdStalk.dA A))) hN0).inv
        (((BdStalk.chainFwd A R I I K K' hK).f N) z) := by
  unfold BdStalk.shF
  refine (ImplicitAtlas.Full.VA.StratumTotal.regradeShift_eq _ _ _ _ _ _ N
    (show d + (GA.dimE A.lab Finset.univ : ℤ) - (N : ℤ) = 0+1 from hN1) _).trans ?_
  refine congrArg _ (congrArg _ ?_)
  exact ((boundaryChains A R I I K).extendXIso (chainIndex (VA.chainShift A))
    hN1).inv_hom_id_apply z

/-- The value of `τ s` in the chart of the boundary atlas, through the order swap. -/
theorem boundary_value (O : GA.OrientationSystem X R) (Obd : GA.OrientationSystem ↥A.boundary R)
    (e : GA.OrientationIdentification A R O)
    (eb : GA.OrientationIdentification (BdStalk.dA A) R Obd)
    (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
    (hτ : ∀ (x : ↥A.boundary) (I : Finset ι) (y : (BdStalk.dA A).Regular I)
      (p : GA.Foot (BdStalk.dA A).transitions ∅ I y.val ((BdStalk.dA A).base x)),
      τ x = viaEdge A (GA.boundaryRestrictionValid A) O Obd e eb x I y p)
    (yb : X) (hyB : yb ∈ A.boundary) (y2 : (BdStalk.dA A).Regular I)
    (p2 : GA.Foot (BdStalk.dA A).transitions ∅ I y2.val ((BdStalk.dA A).base ⟨yb, hyB⟩))
    (hn : y2.val ∉ (BdStalk.dA A).charts.bd I)
    (hb2 : (⟨y2.val.val, y2.property⟩ : A.Regular I).val ∈ A.charts.bd I)
    (p2A : GA.Foot A.transitions ∅ I (⟨y2.val.val, y2.property⟩ : A.Regular I).val (A.base yb))
    (s : O.fiber yb) (w : GA.ObsLine A.lab I R) :
    (eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y2 hn R)).hom
        (eb I ⟨yb, hyB⟩ y2 p2 (τ ⟨yb, hyB⟩ s) w) =
      castPt R y2 (regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I).symm
        (HA.pointMap R (⟨⟨y2.val.val, y2.property⟩, hb2⟩ : GA.BoundaryRegular A I) y2
          (GA.regDim A I - 1) (edgeSwapMap A (GA.boundaryRestrictionValid A) I)
          (edgeSwap_mapsTo A (GA.boundaryRestrictionValid A) I _)
          ((eqToHom (GA.chartLine_of_bd A I ⟨y2.val.val, y2.property⟩ hb2 R)).hom
            (e I yb ⟨y2.val.val, y2.property⟩ p2A s w))) := by
  have h1 : eb I ⟨yb, hyB⟩ y2 p2 (τ ⟨yb, hyB⟩ s) w =
      edgeLine A (GA.boundaryRestrictionValid A) R I y2
        (e I yb ⟨y2.val.val, y2.property⟩ p2A s w) := by
    rw [hτ ⟨yb, hyB⟩ I y2 p2]
    exact congrArg (fun φ => φ w) ((eb I ⟨yb, hyB⟩ y2 p2).apply_symm_apply _)
  rw [h1, edgeLine_eqToHom,
    mpr_eq_castPt R y2 (regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I)]
  rfl

end Swap

/-! ## The main statement -/

theorem proved_bd :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (θ : ∀ x : X,
          ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x),
      (∀ (x : X) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
          (hy : y.val ∉ A.charts.bd I)
          (hN : (chainIndex (VA.chainShift A)).f
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
          (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
          (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
          (HomologicalComplex.homologyMap
              (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                  (VA.obsCross A R u I w v) ≫
                VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                  (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
            HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
              (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                (e I x y p
                  ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                    (θ x
                      (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift A)) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) →
      ∀ (Obd : GA.OrientationSystem ↥A.boundary R)
        (eb : GA.OrientationIdentification (BdStalk.dA A) R Obd),
      GA.CompatibleIdentification (BdStalk.dA A) R Obd eb →
      ∀ (ub : GA.NormalProductLaws (BdStalk.dA A) R)
        (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x),
      (∀ (x : ↥A.boundary) (I : Finset ι) (y : (BdStalk.dA A).Regular I)
        (p : GA.Foot (BdStalk.dA A).transitions ∅ I y.val ((BdStalk.dA A).base x)),
        τ x = viaEdge A (GA.boundaryRestrictionValid A) O Obd e eb x I y p) →
      ∀ (θB : ∀ x : ↥A.boundary,
          ((VA.partialRel (BdStalk.dA A) R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (VA.vanishingOpen Obd
              (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) x),
      (∀ (x : ↥A.boundary) (y : (BdStalk.dA A).Regular I)
          (p : GA.Foot (BdStalk.dA A).transitions ∅ I y.val ((BdStalk.dA A).base x))
          (hy : y.val ∉ (BdStalk.dA A).charts.bd I)
          (hN : (chainIndex (VA.chainShift (BdStalk.dA A))).f
            (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)) = 0)
          (c : (VA.sliceChains (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)))
          (w : GA.ObsLine (BdStalk.dA A).lab I R)
          (v : GA.ObsLine (BdStalk.dA A).lab (Finset.univ \ I) R),
          (HomologicalComplex.homologyMap
              (VA.evalChains (BdStalk.dA A).lab Finset.univ _
                  (VA.sliceChainAct (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩)
                  (VA.obsCross (BdStalk.dA A) R ub I w v) ≫
                VA.toPoint (VA.sliceSupport (BdStalk.dA A) I ⟨{x}, isCompact_singleton⟩) (y, 0)
                  (VA.slice_point_mem (BdStalk.dA A) I ⟨{x}, isCompact_singleton⟩ x rfl y p))
              (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))).hom c =
            HA.pointCross R ub.leibniz y (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
              (GA.regDim (BdStalk.dA A) I) (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y hy R)).hom
                (eb I x y p
                  ((HA.aroundStalkMap (VA.vanishingIncl Obd
                      (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {x}).hom
                    (θB x
                      (((VA.twistedChains (BdStalk.dA A) R I I
                            ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift (BdStalk.dA A))) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim (BdStalk.dA A) I +
                            GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))).hom c)))) w)
                  ⊗ₜ[R] v)) →
      ∀ x0 ∈ A.boundary, x0 ∈ A.regularImage I →
      ∀ (V0 : Opens X), x0 ∈ V0 → ∀ σ : O.openModule.obj V0,
        ∃ (K : KSet X) (g : ((VA.partialAbs A R I I).obj K).homology 0) (V : Opens X)
          (hV : V ≤ V0) (hVK : (V : Set X) ⊆ K.1), x0 ∈ V ∧
          (∀ (y : X) (hy : y ∈ V), y ∉ A.boundary →
            ∃ z : ((VA.partialRel A R I I).obj ⟨{y}, isCompact_singleton⟩).homology 0,
              (HomologicalComplex.homologyMap
                  ((VA.partialIncl A R I I).app ⟨{y}, isCompact_singleton⟩) 0).hom z =
                (HA.resH (VA.partialAbs A R I I) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 (hVK hy))).hom g ∧
              (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {y}).hom
                  (θ y z) =
                (HA.openGerm O.openModule V0 y (hV hy)).hom σ) ∧
          ∀ (y : X) (hy : y ∈ V) (hyB : y ∈ A.boundary)
            (hK : ∀ z : ↥A.boundary, z ∈ ({⟨y, hyB⟩} : Set ↥A.boundary) ↔ z.val ∈ ({y} : Set X)),
            (HA.aroundStalkMap (VA.vanishingIncl Obd
                (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary))
                {(⟨y, hyB⟩ : ↥A.boundary)}).hom
              (θB ⟨y, hyB⟩
                ((HomologicalComplex.homologyMap
                    (BdStalk.psi A R I I ⟨{y}, isCompact_singleton⟩
                      ⟨{⟨y, hyB⟩}, isCompact_singleton⟩ hK) 0).hom
                  ((HA.resH (VA.partialAbs A R I I) 0 K ⟨{y}, isCompact_singleton⟩
                    (Set.singleton_subset_iff.2 (hVK hy))).hom g))) =
              τ ⟨y, hyB⟩ ((HA.openGerm O.openModule V0 y (hV hy)).hom σ) := by
  intro X _ _ _ ι _ _ d A R _ hU O _ u e he I θ hθ Obd eb heb ub τ hτ θB hθB x0 hx0B hx0I
    V0 hx0V0 σ
  classical
  haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
  -- the chart point over `x0`
  obtain ⟨y0, hy0, hfoot0⟩ := hx0I
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : A.Regular I, Y0 = ⟨y0, hy0⟩ := ⟨_, rfl⟩
  have hfootY : GA.Foot A.transitions ∅ I Y0.val (A.base x0) := by
    rw [hY0]
    exact hfoot0
  have hY0bd : Y0.val ∈ A.charts.bd I := (A.compatible.2.2.2.2.2.2 ∅ I _ _ hfootY).2 hx0B
  have hdim := (A.regular_dimension I Y0.val Y0.property).2 hY0bd
  obtain ⟨k, hk⟩ : ∃ k, GA.regDim A I = k + 1 := ⟨GA.regDim A I - 1, by unfold GA.regDim; omega⟩
  obtain ⟨q, hq⟩ : ∃ q, GA.dimE A.lab (Finset.univ \ I) = q := ⟨_, rfl⟩
  have hsum : GA.dimE A.lab (Finset.univ \ I) + GA.dimE A.lab I = GA.dimE A.lab Finset.univ :=
    Finset.sum_sdiff (Finset.subset_univ I)
  have hr : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = k + q + 1 := by omega
  have hkz : (GA.regDim A I : ℤ) = d + (GA.dimE A.lab I : ℤ) := by
    unfold GA.regDim
    omega
  have hshift : VA.chainShift A = ((k + q + 1 : ℕ) : ℤ) := by
    unfold VA.chainShift
    omega
  have hN : (chainIndex (VA.chainShift A)).f (k+q+1) = 0 := by
    show VA.chainShift A - ((k+q+1 : ℕ) : ℤ) = 0
    omega
  have hM : (chainIndex (VA.chainShift A)).f (k+q) = 1 := by
    show VA.chainShift A - ((k+q : ℕ) : ℤ) = 1
    omega
  have hθ' : ∀ (r : ℕ) (hr' : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = r)
      (x : X) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
      (hy : y.val ∉ A.charts.bd I) (hN : (chainIndex (VA.chainShift A)).f r = 0)
      (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology r)
      (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
      (HomologicalComplex.homologyMap
          (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
              (VA.obsCross A R u I w v) ≫
            VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
              (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p)) r).hom c =
        castPt R (y, (0 : GA.E A.lab (Finset.univ \ I))) hr'
          (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
              (e I x y p
                ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                  (θ x
                    (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                        (chainIndex (VA.chainShift A)) hN).inv.hom
                      ((HomologicalComplex.homologyMap
                        (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) r).hom c)))) w)
              ⊗ₜ[R] v)) := by
    intro r hr'
    subst hr'
    exact hθ
  -- the germ of `σ` near `x0`
  obtain ⟨V1, hV1⟩ : ∃ V1 : Opens X, (V1 : Set X) = (V0 : Set X) ∩ A.regularImage I :=
    ⟨⟨_, V0.2.inter (A.regularImage_open I)⟩, rfl⟩
  have hV1V0 : V1 ≤ V0 := fun z hz => by
    have hz' : z ∈ (V1 : Set X) := hz
    rw [hV1] at hz'
    exact hz'.1
  have hx0V1 : x0 ∈ V1 := by
    show x0 ∈ (V1 : Set X)
    rw [hV1]
    exact ⟨hx0V0, ⟨y0, hy0, hfoot0⟩⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : O.openModule.obj V1, ∀ (y : X) (hy : y ∈ V1),
      (HA.openGerm O.openModule V1 y hy).hom a2 =
        (HA.openGerm O.openModule V0 y (hV1V0 hy)).hom σ :=
    ⟨(O.openModule.res V0 V1 hV1V0).hom σ, fun y hy =>
      HA.openGerm_res O.openModule hV1V0 y hy σ⟩
  have hS1 : IsOpen {z : GA.RegularZero A I | z.base ∈ V1} :=
    V1.2.preimage (GA.RegularZero.pr₁ A I).continuous
  have hs1 : GA.IsPulledBackSection O
      (fun z : {z : GA.RegularZero A I | z.base ∈ V1} => z.1.base)
      (fun z => (HA.openGerm O.openModule V1 z.1.base z.2).hom a2) :=
    fun t => ⟨⊤, Set.mem_univ _, V1, fun t' => t'.val.2, a2, fun _ => rfl⟩
  have hsec := (he.1 I _ hS1).1 _ hs1
  obtain ⟨Kr, hY0Kr, hcyc⟩ := hsec ⟨⟨x0, Y0, hfootY⟩, hx0V1⟩
  obtain ⟨fI⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab I R
  obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
  obtain ⟨cyc, hcyc'⟩ := hcyc (fI.symm 1)
  obtain ⟨a0, b0, hrela, hbd, hint, hbdry⟩ := relief_data A R I Kr (GA.regDim A I) k hk
    cyc.bdChain cyc.chain cyc.bd_closed cyc.boundary_eq
  have hrepr : ∀ (y : X) (hy : y ∈ V1) (y2 : A.Regular I)
      (p2 : GA.Foot A.transitions ∅ I y2.val (A.base y)) (hy2K : y2 ∈ Kr.1)
      (hy2 : y2.val ∉ A.charts.bd I),
      RelC R ({y2}ᶜ : Set (A.Regular I)) (k+1) b0 ∧
        castPt R y2 hk ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2 R)).hom
          (e I y y2 p2 ((HA.openGerm O.openModule V0 y (hV1V0 hy)).hom σ) (fI.symm 1))) =
          cl R ({y2}ᶜ : Set (A.Regular I)) (k+1) b0 := by
    intro y hy y2 p2 hy2K hy2
    have h := hcyc' ⟨⟨y, y2, p2⟩, hy⟩ hy2K
    unfold GA.ReliefCycle.Represents at h
    rw [dif_neg hy2] at h
    dsimp only at h
    rw [ha2 y hy] at h
    exact hint y2 hy2K _ h
  obtain ⟨β, hβrel, hβ⟩ := exists_rep ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I)))
    (GA.dimE A.lab (Finset.univ \ I)) (fc.symm 1)
  -- the product chains
  obtain ⟨a1, ha1⟩ : ∃ a1 : singularChain R (BoundarySliceSpace A I)
      (k + GA.dimE A.lab (Finset.univ \ I)),
      a1 = sh R k (GA.dimE A.lab (Finset.univ \ I)) _ rfl a0 β := ⟨_, rfl⟩
  have hMq : k + GA.dimE A.lab (Finset.univ \ I) = k + q := by rw [hq]
  have hNq : k + 1 + GA.dimE A.lab (Finset.univ \ I) = k + q + 1 := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = k + q := ⟨_, rfl⟩
  have hMq' : k + GA.dimE A.lab (Finset.univ \ I) = M := by omega
  have hNq' : k + 1 + GA.dimE A.lab (Finset.univ \ I) = M + 1 := by omega
  have hr1 : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = M + 1 := by omega
  have hN1 : (chainIndex (VA.chainShift A)).f (M+1) = 0 := by rw [hMdef]; exact hN
  have hM1 : (chainIndex (VA.chainShift A)).f M = 0+1 := by rw [hMdef]; exact hM
  obtain ⟨a3, ha3⟩ : ∃ a3 : singularChain R (BoundarySliceSpace A I) M,
      a3 = sh R k (GA.dimE A.lab (Finset.univ \ I)) M hMq' a0 β := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : singularChain R (SliceSpace A I) (M+1),
      b1 = sh R (k+1) (GA.dimE A.lab (Finset.univ \ I)) (M+1) hNq' b0 β := ⟨_, rfl⟩
  have hrela3 : RelC R (((Subtype.val : GA.BoundaryRegular A I → A.Regular I) ⁻¹' Kr.1) ×ˢ
      ({0} : Set (GA.E A.lab (Finset.univ \ I))))ᶜ M a3 := by
    rw [ha3, ← shuffleSet_compl]
    exact rel_sh R u.leibniz _ _ k _ M hMq' a0 β hrela hβrel
  have hbd3 : bd R M b1 + push R M (boundarySliceIncl A I) a3 ∈
      csupp R (Kr.1 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))))ᶜ M := by
    have h1 := sh_bd_left R u.leibniz (Kr.1ᶜ : Set (A.Regular I))
      ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I))) k (GA.dimE A.lab (Finset.univ \ I)) M hMq' hNq'
      b0 β hβrel
    have h2 := sh_supp_left R (Kr.1ᶜ : Set (A.Regular I))
      ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I))) k (GA.dimE A.lab (Finset.univ \ I)) M hMq'
      (bd R k b0 + push R k ⟨Subtype.val, continuous_subtype_val⟩ a0) β hbd
    have h3 : push R M (boundarySliceIncl A I) a3 = sh R k (GA.dimE A.lab (Finset.univ \ I)) M hMq'
        (push R k ⟨Subtype.val, continuous_subtype_val⟩ a0) β := by
      rw [ha3]
      have h := push_sh R (⟨Subtype.val, continuous_subtype_val⟩ :
        C(GA.BoundaryRegular A I, A.Regular I)) (ContinuousMap.id (GA.E A.lab (Finset.univ \ I)))
        k (GA.dimE A.lab (Finset.univ \ I)) M hMq' a0 β
      rw [ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_id] at h
      exact h
    have e1 : bd R M b1 + push R M (boundarySliceIncl A I) a3 =
        (bd R M b1 - sh R k (GA.dimE A.lab (Finset.univ \ I)) M hMq' (bd R k b0) β) +
          sh R k (GA.dimE A.lab (Finset.univ \ I)) M hMq'
            (bd R k b0 + push R k ⟨Subtype.val, continuous_subtype_val⟩ a0) β := by
      rw [h3, map_add, LinearMap.add_apply]
      abel
    rw [e1, hb1, ← shuffleSet_compl]
    exact add_mem h1 h2
  -- neighbourhoods
  obtain ⟨U, K2, hUo, hK2c, hYK2, hK2U, hUKr, hK2inv, hUdis⟩ :=
    stab_nhd A I Y0 (interior Kr.1) isOpen_interior hY0Kr
  have hK2Kr : K2 ⊆ Kr.1 := hK2U.trans (hUKr.trans interior_subset)
  have hWo : IsOpen (GA.RegularZero.pr₁ A I '' {z : GA.RegularZero A I |
      z.chart ∈ ⋃ g : GA.Gamma A.lab I, GA.regCont A I g ⁻¹' interior K2}) :=
    GA.RegularZero.pr₁_isOpenMap A I _ ((isOpen_iUnion fun g =>
      isOpen_interior.preimage (GA.regCont A I g).continuous).preimage
        (GA.RegularZero.pr₂ A I).continuous)
  have hx0W : x0 ∈ GA.RegularZero.pr₁ A I '' {z : GA.RegularZero A I |
      z.chart ∈ ⋃ g : GA.Gamma A.lab I, GA.regCont A I g ⁻¹' interior K2} := by
    refine ⟨⟨x0, Y0, hfootY⟩, mem_iUnion.2 ⟨1, ?_⟩, rfl⟩
    show A.regularAct I 1 Y0 ∈ interior K2
    rw [GA.regularAct_one]
    exact hYK2
  obtain ⟨K, hKc, hx0K, hKW⟩ := exists_compact_subset hWo hx0W
  obtain ⟨KK, hKK⟩ : ∃ KK : KSet X, KK = ⟨K, hKc⟩ := ⟨_, rfl⟩
  have hKK1 : KK.1 = K := by rw [hKK]
  have hkey : ∀ x ∈ KK.1, ∀ y : A.Regular I, GA.Foot A.transitions ∅ I y.val (A.base x) →
      y ∈ U → y ∈ K2 := by
    intro x hx y p hyU
    rw [hKK1] at hx
    obtain ⟨z, hz, hzx⟩ := hKW hx
    obtain ⟨g, hg⟩ := mem_iUnion.1 hz
    change z.base = x at hzx
    have p1 : GA.Foot A.transitions ∅ I (A.regularAct I g z.chart).val (A.base x) := by
      rw [← hzx]
      exact GA.footTransport A I z.chart z.base z.foot g
    obtain ⟨g1, hg1⟩ := fib_trans A I x ⟨A.regularAct I g z.chart, p1⟩ ⟨y, p⟩
    have hg1' : A.regularAct I g1 (A.regularAct I g z.chart) = y := congrArg Subtype.val hg1
    have hmem : A.regularAct I g z.chart ∈ K2 := interior_subset hg
    by_cases h : A.regularAct I g1 Y0 = Y0
    · rw [← hg1']
      exact hK2inv g1 h _ hmem
    · exact absurd (by rw [hg1']; exact hyU) (hUdis g1 h _ (hK2U hmem))
  have hOo : IsOpen {z : GA.RegularZero A I | z.chart ∈ interior K2 ∧ z.base ∈ V1 ∧
      z.base ∈ interior K} :=
    (isOpen_interior.preimage (GA.RegularZero.pr₂ A I).continuous).inter
      (hS1.inter (isOpen_interior.preimage (GA.RegularZero.pr₁ A I).continuous))
  obtain ⟨V, hV⟩ : ∃ V : Opens X, (V : Set X) = GA.RegularZero.pr₁ A I ''
      {z : GA.RegularZero A I | z.chart ∈ interior K2 ∧ z.base ∈ V1 ∧ z.base ∈ interior K} :=
    ⟨⟨_, GA.RegularZero.pr₁_isOpenMap A I _ hOo⟩, rfl⟩
  have hx0V : x0 ∈ V := by
    show x0 ∈ (V : Set X)
    rw [hV]
    exact ⟨⟨x0, Y0, hfootY⟩, ⟨hYK2, hx0V1, hx0K⟩, rfl⟩
  have hVV1 : V ≤ V1 := fun z hz => by
    have hz' : z ∈ (V : Set X) := hz
    rw [hV] at hz'
    obtain ⟨t, ht, rfl⟩ := hz'
    exact ht.2.1
  have hVK : (V : Set X) ⊆ KK.1 := fun z hz => by
    rw [hV] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hKK1]
    exact interior_subset ht.2.2
  -- excision into the invariant neighbourhood
  have hTo : IsOpen (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))) := hUo.prod isOpen_univ
  have hCc : IsCompact (K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I)))) :=
    hK2c.prod isCompact_singleton
  have hCT : K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) ⊆
      U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))) := prod_mono hK2U (Set.subset_univ _)
  obtain ⟨jT, hjT⟩ : ∃ jT : C(↥(boundarySliceIncl A I ⁻¹' (U ×ˢ Set.univ)),
      ↥(U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))))), ∀ v, (jT v).1 = boundarySliceIncl A I v.1 :=
    ⟨⟨fun v => ⟨boundarySliceIncl A I v.1, v.2⟩,
      ((boundarySliceIncl A I).continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩
  have hC3 : boundarySliceIncl A I ⁻¹' (K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I)))) ⊆
      ((Subtype.val : GA.BoundaryRegular A I → A.Regular I) ⁻¹' Kr.1) ×ˢ ({0} : Set _) :=
    fun m hm => ⟨hK2Kr hm.1, hm.2⟩
  have hC4 : K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) ⊆ Kr.1 ×ˢ ({0} : Set _) :=
    prod_mono hK2Kr (Subset.refl _)
  obtain ⟨a', b', ha', hb', hint', hint2⟩ := cone_excision (R := R) (boundarySliceIncl A I)
    (U ×ˢ Set.univ) hTo (K2 ×ˢ {0}) hCc hCT jT hjT M a3 b1
    (ImplicitAtlas.Full.GA.Impl.ReliefStalk.rel_mono (compl_subset_compl.2 hC3) hrela3)
    (ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono (compl_subset_compl.2 hC4) M hbd3)
  obtain ⟨a4, ha4⟩ : ∃ a4 : singularChain R (BoundarySliceSpace A I) M,
      a4 = push R M (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
        (boundarySliceIncl A I ⁻¹' (U ×ˢ Set.univ))) a' := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ b4 : singularChain R (SliceSpace A I) (M+1),
      b4 = push R (M+1) (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
        (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))))) b' := ⟨_, rfl⟩
  have hTS : ∀ m ∈ U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))), m ∈ sliceSupport A I KK →
      m ∈ K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) := by
    rintro ⟨y, v⟩ ⟨hyU, -⟩ ⟨h0, x, hx, p⟩
    exact ⟨hkey x hx y p hyU, snd_eq_zero A I (y, v) h0⟩
  have hm4 : Set.MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
      (boundarySliceIncl A I ⁻¹' (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))))))
      (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
        (boundarySliceIncl A I ⁻¹' (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))))) ⁻¹'
        (boundarySliceIncl A I ⁻¹' (K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))))))ᶜ
      (boundarySliceSupport A I KK)ᶜ := fun v hv hS => hv (hTS _ v.2 hS)
  have hrela4 : RelC R (boundarySliceSupport A I KK)ᶜ M a4 := by
    rw [ha4]
    exact (pm_cl (R := R) _ hm4 ha').1
  have hbd4 : bd R M b4 + push R M (boundarySliceIncl A I) a4 ∈ csupp R (sliceSupport A I KK)ᶜ M := by
    have e1 : bd R M b4 + push R M (boundarySliceIncl A I) a4 =
        push R M (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
          (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I))))) (bd R M b' + push R M jT a') := by
      rw [map_add, hb4, ha4, push_bd, ← push_comp, ← push_comp]
      congr 2
      congr 1
      exact ContinuousMap.ext fun v => (hjT v).symm
    rw [e1]
    have hm5 : Set.MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
        (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))))
        (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl
          (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))) ⁻¹'
          (K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))))ᶜ)
        (sliceSupport A I KK)ᶜ := fun v hv hS => hv (hTS v.1 v.2 hS)
    exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_supp _ hm5 hb'
  have hb4T : b4 ∈ csupp R (U ×ˢ (Set.univ : Set (GA.E A.lab (Finset.univ \ I)))) (M+1) := by
    rw [hb4]
    exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_supp _ (A := Set.univ)
      (fun v _ => v.2) (supp_univ_mem _ _)
  -- the invariant chains
  have hU' : IsUnit (Fintype.card (GA.Gamma A.lab Finset.univ) : R) :=
    ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU
  obtain ⟨fω, hfω⟩ : ∃ fω : GA.ObsLine A.lab Finset.univ R ≃ₗ[R] R,
      fω (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) = 1 := by
    refine ⟨((GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).trans
      (TensorProduct.congr fI fc)).trans (TensorProduct.lid R R), ?_⟩
    unfold VA.obsCross
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      TensorProduct.congr_tmul, TensorProduct.lid_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, one_smul]
  obtain ⟨θω, hθω⟩ : ∃ θω : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R,
      θω.symm 1 = (fω : GA.ObsLine A.lab Finset.univ R →ₗ[R] R) := by
    refine ⟨fω.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R), ?_⟩
    rw [LinearEquiv.symm_apply_eq]
    show (1 : R) = fω (fω.symm 1)
    rw [LinearEquiv.apply_symm_apply]
  have hmb := boundarySliceChainAct_mul A R I KK
  have hms := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I KK
  obtain ⟨α, hα⟩ : ∃ α : (singularPair R (boundarySliceSupport A I KK)ᶜ).X M,
      α = pr R (boundarySliceSupport A I KK)ᶜ M a4 := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : (singularPair R (sliceSupport A I KK)ᶜ).X (M+1),
      β' = pr R (sliceSupport A I KK)ᶜ (M+1) b4 := ⟨_, rfl⟩
  have dα : (singularPair R (boundarySliceSupport A I KK)ᶜ).d M (M-1) α = 0 := by
    rw [hα, ← next_eq]
    exact hrela4
  have dβ : (singularPair R (sliceSupport A I KK)ᶜ).d (M+1) M β' =
      -(((jraw A R I KK).f M) α) := by
    rw [hβ', hα]
    refine (ImplicitAtlas.Full.HA.Impl.LocalExcision.proj_d R _ M b4).trans ?_
    rw [eq_neg_iff_add_eq_zero]
    have h1 : ((jraw A R I KK).f M) (pr R (boundarySliceSupport A I KK)ᶜ M a4) =
        pr R (sliceSupport A I KK)ᶜ M (push R M (boundarySliceIncl A I) a4) :=
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr _ _ _ _ _ _ _
    rw [h1]
    change pr R (sliceSupport A I KK)ᶜ M (bd R M b4) + _ = 0
    rw [← map_add, pr_eq_zero]
    exact hbd4
  obtain ⟨Af, hAf⟩ : ∃ Af : (boundarySliceChains A R I KK).X M,
      Af = ((fixedAvg R A.lab Finset.univ _ (boundarySliceChainAct A R I KK) θω hmb hU').f M).hom α :=
    ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : (sliceChains A R I KK).X (M+1),
      Bf = ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I KK) θω hms hU').f (M+1)).hom β' :=
    ⟨_, rfl⟩
  have dAf : (boundarySliceChains A R I KK).d M (M-1) Af = 0 := by
    have h := ConcreteCategory.congr_hom
      ((fixedAvg R A.lab Finset.univ _ (boundarySliceChainAct A R I KK) θω hmb hU').comm M (M-1)) α
    simp only [ModuleCat.comp_apply] at h
    rw [hAf]
    exact h.trans ((congrArg (ConcreteCategory.hom ((fixedAvg R A.lab Finset.univ _
      (boundarySliceChainAct A R I KK) θω hmb hU').f (M-1))) dα).trans (map_zero _))
  have dBf : (sliceChains A R I KK).d (M+1) M Bf = -(((jfix A R I KK).f M) Af) := by
    have h := ConcreteCategory.congr_hom
      ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I KK) θω hms hU').comm (M+1) M) β'
    simp only [ModuleCat.comp_apply] at h
    have hn := fixedAvg_naturality R A.lab Finset.univ _ (boundarySliceChainAct A R I KK) _
      (sliceChainAct A R I KK) (jraw A R I KK) θω hmb hU' (jraw_equivariant A R I KK) hms
    have h' := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f M) hn) α
    have h'' : ((jfix A R I KK).f M) (((fixedAvg R A.lab Finset.univ _
          (boundarySliceChainAct A R I KK) θω hmb hU').f M) α) =
        ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I KK) θω hms hU').f M)
          (((jraw A R I KK).f M) α) := h'
    rw [hBf, hAf]
    exact h.trans ((congrArg (ConcreteCategory.hom ((fixedAvg R A.lab Finset.univ _
      (sliceChainAct A R I KK) θω hms hU').f M)) dβ).trans
        ((map_neg _ _).trans (congrArg Neg.neg h''.symm)))
  obtain ⟨xM, hxM⟩ : ∃ xM : (boundaryChains A R I I KK).X M,
      xM = ((boundarySliceChainMap A R I KK).f M) Af := ⟨_, rfl⟩
  obtain ⟨yN, hyN⟩ : ∃ yN : (twistedChains A R I I KK).X (M+1),
      yN = ((sliceChainMap A R I KK).f (M+1)) Bf := ⟨_, rfl⟩
  have dxM : (boundaryChains A R I I KK).d M (M-1) xM = 0 := by
    have h := ConcreteCategory.congr_hom ((boundarySliceChainMap A R I KK).comm M (M-1)) Af
    simp only [ModuleCat.comp_apply] at h
    rw [hxM]
    exact h.trans ((congrArg (ConcreteCategory.hom
      ((boundarySliceChainMap A R I KK).f (M-1))) dAf).trans (map_zero _))
  have dyN : (twistedChains A R I I KK).d (M+1) M yN =
      -(((boundaryChainIncl A R I I KK).f M) xM) := by
    have h := ConcreteCategory.congr_hom ((sliceChainMap A R I KK).comm (M+1) M) Bf
    simp only [ModuleCat.comp_apply] at h
    have h' := ConcreteCategory.congr_hom
      (congrArg (fun f => HomologicalComplex.Hom.f f M) (jfix_square A R I KK)) Af
    have h'' : ((sliceChainMap A R I KK).f M) (((jfix A R I KK).f M) Af) =
        ((boundaryChainIncl A R I I KK).f M) (((boundarySliceChainMap A R I KK).f M) Af) := h'
    rw [hyN, hxM]
    exact h.trans ((congrArg (ConcreteCategory.hom ((sliceChainMap A R I KK).f M)) dBf).trans
      ((map_neg _ _).trans (congrArg Neg.neg h'')))
  -- the cone cycle
  obtain ⟨xc, hxc⟩ : ∃ xc : ((boundaryK A R I I).obj KK).X (0+1),
      xc = ((boundaryChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).inv xM :=
    ⟨_, rfl⟩
  obtain ⟨yc, hyc⟩ : ∃ yc : ((partialRel A R I I).obj KK).X 0,
      yc = ((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hN1).inv yN :=
    ⟨_, rfl⟩
  have hdx : ((boundaryK A R I I).obj KK).d (0+1) (0+1+1) xc = 0 := by
    rw [hxc]
    exact extend_d_zero (boundaryChains A R I I KK) (VA.chainShift A) (0+1) (0+1+1) M hM1 rfl xM
      dxM
  have hdy : ((boundaryArrow A R I I).app KK).f (0+1) xc +
      ((partialRel A R I I).obj KK).d 0 (0+1) yc = 0 := by
    have e1 : ((boundaryArrow A R I I).app KK).f (0+1) xc =
        ((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).inv
          (((boundaryChainIncl A R I I KK).f M) xM) := by
      rw [hxc]
      change (HomologicalComplex.extendMap (boundaryChainIncl A R I I KK)
        (chainIndex (VA.chainShift A))).f (0+1) _ = _
      rw [HomologicalComplex.extendMap_f _ _ hM1]
      simp only [ModuleCat.comp_apply]
      rw [show ((boundaryChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).hom
          (((boundaryChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).inv xM) = xM
        from ((boundaryChains A R I I KK).extendXIso _ hM1).inv_hom_id_apply xM]
    have e2 : ((partialRel A R I I).obj KK).d 0 (0+1) yc =
        ((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).inv
          (-(((boundaryChainIncl A R I I KK).f M) xM)) := by
      rw [hyc]
      change ((twistedChains A R I I KK).extend (chainIndex (VA.chainShift A))).d 0 (0+1) _ = _
      rw [(twistedChains A R I I KK).extend_d_eq (chainIndex (VA.chainShift A)) hN1 hM1]
      simp only [ModuleCat.comp_apply]
      rw [show ((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hN1).hom
          (((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hN1).inv yN) = yN
        from ((twistedChains A R I I KK).extendXIso _ hN1).inv_hom_id_apply yN, dyN]
    rw [e1, e2, map_neg, add_neg_cancel]
  have hz0 : ((partialAbs A R I I).obj KK).d 0 1
      ((xc, yc) : ↥(((boundaryK A R I I).obj KK).X (0+1)) × ↥(((partialRel A R I I).obj KK).X 0)) =
      0 := by
    have h := partialAbs_d A R I I KK 0 xc yc
    refine h.trans ?_
    rw [hdx, neg_zero, hdy]
    rfl
  obtain ⟨zc, hzc⟩ := exists_cycle0 ((partialAbs A R I I).obj KK) _ hz0
  -- the stabilizer and its index
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (GA.Gamma A.lab Finset.univ), ∀ g, g ∈ H ↔
      A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g) Y0 = Y0 := by
    refine ⟨{ carrier := {g | A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g) Y0 = Y0}
              one_mem' := ?one
              mul_mem' := ?mul
              inv_mem' := ?inv }, fun _ => Iff.rfl⟩
    case one =>
      show A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) 1) Y0 = Y0
      rw [map_one, GA.regularAct_one]
    case mul =>
      intro a b ha hb
      show A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) (a * b)) Y0 = Y0
      rw [map_mul, ← GA.regularAct_mul, show A.regularAct I
        (GA.gammaRes A.lab (Finset.subset_univ I) b) Y0 = Y0 from hb]
      exact ha
    case inv =>
      intro a ha
      show A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) a⁻¹) Y0 = Y0
      conv_lhs => rw [← show A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) a) Y0 = Y0
        from ha]
      rw [GA.regularAct_mul, map_inv, inv_mul_cancel, GA.regularAct_one]
  have hindex : (H.index : R) * ((↑hU'.unit⁻¹ : R) * (Nat.card H : R)) = 1 := by
    have h2 : (Nat.card H : R) * (H.index : R) = (Fintype.card (GA.Gamma A.lab Finset.univ) : R) := by
      rw [← Nat.cast_mul, H.card_mul_index, Nat.card_eq_fintype_card]
    calc (H.index : R) * ((↑hU'.unit⁻¹ : R) * (Nat.card H : R))
        = (↑hU'.unit⁻¹ : R) * ((Nat.card H : R) * (H.index : R)) := by ring
      _ = 1 := by rw [h2, IsUnit.val_inv_mul]
  refine ⟨KK, (H.index : R) • ((partialAbs A R I I).obj KK).homologyπ 0 zc, V, hVV1.trans hV1V0,
    hVK, hx0V, ?_, ?_⟩
  · intro y hyV hyB
    have hyV' : y ∈ (V : Set X) := hyV
    rw [hV] at hyV'
    obtain ⟨⟨yb, y1, p1⟩, ⟨hz1, hz2, hz3⟩, hbase⟩ := hyV'
    change yb = y at hbase
    subst hbase
    have hy1K2 : y1 ∈ K2 := interior_subset hz1
    have hy1bd : y1.val ∉ A.charts.bd I := fun h =>
      hyB ((A.compatible.2.2.2.2.2.2 ∅ I _ _ p1).1 h)
    have hyK : yb ∈ KK.1 := by
      rw [hKK1]
      exact interior_subset hz3
    let Y : KSet X := ⟨{yb}, isCompact_singleton⟩
    have hY1 : Y.1 = {yb} := rfl
    have hYK : Y.1 ⊆ KK.1 := by
      rw [hY1]
      exact Set.singleton_subset_iff.2 hyK
    -- the restrictions of the chains to the point
    have hSY : sliceSupport A I Y ⊆ sliceSupport A I KK := sliceSupport_mono A I KK Y hYK
    have hjY : push R M (boundarySliceIncl A I) a4 ∈ csupp R (sliceSupport A I Y)ᶜ M := by
      refine ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_supp _ (A := Set.univ)
        (B := (sliceSupport A I Y)ᶜ) ?_ (supp_univ_mem _ _)
      rintro m - ⟨-, x, hx, p⟩
      rw [hY1] at hx
      have hx' : x = yb := hx
      have hb : x ∈ A.boundary := (A.compatible.2.2.2.2.2.2 ∅ I _ _ p).1 m.1.property
      exact hyB (hx' ▸ hb)
    have hrelY : RelC R (sliceSupport A I Y)ᶜ (M+1) b4 := by
      rw [rel_succ]
      have e1 : bd R M b4 = (bd R M b4 + push R M (boundarySliceIncl A I) a4) -
          push R M (boundarySliceIncl A I) a4 := by abel
      rw [e1]
      exact sub_mem (ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono
        (compl_subset_compl.2 hSY) M hbd4) hjY
    have hβY : (singularPair R (sliceSupport A I Y)ᶜ).d (M+1) ((ComplexShape.down ℕ).next (M+1))
        (pr R (sliceSupport A I Y)ᶜ (M+1) b4) = 0 := hrelY
    have hmsY := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I Y
    obtain ⟨By, hBy⟩ : ∃ By : (sliceChains A R I Y).X (M+1), By =
        ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU').f (M+1)).hom
          (pr R (sliceSupport A I Y)ᶜ (M+1) b4) := ⟨_, rfl⟩
    have hByc : (sliceChains A R I Y).d (M+1) ((ComplexShape.down ℕ).next (M+1)) By = 0 := by
      have h := ConcreteCategory.congr_hom
        ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU').comm (M+1)
          ((ComplexShape.down ℕ).next (M+1))) (pr R (sliceSupport A I Y)ᶜ (M+1) b4)
      simp only [ModuleCat.comp_apply] at h
      rw [hBy]
      exact h.trans ((congrArg (ConcreteCategory.hom ((fixedAvg R A.lab Finset.univ _
        (sliceChainAct A R I Y) θω hmsY hU').f ((ComplexShape.down ℕ).next (M+1)))) hβY).trans
          (map_zero _))
    have hres : ((sliceRestrict A R I KK Y hYK).f (M+1)) Bf = By := by
      have hn := fixedAvg_naturality R A.lab Finset.univ _ (sliceChainAct A R I KK) _
        (sliceChainAct A R I Y) (sliceRawRestrict A R I KK Y hYK) θω hms hU'
        (sliceRawRestrict_equivariant A R I KK Y hYK) hmsY
      have h' := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f (M+1)) hn) β'
      have h'' : ((fixedMap R A.lab Finset.univ _ (sliceChainAct A R I KK) _ (sliceChainAct A R I Y)
            (sliceRawRestrict A R I KK Y hYK) (sliceRawRestrict_equivariant A R I KK Y hYK)).f (M+1))
            (((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I KK) θω hms hU').f (M+1)) β') =
          ((fixedAvg R A.lab Finset.univ _ (sliceChainAct A R I Y) θω hmsY hU').f (M+1))
            (((sliceRawRestrict A R I KK Y hYK).f (M+1)) β') := h'
      have h1 : ((sliceRawRestrict A R I KK Y hYK).f (M+1)) β' =
          pr R (sliceSupport A I Y)ᶜ (M+1) b4 := by
        rw [hβ']
        refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr _ _ _ _ _ _ _).trans ?_
        rw [ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_id]
      rw [hBf, hBy, ← h1]
      exact h''
    obtain ⟨cy, hcy⟩ : ∃ cy : (sliceChains A R I Y).homology (M+1),
        cy = cls (sliceChains A R I Y) (M+1) By hByc := ⟨_, rfl⟩
    obtain ⟨wy, hwy⟩ : ∃ wy : ((partialRel A R I I).obj Y).homology 0,
        wy = ((twistedChains A R I I Y).extendHomologyIso (chainIndex (VA.chainShift A)) hN1).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap A R I Y) (M+1)).hom cy) := ⟨_, rfl⟩
    have hrescyc : HomologicalComplex.homologyMap ((partialIncl A R I I).app Y) 0 wy =
        HomologicalComplex.homologyMap ((partialAbs A R I I).res KK Y hYK) 0
          (((partialAbs A R I I).obj KK).homologyπ 0 zc) := by
      have hmc := map_cycle (sliceChains A R I Y) (M+1) (sliceChainMap A R I Y) By hByc
      have hw : wy = ((twistedChains A R I I Y).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN1).inv
          (cls (twistedChains A R I I Y) (M+1) (((sliceChainMap A R I Y).f (M+1)) By) hmc) := by
        rw [hwy, hcy]
        exact congrArg _ (map_cls (sliceChains A R I Y) (M+1) (sliceChainMap A R I Y) By hByc hmc)
      obtain ⟨zw, hzw, hzw'⟩ := ext_inv_cls (twistedChains A R I I Y) (VA.chainShift A) (M+1) hN1
        (((sliceChainMap A R I Y).f (M+1)) By) hmc
      have hw' : wy = ((partialRel A R I I).obj Y).homologyπ 0 zw := hw.trans hzw'
      rw [hw', map_pi0, map_pi0]
      refine congrArg _ (iCycles0_inj _ ?_)
      rw [map_cycle0, map_cycle0, hzc]
      rw [show ((partialRel A R I I).obj Y).iCycles 0 zw =
          ((twistedChains A R I I Y).extendXIso (chainIndex (VA.chainShift A)) hN1).inv
            (((sliceChainMap A R I Y).f (M+1)) By) from hzw]
      have hxres : ((boundaryK A R I I).res KK Y hYK).f (0+1) xc = 0 := by
        have hsub : Subsingleton ((boundaryChains A R I I Y).X M) := by
          have hsup : boundarySupport A I I Y = ∅ := by
            ext p
            simp only [mem_boundarySupport, Set.mem_empty_iff_false, iff_false]
            rintro ⟨-, x, ⟨hx, hxb⟩, -⟩
            rw [hY1] at hx
            have hx' : x = yb := hx
            exact hyB (hx' ▸ hxb)
          have h0 : ∀ t : (singularPair R (boundarySupport A I I Y)ᶜ).X M, t = 0 := by
            intro t
            obtain ⟨c0, rfl⟩ := pr_surj (R := R) (boundarySupport A I I Y)ᶜ M t
            rw [pr_eq_zero, hsup, Set.compl_empty]
            exact supp_univ_mem _ c0
          have ht : ∀ t : (singularPair R (boundarySupport A I I Y)ᶜ).X M ⊗[R]
              Module.Dual R (GA.ObsLine A.lab Finset.univ R), t = 0 := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => rfl
            | tmul c φ => rw [h0 c, TensorProduct.zero_tmul]
            | add a b ha hb => rw [ha, hb, add_zero]
          refine ⟨fun c c' => ?_⟩
          apply fixedVal_injective R A.lab Finset.univ _ (boundaryChainAct A R I I Y) M
          exact (ht _).trans (ht _).symm
        have hsub' : Subsingleton (((boundaryK A R I I).obj Y).X (0+1)) :=
          ((boundaryChains A R I I Y).extendXIso (chainIndex (VA.chainShift A))
            hM1).toLinearEquiv.toEquiv.subsingleton
        exact Subsingleton.elim _ _
      have hyres : ((partialRel A R I I).res KK Y hYK).f 0 yc =
          ((twistedChains A R I I Y).extendXIso (chainIndex (VA.chainShift A)) hN1).inv
            (((sliceChainMap A R I Y).f (M+1)) By) := by
        have h1 : ((twistedRestrict A R I I KK Y hYK).f (M+1)) yN =
            ((sliceChainMap A R I Y).f (M+1)) By := by
          have h := ConcreteCategory.congr_hom
            (congrArg (fun f => HomologicalComplex.Hom.f f (M+1)) (slice_square A R I KK Y hYK)) Bf
          have h' : ((sliceChainMap A R I Y).f (M+1)) (((sliceRestrict A R I KK Y hYK).f (M+1)) Bf) =
              ((twistedRestrict A R I I KK Y hYK).f (M+1)) (((sliceChainMap A R I KK).f (M+1)) Bf) := h
          rw [hres] at h'
          rw [hyN]
          exact h'.symm
        rw [hyc]
        change (HomologicalComplex.extendMap (twistedRestrict A R I I KK Y hYK)
          (chainIndex (VA.chainShift A))).f 0 _ = _
        rw [HomologicalComplex.extendMap_f _ _ hN1]
        simp only [ModuleCat.comp_apply]
        rw [show ((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hN1).hom
            (((twistedChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hN1).inv yN) = yN
          from ((twistedChains A R I I KK).extendXIso _ hN1).inv_hom_id_apply yN, h1]
      refine (partialIncl_apply A R I I Y 0 _).trans ?_
      exact (Prod.ext hxres hyres).symm
    -- the value of the class
    obtain ⟨s, hs⟩ : ∃ s : O.fiber yb, s = (HA.openGerm O.openModule V0 yb (hV1V0 hz2)).hom σ :=
      ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : O.fiber yb, t = (HA.aroundStalkMap
        (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {yb}).hom (θ yb wy) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : O.fiber yb → pointH R (y1, (0 : GA.E A.lab (Finset.univ \ I))) (M+1),
        ∀ v, F v = castPt R (y1, (0 : GA.E A.lab (Finset.univ \ I))) hr1
          (HA.pointCross R u.leibniz y1 (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y1 hy1bd R)).hom
              (e I yb y1 p1 v (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) := ⟨_, fun _ => rfl⟩
    have Fsmul : ∀ (r : R) (v : O.fiber yb), F (r • v) = r • F v := by
      intro r v
      rw [hF, hF, map_smul, LinearMap.smul_apply, map_smul, ← TensorProduct.smul_tmul', map_smul,
        castPt_smul]
    have Finj : Function.Injective F := by
      intro v v' h
      rw [hF, hF] at h
      exact value_inj A R u O e I fI fc yb y1 p1 hy1bd (M+1) hr1 v v' h
    have hFt : (HomologicalComplex.homologyMap
        (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I Y)
            (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
          VA.toPoint (VA.sliceSupport A I Y) (y1, 0)
            (VA.slice_point_mem A I Y yb (by rw [hY1]; rfl) y1 p1)) (M+1)).hom cy = F t := by
      rw [hF, ht, hwy]
      exact hθ' (M+1) hr1 yb y1 p1 hy1bd hN1 cy (fI.symm 1) (fc.symm 1)
    have hin : ∀ g ∈ H, ∀ (y2 : A.Regular I),
        y2 = A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ y1 →
        ∀ (p2 : GA.Foot A.transitions ∅ I y2.val (A.base yb)) (hy2bd : y2.val ∉ A.charts.bd I),
          RelC R ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) (M+1) b4 ∧
            cl R ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) (M+1) b4 =
              castPt R (y2, (0 : GA.E A.lab (Finset.univ \ I))) hr1
                (HA.pointCross R u.leibniz y2 (0 : GA.E A.lab (Finset.univ \ I))
                  (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                  ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom
                    (e I yb y2 p2 s (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) := by
      intro g hmem y2 hy2 p2 hy2bd
      have hstab' : A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ Y0 = Y0 := by
        rw [← map_inv]
        exact (hH g⁻¹).1 (H.inv_mem hmem)
      have hy2K : y2 ∈ K2 := by
        rw [hy2]
        exact hK2inv _ hstab' _ hy1K2
      have hP2 : (y2, (0 : GA.E A.lab (Finset.univ \ I))) ∈
          K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) := ⟨hy2K, rfl⟩
      have hnr : (y2, (0 : GA.E A.lab (Finset.univ \ I))) ∉ Set.range (boundarySliceIncl A I) := by
        rintro ⟨m, hm⟩
        have h1 : m.1.val = y2 := congrArg Prod.fst hm
        exact hy2bd (h1 ▸ m.1.property)
      obtain ⟨-, hrelb, hclb, -⟩ := hint' _ hP2 hnr
      rw [← hb4] at hrelb hclb
      refine ⟨hrelb, ?_⟩
      have hb0 := hrepr yb hz2 y2 p2 (hK2Kr hy2K) hy2bd
      have hcross := pointCross_cl R u.leibniz y2 (0 : GA.E A.lab (Finset.univ \ I)) (k+1)
        (GA.dimE A.lab (Finset.univ \ I)) b0 β hb0.1 hβrel
      have hcl1 : cl R ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I)) (M+1)
          b1 = castPt R (y2, (0 : GA.E A.lab (Finset.univ \ I))) hNq'
            (HA.pointCross R u.leibniz y2 (0 : GA.E A.lab (Finset.univ \ I)) (k+1)
              (GA.dimE A.lab (Finset.univ \ I))
              (castPt R y2 hk ((eqToHom (GA.chartLine_of_not_bd A I y2 hy2bd R)).hom
                (e I yb y2 p2 s (fI.symm 1))) ⊗ₜ[R] fc.symm 1)) := by
        rw [hb1, cl_sh_cast, ← hcross.2, hs, hb0.2, ← hβ]
      rw [hclb, hcl1]
      simp only [pointCross_castPt', castPt_castPt]
      try rfl
    have hout : ∀ g : GA.Gamma A.lab Finset.univ, g ∉ H → ∀ m ∈ U,
        A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g) m ≠ y1 := by
      intro g hg m hm h
      exact hUdis _ (mt (hH g).2 hg) m hm (by rw [h]; exact hK2U hy1K2)
    have hFs : (HomologicalComplex.homologyMap
        (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I Y)
            (VA.obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
          VA.toPoint (VA.sliceSupport A I Y) (y1, 0)
            (VA.slice_point_mem A I Y yb (by rw [hY1]; rfl) y1 p1)) (M+1)).hom cy =
        ((↑hU'.unit⁻¹ : R) * (Nat.card H : R)) • F s := by
      rw [hF, hcy]
      exact avg_value A R u O e he I hU' fI fc fω hfω θω hθω yb Y hY1 y1 p1 hy1bd s H U (M+1) hr1
        b4 hb4T hβY hout hin By hBy hByc _
    -- conclusion
    have hFF : F ((H.index : R) • t) = F s := by
      rw [Fsmul, ← hFt, hFs, smul_smul, hindex, one_smul]
    have hts : (H.index : R) • t = s := Finj hFF
    refine ⟨(H.index : R) • wy, ?_, ?_⟩
    · have e1 : (HomologicalComplex.homologyMap ((VA.partialIncl A R I I).app Y) 0).hom
            ((H.index : R) • wy) =
          (HomologicalComplex.homologyMap ((partialAbs A R I I).res KK Y hYK) 0).hom
            ((H.index : R) • ((partialAbs A R I I).obj KK).homologyπ 0 zc) := by
        rw [map_smul, map_smul]
        exact congrArg _ hrescyc
      exact e1
    · change (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {yb}).hom
        (θ yb ((H.index : R) • wy)) = (HA.openGerm O.openModule V0 yb _).hom σ
      rw [map_smul, map_smul, ← ht]
      exact hts.trans hs
  · intro y hyV hyB hK
    have hyV' : y ∈ (V : Set X) := hyV
    rw [hV] at hyV'
    obtain ⟨⟨yb, y1, p1⟩, ⟨hz1, hz2, hz3⟩, hbase⟩ := hyV'
    change yb = y at hbase
    subst hbase
    have hy1K2 : y1 ∈ K2 := interior_subset hz1
    have hy1bd : y1.val ∈ A.charts.bd I := (A.compatible.2.2.2.2.2.2 ∅ I _ _ p1).2 hyB
    have hyK : yb ∈ KK.1 := by
      rw [hKK1]
      exact interior_subset hz3
    let Y : KSet X := ⟨{yb}, isCompact_singleton⟩
    let y' : ↥A.boundary := ⟨yb, hyB⟩
    let Y' : KSet ↥A.boundary := ⟨{y'}, isCompact_singleton⟩
    have hY1 : Y.1 = {yb} := rfl
    have hY'1 : Y'.1 = {y'} := rfl
    have hYK : Y.1 ⊆ KK.1 := by
      rw [hY1]
      exact Set.singleton_subset_iff.2 hyK
    have hY'K : ∀ z ∈ Y'.1, z.val ∈ KK.1 := fun z hz => by
      rw [hY'1] at hz
      rw [show z = y' from hz]
      exact hyK
    let y1' : (BdStalk.dA A).Regular I := ⟨⟨y1.val, hy1bd⟩, y1.property⟩
    have p1' : GA.Foot (BdStalk.dA A).transitions ∅ I y1'.val ((BdStalk.dA A).base y') :=
      (GA.foot_boundary_iff A (I := ∅) (J := I) ⟨y1.val, hy1bd⟩ ((BdStalk.dA A).base y')).mpr p1
    -- the chains of the boundary atlas
    obtain ⟨c4, hc4⟩ : ∃ c4 : singularChain R (SliceSpace (BdStalk.dA A) I) M,
        c4 = push R M (swapMap A I) a4 := ⟨_, rfl⟩
    obtain ⟨U', hU'def⟩ : ∃ U' : Set ((BdStalk.dA A).Regular I),
        U' = {z | (⟨z.val.val, z.property⟩ : A.Regular I) ∈ U} := ⟨_, rfl⟩
    have hc4U : c4 ∈ csupp R (U' ×ˢ (Set.univ : Set (GA.E (BdStalk.dA A).lab (Finset.univ \ I))))
        M := by
      rw [hc4, ha4, ← push_comp]
      refine ImplicitAtlas.Full.GA.Impl.ReliefStalk.push_supp _ (A := Set.univ) ?_
        (supp_univ_mem _ _)
      rintro v -
      refine ⟨?_, trivial⟩
      rw [hU'def]
      exact v.2.1
    have hm4' : Set.MapsTo (swapMap A I) (boundarySliceSupport A I KK)ᶜ
        (sliceSupport (BdStalk.dA A) I Y')ᶜ := swap_mapsTo A I KK Y' hY'K
    have hc4rel : RelC R (sliceSupport (BdStalk.dA A) I Y')ᶜ M c4 := by
      rw [hc4]
      exact (pm_cl (R := R) (swapMap A I) hm4' hrela4).1
    have hrB : GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I) = M := by
      rw [regDim_boundaryAtlas]
      show GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) = M
      omega
    obtain ⟨s, hs⟩ : ∃ s : O.fiber yb, s = (HA.openGerm O.openModule V0 yb (hV1V0 hz2)).hom σ :=
      ⟨_, rfl⟩
    have hout' : ∀ g : GA.Gamma A.lab Finset.univ, g ∉ H → ∀ m ∈ U',
        (BdStalk.dA A).regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g) m ≠ y1' := by
      intro g hg m hm h
      rw [hU'def] at hm
      have h' : A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)
          ⟨m.val.val, m.property⟩ = y1 :=
        congrArg (fun z : (BdStalk.dA A).Regular I => (⟨z.val.val, z.property⟩ : A.Regular I)) h
      exact hUdis _ (mt (hH g).2 hg) _ hm (by rw [h']; exact hK2U hy1K2)
    have hin' : ∀ g ∈ H, ∀ (y2 : (BdStalk.dA A).Regular I),
        y2 = (BdStalk.dA A).regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ y1' →
        ∀ (p2 : GA.Foot (BdStalk.dA A).transitions ∅ I y2.val ((BdStalk.dA A).base y'))
          (hy2bd : y2.val ∉ (BdStalk.dA A).charts.bd I),
          RelC R ({(y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)))}ᶜ :
              Set (SliceSpace (BdStalk.dA A) I)) M c4 ∧
            cl R ({(y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)))}ᶜ :
                Set (SliceSpace (BdStalk.dA A) I)) M c4 =
              castPt R (y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) hrB
                (HA.pointCross R ub.leibniz y2 (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
                  (GA.regDim (BdStalk.dA A) I) (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
                  ((eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y2 hy2bd R)).hom
                    (eb I y' y2 p2 (τ y' s) (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) := by
      intro g hmem y2 hy2 p2 hy2bd
      have hstab' : A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ Y0 = Y0 := by
        rw [← map_inv]
        exact (hH g⁻¹).1 (H.inv_mem hmem)
      obtain ⟨y2A, hy2A⟩ : ∃ z : A.Regular I, z = ⟨y2.val.val, y2.property⟩ := ⟨_, rfl⟩
      have hb2' : (⟨y2.val.val, y2.property⟩ : A.Regular I).val ∈ A.charts.bd I := y2.val.property
      have hy2eq : (⟨y2.val.val, y2.property⟩ : A.Regular I) =
          A.regularAct I (GA.gammaRes A.lab (Finset.subset_univ I) g)⁻¹ y1 :=
        congrArg (fun z : (BdStalk.dA A).Regular I => (⟨z.val.val, z.property⟩ : A.Regular I)) hy2
      have hy2K : (⟨y2.val.val, y2.property⟩ : A.Regular I) ∈ K2 := by
        rw [hy2eq]
        exact hK2inv _ hstab' _ hy1K2
      have p2A : GA.Foot A.transitions ∅ I (⟨y2.val.val, y2.property⟩ : A.Regular I).val
          (A.base yb) :=
        (GA.foot_boundary_iff A (I := ∅) (J := I) y2.val ((BdStalk.dA A).base y')).mp p2
      obtain ⟨m2, hm2def⟩ : ∃ m2 : BoundarySliceSpace A I,
          m2 = (⟨⟨y2.val.val, y2.property⟩, hb2'⟩, 0) := ⟨_, rfl⟩
      have hm2 : boundarySliceIncl A I m2 ∈ K2 ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) := by
        rw [hm2def]
        exact ⟨hy2K, rfl⟩
      obtain ⟨-, hrel4, hcl34⟩ := hint2 m2 hm2
      rw [← ha4] at hrel4 hcl34
      subst hm2def
      have hmaps : Set.MapsTo (swapMap A I)
          ({((⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I),
              (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (BoundarySliceSpace A I))
          ({(y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)))}ᶜ :
            Set (SliceSpace (BdStalk.dA A) I)) := by
        intro m hm h
        apply hm
        have h1 : edgeSwap A (GA.boundaryRestrictionValid A) I m.1 = y2 := congrArg Prod.fst h
        have h2 : m.2 = 0 := congrArg Prod.snd h
        refine Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).injective ?_) h2
        exact h1
      have h1 := pm_cl (R := R) (swapMap A I) hmaps hrel4
      rw [← hc4] at h1
      refine ⟨h1.1, ?_⟩
      -- the relief cycle at the boundary point
      have hv := hcyc' ⟨⟨yb, ⟨y2.val.val, y2.property⟩, p2A⟩, hz2⟩ (hK2Kr hy2K)
      unfold GA.ReliefCycle.Represents at hv
      rw [dif_pos hb2'] at hv
      dsimp only at hv
      rw [ha2 yb hz2, ← hs] at hv
      have hb := hbdry ⟨y2.val.val, y2.property⟩ hb2' (hK2Kr hy2K) _ hv
      have hcross := pointCross_cl R u.leibniz
        (⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I)
        (0 : GA.E A.lab (Finset.univ \ I)) k (GA.dimE A.lab (Finset.univ \ I)) a0 β hb.1 hβrel
      have hcl3 : cl R ({((⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I),
              (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (BoundarySliceSpace A I)) M a3 =
          castPt R ((⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I),
              (0 : GA.E A.lab (Finset.univ \ I))) hMq'
            (HA.pointCross R u.leibniz
              (⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I)
              (0 : GA.E A.lab (Finset.univ \ I)) k (GA.dimE A.lab (Finset.univ \ I))
              (cl R ({(⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I)}ᶜ :
                Set (GA.BoundaryRegular A I)) k a0 ⊗ₜ[R] fc.symm 1)) := by
        rw [ha3, cl_sh_cast, ← hcross.2, ← hβ]
      have hg0 : Set.MapsTo (ContinuousMap.id (GA.E A.lab (Finset.univ \ I)))
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I))) {0}ᶜ := fun _ h => h
      have hnat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
        (⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I)
        (0 : GA.E A.lab (Finset.univ \ I)) (y2 : (BdStalk.dA A).Regular I)
        (0 : GA.E A.lab (Finset.univ \ I)) (edgeSwapMap A (GA.boundaryRestrictionValid A) I)
        (ContinuousMap.id _)
        (edgeSwap_mapsTo A (GA.boundaryRestrictionValid A) I
          ⟨⟨y2.val.val, y2.property⟩, hb2'⟩) hg0 hmaps k (GA.dimE A.lab (Finset.univ \ I))
        (cl R ({(⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I)}ᶜ :
          Set (GA.BoundaryRegular A I)) k a0) (fc.symm 1)
      have hcl4 : cl R ({(y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)))}ᶜ :
            Set (SliceSpace (BdStalk.dA A) I)) M c4 =
          HA.pointMap R ((⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I),
              (0 : GA.E A.lab (Finset.univ \ I)))
            (y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) M (swapMap A I) hmaps
            (cl R ({((⟨⟨y2.val.val, y2.property⟩, hb2'⟩ : GA.BoundaryRegular A I),
              (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (BoundarySliceSpace A I)) M a3) := by
        rw [← h1.2, hcl34]
        rfl
      rw [hcl4, hcl3, pointMap_deg']
      erw [hnat]
      rw [pointMap_self, ← hb.2, pointMap_deg',
        boundary_value A R I O Obd e eb τ hτ yb hyB y2 p2 hy2bd hb2' p2A s (fI.symm 1)]
      simp only [pointCross_castPt', castPt_castPt]
      try rfl
    -- the value on the boundary slice
    have hmsB := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul
      (BdStalk.dA A) R I Y'
    obtain ⟨By', hBy'⟩ : ∃ By' : (sliceChains (BdStalk.dA A) R I Y').X M, By' =
        ((fixedAvg R A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I Y') θω hmsB hU').f M).hom
          (pr R (sliceSupport (BdStalk.dA A) I Y')ᶜ M c4) := ⟨_, rfl⟩
    have hβY' : (singularPair R (sliceSupport (BdStalk.dA A) I Y')ᶜ).d M
        ((ComplexShape.down ℕ).next M) (pr R (sliceSupport (BdStalk.dA A) I Y')ᶜ M c4) = 0 :=
      hc4rel
    have hByc' : (sliceChains (BdStalk.dA A) R I Y').d M ((ComplexShape.down ℕ).next M) By' = 0 := by
      have h := ConcreteCategory.congr_hom
        ((fixedAvg R A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I Y') θω hmsB hU').comm M
          ((ComplexShape.down ℕ).next M)) (pr R (sliceSupport (BdStalk.dA A) I Y')ᶜ M c4)
      simp only [ModuleCat.comp_apply] at h
      rw [hBy']
      exact h.trans ((congrArg (ConcreteCategory.hom ((fixedAvg R A.lab Finset.univ _
        (sliceChainAct (BdStalk.dA A) R I Y') θω hmsB hU').f ((ComplexShape.down ℕ).next M)))
          hβY').trans (map_zero _))
    have hmem' : (y1', (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) ∈
        VA.sliceSupport (BdStalk.dA A) I Y' :=
      VA.slice_point_mem (BdStalk.dA A) I Y' y' (by rw [hY'1]; rfl) y1' p1'
    have hav := avg_value (BdStalk.dA A) R ub Obd eb heb I hU' fI fc fω hfω θω hθω y' Y' hY'1 y1'
      p1' (fun h => h) (τ y' s) H U' M hrB c4 hc4U hβY' hout' hin' By' hBy' hByc' hmem'
    have hNB : (chainIndex (VA.chainShift (BdStalk.dA A))).f M = 0 := by
      show (d - 1 + (GA.dimE A.lab Finset.univ : ℤ)) - (M : ℤ) = 0
      have h2 : d + (GA.dimE A.lab Finset.univ : ℤ) = ((k + q + 1 : ℕ) : ℤ) := hshift
      push_cast at h2
      omega
    obtain ⟨cy', hcy'⟩ : ∃ cy' : (sliceChains (BdStalk.dA A) R I Y').homology M,
        cy' = cls (sliceChains (BdStalk.dA A) R I Y') M By' hByc' := ⟨_, rfl⟩
    obtain ⟨wy', hwy'⟩ : ∃ wy' : ((partialRel (BdStalk.dA A) R I I).obj Y').homology 0,
        wy' = ((twistedChains (BdStalk.dA A) R I I Y').extendHomologyIso
            (chainIndex (VA.chainShift (BdStalk.dA A))) hNB).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap (BdStalk.dA A) R I Y') M).hom cy') :=
      ⟨_, rfl⟩
    have hθB' : ∀ (r : ℕ) (hr' : GA.regDim (BdStalk.dA A) I +
          GA.dimE (BdStalk.dA A).lab (Finset.univ \ I) = r)
        (hN : (chainIndex (VA.chainShift (BdStalk.dA A))).f r = 0)
        (c : (VA.sliceChains (BdStalk.dA A) R I Y').homology r)
        (w : GA.ObsLine (BdStalk.dA A).lab I R)
        (v : GA.ObsLine (BdStalk.dA A).lab (Finset.univ \ I) R),
        (HomologicalComplex.homologyMap
            (VA.evalChains (BdStalk.dA A).lab Finset.univ _ (VA.sliceChainAct (BdStalk.dA A) R I Y')
                (VA.obsCross (BdStalk.dA A) R ub I w v) ≫
              VA.toPoint (VA.sliceSupport (BdStalk.dA A) I Y') (y1', 0) hmem') r).hom c =
          castPt R (y1', (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) hr'
            (HA.pointCross R ub.leibniz y1' (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
              (GA.regDim (BdStalk.dA A) I) (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y1' (fun h => h) R)).hom
                (eb I y' y1' p1'
                  ((HA.aroundStalkMap (VA.vanishingIncl Obd
                      (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y'}).hom
                    (θB y'
                      (((VA.twistedChains (BdStalk.dA A) R I I Y').extendHomologyIso
                          (chainIndex (VA.chainShift (BdStalk.dA A))) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap (BdStalk.dA A) R I Y') r).hom c)))) w) ⊗ₜ[R] v)) := by
      intro r hr'
      subst hr'
      intro hN c w v
      exact hθB y' y1' p1' (fun h => h) hN c w v
    obtain ⟨t', ht'⟩ : ∃ t' : Obd.fiber y', t' = (HA.aroundStalkMap (VA.vanishingIncl Obd
        (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y'}).hom (θB y' wy') :=
      ⟨_, rfl⟩
    have hts' : (H.index : R) • t' = τ y' s := by
      have h3 := hθB' M hrB hNB cy' (fI.symm 1) (fc.symm 1)
      rw [← hwy', ← ht'] at h3
      rw [hcy'] at h3
      have h4 := h3.symm.trans hav
      have h5 : t' = ((↑hU'.unit⁻¹ : R) * (Nat.card H : R)) • τ y' s := by
        refine value_inj (BdStalk.dA A) R ub Obd eb I fI fc y' y1' p1' (fun h => h) M hrB _ _ ?_
        refine h4.trans ?_
        rw [map_smul, LinearMap.smul_apply, map_smul, ← TensorProduct.smul_tmul', map_smul,
          castPt_smul]
        rfl
      rw [h5, smul_smul, hindex, one_smul]
    -- `Ψ` of the restricted cone cycle
    have hmb' := boundarySliceChainAct_mul A R I KK
    have hswap : ((swapFix A R I KK Y' hY'K).f M) Af = By' := by
      have hn := fixedAvg_naturality R A.lab Finset.univ _ (boundarySliceChainAct A R I KK) _
        (sliceChainAct (BdStalk.dA A) R I Y') (swapRaw A R I KK Y' hY'K) θω hmb hU'
        (swapRaw_equivariant A R I KK Y' hY'K) hmsB
      have h' := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f M) hn) α
      have h'' : ((swapFix A R I KK Y' hY'K).f M) (((fixedAvg R A.lab Finset.univ _
            (boundarySliceChainAct A R I KK) θω hmb hU').f M) α) =
          ((fixedAvg R A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I Y') θω hmsB hU').f M)
            (((swapRaw A R I KK Y' hY'K).f M) α) := h'
      have h1 : ((swapRaw A R I KK Y' hY'K).f M) α =
          pr R (sliceSupport (BdStalk.dA A) I Y')ᶜ M c4 := by
        rw [hα, hc4]
        exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr _ _ _ _ _ _ _
      rw [hAf, hBy', ← h1]
      exact h''
    have h2 : ((BdStalk.chainFwd A R I I Y Y' hK).f M)
          (((boundaryRestrict A R I I KK Y hYK).f M) xM) =
        ((sliceChainMap (BdStalk.dA A) R I Y').f M) By' := by
      have hsq := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f M)
        (swapFix_square A R I KK Y Y' hYK hK hY'K)) Af
      rw [hxM, ← hswap]
      exact hsq.symm
    have hpsi : HomologicalComplex.homologyMap (BdStalk.psi A R I I Y Y' hK) 0
        (HomologicalComplex.homologyMap ((partialAbs A R I I).res KK Y hYK) 0
          (((partialAbs A R I I).obj KK).homologyπ 0 zc)) = wy' := by
      have hmc := map_cycle (sliceChains (BdStalk.dA A) R I Y') M
        (sliceChainMap (BdStalk.dA A) R I Y') By' hByc'
      have hw : wy' = ((twistedChains (BdStalk.dA A) R I I Y').extendHomologyIso
          (chainIndex (VA.chainShift (BdStalk.dA A))) hNB).inv
          (cls (twistedChains (BdStalk.dA A) R I I Y') M
            (((sliceChainMap (BdStalk.dA A) R I Y').f M) By') hmc) := by
        rw [hwy', hcy']
        exact congrArg _ (map_cls (sliceChains (BdStalk.dA A) R I Y') M
          (sliceChainMap (BdStalk.dA A) R I Y') By' hByc' hmc)
      obtain ⟨zw, hzw, hzw'⟩ := ext_inv_cls (twistedChains (BdStalk.dA A) R I I Y')
        (VA.chainShift (BdStalk.dA A)) M hNB (((sliceChainMap (BdStalk.dA A) R I Y').f M) By') hmc
      have hw' : wy' = ((partialRel (BdStalk.dA A) R I I).obj Y').homologyπ 0 zw := hw.trans hzw'
      rw [hw', map_pi0, map_pi0]
      refine congrArg _ (iCycles0_inj _ ?_)
      rw [map_cycle0, map_cycle0, hzc]
      rw [show ((partialRel (BdStalk.dA A) R I I).obj Y').iCycles 0 zw =
          ((twistedChains (BdStalk.dA A) R I I Y').extendXIso
            (chainIndex (VA.chainShift (BdStalk.dA A))) hNB).inv
            (((sliceChainMap (BdStalk.dA A) R I Y').f M) By') from hzw]
      have hxr : ((boundaryK A R I I).res KK Y hYK).f (0+1) xc =
          ((boundaryChains A R I I Y).extendXIso (chainIndex (VA.chainShift A)) hM1).inv
            (((boundaryRestrict A R I I KK Y hYK).f M) xM) := by
        rw [hxc]
        change (HomologicalComplex.extendMap (boundaryRestrict A R I I KK Y hYK)
          (chainIndex (VA.chainShift A))).f (0+1) _ = _
        rw [HomologicalComplex.extendMap_f _ _ hM1]
        simp only [ModuleCat.comp_apply]
        rw [show ((boundaryChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).hom
            (((boundaryChains A R I I KK).extendXIso (chainIndex (VA.chainShift A)) hM1).inv xM) =
              xM
          from ((boundaryChains A R I I KK).extendXIso _ hM1).inv_hom_id_apply xM]
      change (BdStalk.psi A R I I Y Y' hK).f 0
        ((((boundaryK A R I I).res KK Y hYK).f (0+1) xc,
          ((partialRel A R I I).res KK Y hYK).f 0 yc) :
          ↥(((boundaryK A R I I).obj Y).X (0+1)) × ↥(((partialRel A R I I).obj Y).X 0)) = _
      rw [BdStalk.psi_apply, Int.negOnePow_zero, Units.val_one, one_smul, hxr,
        shF_inv A R I Y Y' hK M hM1 hNB, h2]
    change (HA.aroundStalkMap (VA.vanishingIncl Obd
        (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y'}).hom
      (θB y' (HomologicalComplex.homologyMap (BdStalk.psi A R I I Y Y' hK) 0
        (HomologicalComplex.homologyMap ((partialAbs A R I I).res KK Y hYK) 0
          ((H.index : R) • ((partialAbs A R I I).obj KK).homologyπ 0 zc)))) =
      τ y' ((HA.openGerm O.openModule V0 yb (hV1V0 hz2)).hom σ)
    rw [map_smul, map_smul, map_smul, map_smul, hpsi, ← ht', ← hs]
    exact hts'

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (θ : ∀ x : X,
          ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x),
      (∀ (x : X) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
          (hy : y.val ∉ A.charts.bd I)
          (hN : (chainIndex (VA.chainShift A)).f
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
          (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
          (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
          (HomologicalComplex.homologyMap
              (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                  (VA.obsCross A R u I w v) ≫
                VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                  (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
            HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
              (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                (e I x y p
                  ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                    (θ x
                      (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift A)) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) →
      ∀ x0 ∈ A.boundary, x0 ∈ A.regularImage I →
      ∀ (V0 : Opens X), x0 ∈ V0 → ∀ σ : O.openModule.obj V0,
        ∃ (K : KSet X) (g : ((VA.partialAbs A R I I).obj K).homology 0) (V : Opens X)
          (hV : V ≤ V0) (hVK : (V : Set X) ⊆ K.1), x0 ∈ V ∧
          ∀ (y : X) (hy : y ∈ V), y ∉ A.boundary →
            ∃ z : ((VA.partialRel A R I I).obj ⟨{y}, isCompact_singleton⟩).homology 0,
              (HomologicalComplex.homologyMap
                  ((VA.partialIncl A R I I).app ⟨{y}, isCompact_singleton⟩) 0).hom z =
                (HA.resH (VA.partialAbs A R I I) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 (hVK hy))).hom g ∧
              (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {y}).hom
                  (θ y z) =
                (HA.openGerm O.openModule V0 y (hV hy)).hom σ := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo u e he I θ hθ x0 hx0B hx0I V0 hx0V0 σ
  classical
  have hex : GA.OrientationExists A R := fun _ _ => ⟨O, e, he⟩
  obtain ⟨Obd, eb, heb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.boundaryOrientationExists
      ι X d A R (GA.boundaryRestrictionValid A) hex hex (BdStalk.dA_locallyOrientable A hlo)
  obtain ⟨τ, hτ, -⟩ := ImplicitAtlas.Full.GA.Impl.BoundaryExact.stalkIso A
    (GA.boundaryRestrictionValid A) O Obd e he eb heb
  have ub : GA.NormalProductLaws (BdStalk.dA A) R :=
    normalProductLaws ι ↥A.boundary (d - 1) (BdStalk.dA A) R
  obtain ⟨θB, -, hθB⟩ := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag.proved
    ↥A.boundary ι (d - 1) (BdStalk.dA A) R hU Obd (BdStalk.dA_locallyOrientable A hlo) ub eb heb I
  obtain ⟨K, g, V, hV, hVK, hx0V, hint, -⟩ := proved_bd X ι d A R hU O hlo u e he I θ hθ
    Obd eb heb ub τ hτ θB hθB x0 hx0B hx0I V0 hx0V0 σ
  exact ⟨K, g, V, hV, hVK, hx0V, hint⟩

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Stokes
