import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison.Local
import ImplicitAtlas.Impl.Full.HA.ExtensionCounit.Main
import ImplicitAtlas.Impl.Full.HA.ExtensionStalk.Main
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# The stalk comparison `H⁰F•({q}) ≅ (j_! j^* o_M)_q`

For every point `q` of `M` the stalk of `H⁰F•` at `q` is identified with the stalk at `q` of the
sheaf `j_! j^* o_M`.  The identification is given on local classes by the orientation sections
`sig`.  Also: the stalk of the presheaf inverse image at `x` is the stalk at `f x`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.HA.Impl.AroundKernel (exists_rep)

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

variable (R : Type) [CommRing R]

/-! ## Stalks of the presheaf inverse image -/

section Raw

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
  (F : OpenModule R Y) (x : X)

def pointStalk : openStalk (rawInverseOpen f F) x ⟶ openStalk F (f x) :=
  colimit.desc (openAroundDiagram (rawInverseOpen f F) {x})
    { pt := openStalk F (f x)
      ι :=
        { app := fun V => aroundRes F (show ({f x} : Set Y) ⊆ f '' V.unop.1.1 from
            singleton_subset_iff.mpr ⟨x, V.unop.2 rfl, rfl⟩)
          naturality := by
            intro V V' i
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact aroundRes_comp F _ _ } }

theorem pointStalk_germ (V : Opens X) (hx : x ∈ V) (b : (rawInverseOpen f F).obj V) :
    pointStalk R f F x (openGerm (rawInverseOpen f F) V x hx b) =
      aroundRes F (show ({f x} : Set Y) ⊆ f '' V.1 from
        singleton_subset_iff.mpr ⟨x, hx, rfl⟩) b := by
  have e : openGerm (rawInverseOpen f F) V x hx ≫ pointStalk R f F x =
      aroundRes F (show ({f x} : Set Y) ⊆ f '' V.1 from
        singleton_subset_iff.mpr ⟨x, hx, rfl⟩) := by
    unfold openGerm pointStalk
    exact colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom e b

def toRaw : openStalk F (f x) ⟶ openStalk (rawInverseOpen f F) x :=
  colimit.desc (openAroundDiagram F {f x})
    { pt := openStalk (rawInverseOpen f F) x
      ι :=
        { app := fun W =>
            colimit.ι (openAroundDiagram F (f '' (Opens.comap f W.unop.1).1))
              (op ⟨W.unop.1, image_preimage_subset _ _⟩) ≫
            openGerm (rawInverseOpen f F) (Opens.comap f W.unop.1) x (W.unop.2 rfl)
          naturality := by
            intro W W' i
            have h : W'.unop.1 ≤ W.unop.1 := leOfHom i.unop
            have hc : Opens.comap f W'.unop.1 ≤ Opens.comap f W.unop.1 := fun z hz => h hz
            have e1 : F.res W.unop.1 W'.unop.1 h ≫
                colimit.ι (openAroundDiagram F (f '' (Opens.comap f W'.unop.1).1))
                  (op ⟨W'.unop.1, image_preimage_subset _ _⟩) =
                colimit.ι (openAroundDiagram F (f '' (Opens.comap f W'.unop.1).1))
                  (op ⟨W.unop.1, (image_preimage_subset _ _).trans h⟩) :=
              colimit.w (openAroundDiagram F (f '' (Opens.comap f W'.unop.1).1))
                (homOfLE (show (⟨W'.unop.1, image_preimage_subset _ _⟩ :
                  OpenAround (f '' (Opens.comap f W'.unop.1).1)) ≤
                  ⟨W.unop.1, (image_preimage_subset _ _).trans h⟩ from h)).op
            have e2 : openGerm (rawInverseOpen f F) (Opens.comap f W.unop.1) x (W.unop.2 rfl) =
                (rawInverseOpen f F).res (Opens.comap f W.unop.1) (Opens.comap f W'.unop.1) hc ≫
                  openGerm (rawInverseOpen f F) (Opens.comap f W'.unop.1) x (W'.unop.2 rfl) := by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro a
              exact (openGerm_res (rawInverseOpen f F) hc x (W'.unop.2 rfl) a).symm
            have e3 : colimit.ι (openAroundDiagram F (f '' (Opens.comap f W.unop.1).1))
                  (op ⟨W.unop.1, image_preimage_subset _ _⟩) ≫
                (rawInverseOpen f F).res (Opens.comap f W.unop.1) (Opens.comap f W'.unop.1) hc =
                colimit.ι (openAroundDiagram F (f '' (Opens.comap f W'.unop.1).1))
                  (op ⟨W.unop.1, (image_preimage_subset _ _).trans h⟩) :=
              aroundRes_ι F _ _
            refine Eq.trans ?_ (Category.comp_id _).symm
            show F.res W.unop.1 W'.unop.1 h ≫
                (colimit.ι (openAroundDiagram F (f '' (Opens.comap f W'.unop.1).1))
                  (op ⟨W'.unop.1, image_preimage_subset _ _⟩) ≫
                openGerm (rawInverseOpen f F) (Opens.comap f W'.unop.1) x (W'.unop.2 rfl)) =
              colimit.ι (openAroundDiagram F (f '' (Opens.comap f W.unop.1).1))
                (op ⟨W.unop.1, image_preimage_subset _ _⟩) ≫
              openGerm (rawInverseOpen f F) (Opens.comap f W.unop.1) x (W.unop.2 rfl)
            rw [← Category.assoc, e1, e2, ← Category.assoc, e3] } }

theorem toRaw_germ (W : Opens Y) (hW : f x ∈ W) (a : F.obj W) :
    toRaw R f F x (openGerm F W (f x) hW a) =
      openGerm (rawInverseOpen f F) (Opens.comap f W) x hW
        (colimit.ι (openAroundDiagram F (f '' (Opens.comap f W).1))
          (op ⟨W, image_preimage_subset _ _⟩) a) := by
  have e : openGerm F W (f x) hW ≫ toRaw R f F x =
      colimit.ι (openAroundDiagram F (f '' (Opens.comap f W).1))
        (op ⟨W, image_preimage_subset _ _⟩) ≫
      openGerm (rawInverseOpen f F) (Opens.comap f W) x hW := by
    unfold openGerm toRaw
    exact colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom e a

theorem pointStalk_toRaw (a : openStalk F (f x)) :
    pointStalk R f F x (toRaw R f F x a) = a := by
  obtain ⟨W, hW, b, rfl⟩ := exists_rep F {f x} a
  show pointStalk R f F x (toRaw R f F x (openGerm F W (f x) (hW rfl) b)) =
    openGerm F W (f x) (hW rfl) b
  rw [toRaw_germ, pointStalk_germ]
  exact ConcreteCategory.congr_hom
    (aroundRes_ι F (show ({f x} : Set Y) ⊆ f '' (Opens.comap f W).1 from
      singleton_subset_iff.mpr ⟨x, hW rfl, rfl⟩)
      (op (⟨W, image_preimage_subset _ _⟩ : OpenAround (f '' (Opens.comap f W).1)))) b

theorem toRaw_surj : Function.Surjective (toRaw R f F x) := by
  intro a
  obtain ⟨V, hV, b, rfl⟩ := exists_rep (rawInverseOpen f F) {x} a
  obtain ⟨U, hU, c, rfl⟩ := exists_rep F (f '' V.1) b
  have hxV : x ∈ V := hV rfl
  have hfx : f x ∈ U := hU ⟨x, hxV, rfl⟩
  refine ⟨openGerm F U (f x) hfx c, ?_⟩
  rw [toRaw_germ]
  show openGerm (rawInverseOpen f F) (Opens.comap f U) x hfx
      (colimit.ι (openAroundDiagram F (f '' (Opens.comap f U).1))
        (op ⟨U, image_preimage_subset _ _⟩) c) =
    openGerm (rawInverseOpen f F) V x hxV
      (colimit.ι (openAroundDiagram F (f '' V.1)) (op ⟨U, hU⟩) c)
  set Q : Opens X := V ⊓ Opens.comap f U with hQ
  have q1 : Q ≤ V := inf_le_left
  have q2 : Q ≤ Opens.comap f U := inf_le_right
  have hxQ : x ∈ Q := ⟨hxV, hfx⟩
  have hQU : f '' Q.1 ⊆ U.1 := (image_mono (show Q.1 ⊆ V.1 from q1)).trans hU
  have r1 : (rawInverseOpen f F).res V Q q1
      (colimit.ι (openAroundDiagram F (f '' V.1)) (op ⟨U, hU⟩) c) =
      colimit.ι (openAroundDiagram F (f '' Q.1)) (op ⟨U, hQU⟩) c :=
    ConcreteCategory.congr_hom
      (aroundRes_ι F (image_mono (show Q.1 ⊆ V.1 from q1)) (op ⟨U, hU⟩)) c
  have r2 : (rawInverseOpen f F).res (Opens.comap f U) Q q2
      (colimit.ι (openAroundDiagram F (f '' (Opens.comap f U).1))
        (op ⟨U, image_preimage_subset _ _⟩) c) =
      colimit.ι (openAroundDiagram F (f '' Q.1)) (op ⟨U, hQU⟩) c :=
    ConcreteCategory.congr_hom
      (aroundRes_ι F (image_mono (show Q.1 ⊆ (Opens.comap f U).1 from q2))
        (op ⟨U, image_preimage_subset _ _⟩)) c
  refine (openGerm_res (rawInverseOpen f F) q2 x hxQ _).symm.trans ?_
  refine Eq.trans ?_ (openGerm_res (rawInverseOpen f F) q1 x hxQ _)
  rw [r1, r2]

end Raw

/-! ## Interior points are dense -/

variable (p : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (p+1)) M] (N : Set M)

theorem exists_int (W : Opens M) (q : M) (hq : q ∈ W) :
    ∃ x : M, x ∈ W ∧ x ∈ interiorPoints (p+1) M := by
  obtain ⟨e, he, hqs⟩ : ∃ e ∈ atlas (EuclideanHalfSpace (p+1)) M, q ∈ e.source :=
    ⟨chartAt _ q, chart_mem_atlas _ q, mem_chart_source _ q⟩
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' W.1) := e.isOpen_inter_preimage_symm W.2
  have hmem : ∀ t : ℝ, 0 ≤ ((e q).1 + (max t 0) • e0 p) 0 := fun t => by
    rw [add_smul_e0_zero]
    exact add_nonneg (e q).2 (le_max_right _ _)
  let γ : ℝ → EuclideanHalfSpace (p+1) := fun t => ⟨(e q).1 + (max t 0) • e0 p, hmem t⟩
  have hγ : Continuous γ := Continuous.subtype_mk
    (continuous_const.add ((continuous_id.max continuous_const).smul continuous_const)) _
  have h0 : γ 0 = e q := Subtype.ext (by
    show (e q).1 + (max (0:ℝ) 0) • e0 p = (e q).1
    rw [max_self, zero_smul, add_zero])
  have hm : (0:ℝ) ∈ γ ⁻¹' (e.target ∩ e.symm ⁻¹' W.1) := by
    show γ 0 ∈ e.target ∧ e.symm (γ 0) ∈ W.1
    rw [h0]
    refine ⟨e.map_source hqs, ?_⟩
    rw [e.left_inv hqs]
    exact hq
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp (hO.preimage hγ) 0 hm
  have ht : (ε/2) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith : 0 ≤ ε/2)]
    linarith
  have h : γ (ε/2) ∈ e.target ∧ e.symm (γ (ε/2)) ∈ W.1 := hεO ht
  refine ⟨e.symm (γ (ε/2)), h.2, ?_⟩
  refine (ImplicitAtlas.Full.XP.ReliefStalks.interiorPoints_iff_chart e he
    (e.map_target h.1)).mpr ?_
  rw [e.right_inv h.1]
  show 0 < ((e q).1 + (max (ε/2) 0) • e0 p) 0
  rw [add_smul_e0_zero, max_eq_left (by linarith : 0 ≤ ε/2)]
  have h2 : 0 ≤ (e q).1 0 := (e q).2
  linarith

/-! ## The comparison with `o_M` -/

set_option quotPrecheck false

local notation "II" => ↥(interiorPoints (p+1) M)
local notation "jI" => interiorInclusion (p+1) M
local notation "oM" => orientationM R (p+1) M
local notation "jU" => openInclusion (interiorUnionOpen (p+1) M N)
local notation "hjU" => interiorUnionOpen_isOpenEmbedding (p+1) M N
local notation "AA" => extensionByZero jU hjU (inverseOpen jU oM)

theorem oM_sheaf : OpenSheafCondition oM :=
  openSheafCondition_directOpen (interiorInclusion (p+1) M)
    (orientation_sheaf (interior_charts (p+1) M))

theorem lift_data (hNc : IsClosed N) (q : M) (c : H0 R p N {q}) :
    ∃ (L : KSet M) (h : H0 R p N L.1) (m : {q} ⊆ L.1), {q} ⊆ interior L.1 ∧
      resS R p N L.1 {q} m h = c := by
  obtain ⟨L, hL, m, b, hb⟩ := cont_surj R p N hNc ⟨{q}, isCompact_singleton⟩ c
  exact ⟨L, b, m, hL, hb⟩

theorem germ_sig_eq (hNc : IsClosed N) (hN : N ⊆ boundaryPoints (p+1) M) (q : M)
    (L1 L2 : KSet M) (h1 : H0 R p N L1.1) (h2 : H0 R p N L2.1) (W1 W2 : Opens M)
    (hW1 : W1.1 ⊆ L1.1) (hW2 : W2.1 ⊆ L2.1) (hq1 : q ∈ W1) (hq2 : q ∈ W2)
    (m1 : {q} ⊆ L1.1) (m2 : {q} ⊆ L2.1)
    (e : resS R p N L1.1 {q} m1 h1 = resS R p N L2.1 {q} m2 h2) :
    openGerm oM W1 q hq1 (sig R p N hN L1.1 W1 hW1 h1) =
      openGerm oM W2 q hq2 (sig R p N hN L2.1 W2 hW2 h2) := by
  let L0 : KSet M := ⟨L1.1 ∩ L2.1, L1.2.inter L2.2⟩
  have l1 : L0.1 ⊆ L1.1 := inter_subset_left
  have l2 : L0.1 ⊆ L2.1 := inter_subset_right
  have hq0 : ({q} : Set M) ⊆ interior L0.1 := by
    rw [singleton_subset_iff]
    have s1 : W1.1 ∩ W2.1 ⊆ L0.1 := fun z hz => ⟨hW1 hz.1, hW2 hz.2⟩
    exact interior_maximal s1 (W1.2.inter W2.2) ⟨hq1, hq2⟩
  have m0 : ({q} : Set M) ⊆ L0.1 := hq0.trans interior_subset
  set d : H0 R p N L0.1 := resS R p N L1.1 L0.1 l1 h1 - resS R p N L2.1 L0.1 l2 h2 with hd
  have hd0 : resS R p N L0.1 {q} m0 d = 0 := by
    rw [hd, map_sub, resS_resS, resS_resS]
    exact sub_eq_zero.mpr e
  obtain ⟨L3, hq3, g, hg⟩ := cont_zero R p N hNc ⟨{q}, isCompact_singleton⟩ L0 hq0 d hd0
  have e3 : resS R p N L1.1 L3.1 (g.trans l1) h1 = resS R p N L2.1 L3.1 (g.trans l2) h2 := by
    rw [hd, map_sub, resS_resS, resS_resS] at hg
    exact sub_eq_zero.mp hg
  let W3 : Opens M := W1 ⊓ W2 ⊓ ⟨interior L3.1, isOpen_interior⟩
  have w1 : W3 ≤ W1 := inf_le_left.trans inf_le_left
  have w2 : W3 ≤ W2 := inf_le_left.trans inf_le_right
  have w3 : W3.1 ⊆ L3.1 := fun z hz => interior_subset hz.2
  have hqW : q ∈ W3 := ⟨⟨hq1, hq2⟩, hq3 rfl⟩
  have k : ∀ (L : KSet M) (h : H0 R p N L.1) (W : Opens M) (hW : W.1 ⊆ L.1) (hq : q ∈ W)
      (w : W3 ≤ W) (i : L3.1 ⊆ L.1),
      openGerm oM W q hq (sig R p N hN L.1 W hW h) =
        openGerm oM W3 q hqW (sig R p N hN L3.1 W3 w3 (resS R p N L.1 L3.1 i h)) := by
    intro L h W hW hq w i
    rw [sig_resS R p N hN L.1 L3.1 W3 w3 i h]
    refine (openGerm_res oM w q hqW _).symm.trans ?_
    rw [sig_res]
  rw [k L1 h1 W1 hW1 hq1 w1 (g.trans l1), k L2 h2 W2 hW2 hq2 w2 (g.trans l2), e3]

def θfun (hNc : IsClosed N) (hN : N ⊆ boundaryPoints (p+1) M) (q : M) (c : H0 R p N {q}) :
    openStalk oM q :=
  openGerm oM ⟨interior (lift_data R p N hNc q c).choose.1, isOpen_interior⟩ q
    ((lift_data R p N hNc q c).choose_spec.choose_spec.choose_spec.1 rfl)
    (sig R p N hN (lift_data R p N hNc q c).choose.1
      ⟨interior (lift_data R p N hNc q c).choose.1, isOpen_interior⟩ interior_subset
      (lift_data R p N hNc q c).choose_spec.choose)

theorem θfun_eq (hNc : IsClosed N) (hN : N ⊆ boundaryPoints (p+1) M) (q : M) (c : H0 R p N {q})
    (L : KSet M) (h : H0 R p N L.1) (W : Opens M) (hW : W.1 ⊆ L.1) (hq : q ∈ W) (m : {q} ⊆ L.1)
    (e : resS R p N L.1 {q} m h = c) :
    θfun R p N hNc hN q c = openGerm oM W q hq (sig R p N hN L.1 W hW h) :=
  germ_sig_eq R p N hNc hN q _ L _ h _ W interior_subset hW _ hq _ m
    ((lift_data R p N hNc q c).choose_spec.choose_spec.choose_spec.2.trans e.symm)

def θ (hNc : IsClosed N) (hN : N ⊆ boundaryPoints (p+1) M) (q : M) :
    H0 R p N {q} →ₗ[R] openStalk oM q where
  toFun := θfun R p N hNc hN q
  map_add' c c' := by
    obtain ⟨L1, h1, m1, i1, e1⟩ := lift_data R p N hNc q c
    obtain ⟨L2, h2, m2, i2, e2⟩ := lift_data R p N hNc q c'
    let L0 : KSet M := ⟨L1.1 ∩ L2.1, L1.2.inter L2.2⟩
    have l1 : L0.1 ⊆ L1.1 := inter_subset_left
    have l2 : L0.1 ⊆ L2.1 := inter_subset_right
    have m0 : ({q} : Set M) ⊆ L0.1 := subset_inter m1 m2
    let W : Opens M := ⟨interior L0.1, isOpen_interior⟩
    have hq : q ∈ W := by
      show q ∈ interior (L1.1 ∩ L2.1)
      rw [interior_inter]
      exact ⟨i1 rfl, i2 rfl⟩
    have hW : W.1 ⊆ L0.1 := interior_subset
    have f1 : resS R p N L0.1 {q} m0 (resS R p N L1.1 L0.1 l1 h1) = c := by
      rw [resS_resS]
      exact e1
    have f2 : resS R p N L0.1 {q} m0 (resS R p N L2.1 L0.1 l2 h2) = c' := by
      rw [resS_resS]
      exact e2
    have f3 : resS R p N L0.1 {q} m0
        (resS R p N L1.1 L0.1 l1 h1 + resS R p N L2.1 L0.1 l2 h2) = c + c' := by
      rw [map_add, f1, f2]
    show θfun R p N hNc hN q (c + c') = θfun R p N hNc hN q c + θfun R p N hNc hN q c'
    rw [θfun_eq R p N hNc hN q c L0 _ W hW hq m0 f1,
      θfun_eq R p N hNc hN q c' L0 _ W hW hq m0 f2,
      θfun_eq R p N hNc hN q (c + c') L0 _ W hW hq m0 f3, map_add, map_add]
  map_smul' r c := by
    obtain ⟨L, h, m, i, e⟩ := lift_data R p N hNc q c
    let W : Opens M := ⟨interior L.1, isOpen_interior⟩
    have f : resS R p N L.1 {q} m (r • h) = r • c := by rw [map_smul, e]
    show θfun R p N hNc hN q (r • c) = r • θfun R p N hNc hN q c
    rw [θfun_eq R p N hNc hN q (r • c) L (r • h) W interior_subset (i rfl) m f,
      θfun_eq R p N hNc hN q c L h W interior_subset (i rfl) m e, map_smul, map_smul]

theorem θ_inj (hNt : IsTameBoundarySubmanifold (p+1) M N) (q : M)
    (hq : q ∈ interiorUnion (p+1) M N) : Function.Injective (θ R p N hNt.2.1 hNt.1 q) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨L, U, hUL, h0, hqU, -, -, -, hgen, hmul⟩ :=
    local_gen R p N hNt q hq ⊤ trivial c
  have m : ({q} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hUL hqU)
  obtain ⟨t, ht⟩ := hmul m
  have f : resS R p N L.1 {q} m (t • h0) = c := by rw [map_smul, ← ht]
  have e : θ R p N hNt.2.1 hNt.1 q c =
      openGerm oM U q hqU (sig R p N hNt.1 L.1 U hUL (t • h0)) :=
    θfun_eq R p N hNt.2.1 hNt.1 q c L (t • h0) U hUL hqU m f
  rw [hc] at e
  obtain ⟨W, hqW, hWU, hz⟩ :=
    (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff oM U q hqU _).mp e.symm
  rw [sig_res] at hz
  obtain ⟨x, hxW, hxi⟩ := exists_int p W q hqW
  let q1 : II := ⟨x, hxi⟩
  have hxU : x ∈ U := hWU hxW
  have hxL : ({x} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hUL hxU)
  have h1 : IsGen R (resS R p N L.1 {x} hxL h0) :=
    (isGen_evP_iff R p N hNt.1 L.1 U hUL q1 hxU h0 x rfl hxL).mp (hgen q1 hxU)
  have hWL : W.1 ⊆ L.1 := fun z hz => hUL (hWU hz)
  have h2 : resS R p N L.1 {x} hxL (t • h0) = 0 := by
    have ev := EE_evP R p N hNt.1 L.1 W hWL q1 hxW (t • h0)
    rw [hz, map_zero, map_zero] at ev
    have i1 : ({x} : Set M) ⊆ (jK p ⟨{q1}, isCompact_singleton⟩).1 := by
      rw [jK_point]
      exact Subset.rfl
    rw [← resS_resS R p N L.1 (jK p ⟨{q1}, isCompact_singleton⟩).1 {x}
      (jK_sub p hWL _ (singleton_subset_iff.mpr hxW)) i1, ← ev, map_zero]
  have ht0 : t = 0 := by
    rw [map_smul] at h2
    exact h1.injective (h2.trans (zero_smul R _).symm)
  rw [ht, ht0, zero_smul]

theorem θ_surj (hNt : IsTameBoundarySubmanifold (p+1) M N) (q : M)
    (hq : q ∈ interiorUnion (p+1) M N) : Function.Surjective (θ R p N hNt.2.1 hNt.1 q) := by
  intro a
  obtain ⟨W, hW, s, rfl⟩ := exists_rep oM {q} a
  have hqW : q ∈ W := hW rfl
  obtain ⟨L, U, hUL, h0, hqU, -, hUW, hconn, hgen, -⟩ :=
    local_gen R p N hNt q hq W hqW 0
  have m : ({q} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hUL hqU)
  obtain ⟨x, hxU, hxi⟩ := exists_int p U q hqU
  obtain ⟨r, hr⟩ := eq_smul_of_gen R p (pre p U) hconn ((oM).res W U hUW s)
    (sig R p N hNt.1 L.1 U hUL h0) hgen ⟨x, hxi⟩ hxU
  refine ⟨r • resS R p N L.1 {q} m h0, ?_⟩
  have f : resS R p N L.1 {q} m (r • h0) = r • resS R p N L.1 {q} m h0 := by rw [map_smul]
  refine (θfun_eq R p N hNt.2.1 hNt.1 q _ L (r • h0) U hUL hqU m f).trans ?_
  have g : sig R p N hNt.1 L.1 U hUL (r • h0) = (oM).res W U hUW s := by
    rw [map_smul]
    exact hr.symm
  rw [g]
  exact openGerm_res oM hUW q hqU s

/-! ## The comparison with `j_! j^* o_M` -/

/-- The counit `j_! j^* o_M → o_M`. -/
def κ : (AA).Hom oM :=
  (ImplicitAtlas.Full.HA.Impl.ExtensionCounit.exists_counit (hjU) (oM_sheaf R p)).choose

theorem κ_spec : ∀ (U : Opens M) (a : (AA).obj U) (t : (oM).obj U),
    (κ R p N).app (op U) a = t ↔
      (inverseOpenSection jU oM (Opens.comap jU U) U (Set.image_preimage_subset jU U.1) t =
          a.val ∧
        ∀ y ∈ U, y ∉ Set.range jU →
          ∃ (V : Opens M) (_ : y ∈ V) (h : V ≤ U), (oM).res U V h t = 0) :=
  (ImplicitAtlas.Full.HA.Impl.ExtensionCounit.exists_counit (hjU) (oM_sheaf R p)).choose_spec

theorem κ_bij (q : M) (hq : q ∈ interiorUnion (p+1) M N) :
    Function.Bijective (aroundStalkMap (κ R p N) {q}) :=
  ImplicitAtlas.Full.HA.Impl.ExtensionStalk.stalk_bijective hjU (oM_sheaf R p) (κ R p N)
    (κ_spec R p N) (x := q) ⟨⟨q, hq⟩, rfl⟩

/-- A section of `o_M` over an open set of `M° ∪ N°` as a section of `j_! j^* o_M`. -/
def mkA (W : Opens M) (hW : W ≤ interiorUnionOpen (p+1) M N) (σ : (oM).obj W) : (AA).obj W :=
  ⟨inverseOpenSection jU oM (Opens.comap jU W) W (image_preimage_subset _ _) σ,
    fun y hy hout => (hout ⟨⟨y, hW hy⟩, rfl⟩).elim⟩

theorem κ_mkA (W : Opens M) (hW : W ≤ interiorUnionOpen (p+1) M N) (σ : (oM).obj W) :
    (κ R p N).app (op W) (mkA R p N W hW σ) = σ :=
  (κ_spec R p N W _ σ).mpr ⟨rfl, fun y hy hout => (hout ⟨⟨y, hW hy⟩, rfl⟩).elim⟩

theorem stalkA_zero (q : M) (hq : q ∉ interiorUnion (p+1) M N) (a : openStalk AA q) : a = 0 := by
  obtain ⟨W, hW, s, rfl⟩ := exists_rep AA {q} a
  have hout : q ∉ Set.range jU := by
    rintro ⟨y, rfl⟩
    exact hq y.2
  obtain ⟨V, hqV, hV, hz⟩ := s.2 q (hW rfl) hout
  have h : (AA).res W V hV s = 0 := Subtype.ext hz
  refine (openGerm_res (AA) hV q hqV s).symm.trans ?_
  rw [h, map_zero]

theorem H0_zero (hNt : IsTameBoundarySubmanifold (p+1) M N) (q : M)
    (hq : q ∉ interiorUnion (p+1) M N) : Subsingleton (H0 R p N {q}) := by
  have h := ((ImplicitAtlas.Full.XP.relief_stalks_proved R (p+1) M Set.univ N isClosed_univ
    hNt).2 ⟨q, mem_univ q⟩).2.2 hq
  have e := ImplicitAtlas.Full.XP.ReliefStalks.onePointClosure_some (Set.univ : Set M)
    ⟨q, mem_univ q⟩
  have h' : Subsingleton (H0 R p N (onePointClosure (Set.univ : Set M)
      ⟨{OnePoint.some ⟨q, mem_univ q⟩}, isCompact_singleton⟩)) := h
  rwa [e] at h'

open Classical in
/-- The stalk comparison. -/
def ρ (hNt : IsTameBoundarySubmanifold (p+1) M N) (q : M) :
    H0 R p N {q} →ₗ[R] openStalk AA q :=
  if h : q ∈ interiorUnion (p+1) M N then
    (LinearEquiv.ofBijective (aroundStalkMap (κ R p N) {q}).hom
      (κ_bij R p N q h)).symm.toLinearMap.comp (θ R p N hNt.2.1 hNt.1 q)
  else 0

theorem ρ_bij (hNt : IsTameBoundarySubmanifold (p+1) M N) (q : M) :
    Function.Bijective (ρ R p N hNt q) := by
  by_cases h : q ∈ interiorUnion (p+1) M N
  · unfold ρ
    rw [dif_pos h]
    exact (LinearEquiv.ofBijective (aroundStalkMap (κ R p N) {q}).hom
      (κ_bij R p N q h)).symm.bijective.comp
      ⟨θ_inj R p N hNt q h, θ_surj R p N hNt q h⟩
  · haveI := H0_zero R p N hNt q h
    refine ⟨fun x y _ => Subsingleton.elim x y, fun a => ⟨0, ?_⟩⟩
    rw [map_zero, stalkA_zero R p N q h a]

theorem ρ_rep (hNt : IsTameBoundarySubmanifold (p+1) M N) (L : KSet M) (h : H0 R p N L.1)
    (W : Opens M) (hWL : W.1 ⊆ L.1) (hW : W ≤ interiorUnionOpen (p+1) M N) (q : M) (hq : q ∈ W)
    (m : {q} ⊆ L.1) :
    ρ R p N hNt q (resS R p N L.1 {q} m h) =
      openGerm AA W q hq (mkA R p N W hW (sig R p N hNt.1 L.1 W hWL h)) := by
  have hqI : q ∈ interiorUnion (p+1) M N := hW hq
  unfold ρ
  rw [dif_pos hqI]
  apply (LinearEquiv.ofBijective (aroundStalkMap (κ R p N) {q}).hom
    (κ_bij R p N q hqI)).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  show θfun R p N hNt.2.1 hNt.1 q (resS R p N L.1 {q} m h) =
    aroundStalkMap (κ R p N) {q}
      (openGerm AA W q hq (mkA R p N W hW (sig R p N hNt.1 L.1 W hWL h)))
  rw [openGerm_map, κ_mkA]
  exact θfun_eq R p N hNt.2.1 hNt.1 q _ L h W hWL hq m rfl

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

end
