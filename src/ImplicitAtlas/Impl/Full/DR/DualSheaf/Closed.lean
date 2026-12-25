import ImplicitAtlas.Impl.Full.DR.DualSheaf.Fibre

/-! Pardon A.9.11–12: the dual commutes with restriction to a closed subspace. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.DualSheaf
open ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

def resEquiv (F : HA.OnCompacts R X) (K L : KSet X) (h : K.1 = L.1) :
    F.obj K ≃ₗ[R] F.obj L :=
  LinearEquiv.ofLinear (F.res K L (show L.1 ⊆ K.1 from h ▸ subset_rfl)).hom
    (F.res L K (show K.1 ⊆ L.1 from h ▸ subset_rfl)).hom
    (by
      apply LinearMap.ext
      intro z
      have e := ConcreteCategory.congr_hom (F.res_comp L K L
        (show K.1 ⊆ L.1 from h ▸ subset_rfl) (show L.1 ⊆ K.1 from h ▸ subset_rfl)) z
      exact e.trans (ConcreteCategory.congr_hom (F.res_id L) z))
    (by
      apply LinearMap.ext
      intro z
      have e := ConcreteCategory.congr_hom (F.res_comp K L K
        (show L.1 ⊆ K.1 from h ▸ subset_rfl) (show K.1 ⊆ L.1 from h ▸ subset_rfl)) z
      exact e.trans (ConcreteCategory.congr_hom (F.res_id K) z))

variable {F : HA.OnCompacts R X} (Y : Set X)

def rho (y : Y) : (onSubspace F Y).obj (pointK y) ≃ₗ[R] F.obj (pointK y.1) :=
  resEquiv F (subspaceMap Y (pointK y)) (pointK y.1) Set.image_singleton

variable {Y}

def frameOn {S : Set X} (a : Frame F S) (Y : Set X) :
    Frame (onSubspace F Y) (Subtype.val ⁻¹' S : Set Y) where
  rank := a.rank
  coord K g := (a.coord (subspaceMap Y K) (Set.image_subset_iff.mpr g)).trans
    (lcImage (R := R) K.1 (Fin a.rank → R))
  natural K L h g z y :=
    a.natural (subspaceMap Y K) (subspaceMap Y L) (Set.image_mono h)
      (Set.image_subset_iff.mpr g) z ⟨y.1.1, y.1, y.2, rfl⟩

theorem frameOn_fiber {S : Set X} (a : Frame F S) (y : Y) (hy : y.1 ∈ S)
    (c : (onSubspace F Y).obj (pointK y)) :
    (frameOn a Y).fiber y hy c = a.fiber y.1 hy (rho Y y c) := by
  have h : (pointK y.1).1 ⊆ (subspaceMap Y (pointK y)).1 := by
    rintro _ rfl
    exact ⟨y, rfl, rfl⟩
  have g : (subspaceMap Y (pointK y)).1 ⊆ S :=
    Set.image_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
  exact (a.natural (subspaceMap Y (pointK y)) (pointK y.1) h g c ⟨y.1, rfl⟩).symm

theorem finiteLocal_on (hF : finiteLocal F) (Y : Set X) : finiteLocal (onSubspace F Y) := by
  intro y
  obtain ⟨U, n, hU, hy, e, he⟩ := hF y.1
  let a : Frame F U := ⟨n, e, he⟩
  exact ⟨Subtype.val ⁻¹' U, n, hU.preimage continuous_subtype_val, hy,
    (frameOn a Y).coord, (frameOn a Y).natural⟩

theorem sheaf_on [T2Space X] [CompactSpace X] (hF : finiteLocalSheaf F) {Y : Set X}
    (hY : IsClosed Y) : HA.CompactSheafCondition (onSubspace F Y) := by
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
  refine ⟨?_, ?_, ?_⟩
  · haveI : Subsingleton (F.obj ⟨∅, isCompact_empty⟩) := hF.1.1
    change Subsingleton (F.obj (subspaceMap Y ⟨∅, isCompact_empty⟩))
    have e : (subspaceMap Y ⟨∅, isCompact_empty⟩).1 = (∅ : Set X) := Set.image_empty _
    exact (resEquiv F (subspaceMap Y ⟨∅, isCompact_empty⟩) ⟨∅, isCompact_empty⟩
      e).toEquiv.subsingleton
  · intro A B U D hU hD ha hb da db x y hxy
    exact hF.1.2.1 (subspaceMap Y A) (subspaceMap Y B) (subspaceMap Y U) (subspaceMap Y D)
      (by change Subtype.val '' U.1 = Subtype.val '' A.1 ∪ Subtype.val '' B.1
          rw [hU, Set.image_union])
      (by change Subtype.val '' D.1 = Subtype.val '' A.1 ∩ Subtype.val '' B.1
          rw [hD, Set.image_inter Subtype.val_injective])
      ((subspaceMap Y).monotone ha) ((subspaceMap Y).monotone hb)
      ((subspaceMap Y).monotone da) ((subspaceMap Y).monotone db) x y hxy
  · intro K
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (alphaCounitAt (onSubspace F Y) K).hom
    have hX (L : KSet X) : Function.Bijective (alphaCounitAt F L).hom := by
      have := hF.1.2.2 L
      rw [ConcreteCategory.isIso_iff_bijective] at this
      exact this
    have counit_germ (G : HA.OnCompacts R X) (V : Opens X) (L : KSet X) (h : L.1 ⊆ V.1)
        (w : (alphaToOpen G).obj V) :
        alphaCounitAt G L (germι (alphaToOpen G) L.1 V h w) = insideπ G V L h w :=
      ConcreteCategory.congr_hom (aroundι_alphaCounitAt G V L h) w
    have counit_germY (V : Opens Y) (L : KSet Y) (h : L.1 ⊆ V.1)
        (w : (alphaToOpen (onSubspace F Y)).obj V) :
        alphaCounitAt (onSubspace F Y) L (germι (alphaToOpen (onSubspace F Y)) L.1 V h w) =
          insideπ (onSubspace F Y) V L h w :=
      ConcreteCategory.congr_hom (aroundι_alphaCounitAt (onSubspace F Y) V L h) w
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨W, hKW, w', rfl⟩ := germ_exists _ _ z
      have h0 : insideπ (onSubspace F Y) W K hKW w' = 0 :=
        (counit_germY W K hKW w').symm.trans hz
      obtain ⟨N, hN, hKN, hNW⟩ := exists_compact_between K.2 W.2 hKW
      let NN : KSet Y := ⟨N, hN⟩
      obtain ⟨u, hu⟩ := (hX (subspaceMap Y NN)).2 (insideπ (onSubspace F Y) W NN hNW w')
      obtain ⟨V, hNV, w, rfl⟩ := germ_exists _ _ u
      rw [counit_germ] at hu
      have hKV : (subspaceMap Y K).1 ⊆ V.1 :=
        Set.Subset.trans (Set.image_mono (Set.Subset.trans hKN interior_subset)) hNV
      have hKN' : K ≤ NN := Set.Subset.trans hKN interior_subset
      have hwK : insideπ F V (subspaceMap Y K) hKV w = 0 := by
        have e1 := ConcreteCategory.congr_hom (insideπ_res F V (subspaceMap Y NN)
          (subspaceMap Y K) hNV ((subspaceMap Y).monotone hKN')) w
        have e2 := ConcreteCategory.congr_hom (insideπ_res (onSubspace F Y) W NN K hNW hKN') w'
        have e3 : F.res (subspaceMap Y NN) (subspaceMap Y K) ((subspaceMap Y).monotone hKN')
            (insideπ F V (subspaceMap Y NN) hNV w) = 0 := by
          rw [hu]
          exact e2.trans h0
        exact e1.symm.trans e3
      have hgerm : germι (alphaToOpen F) (subspaceMap Y K).1 V hKV w = 0 := by
        apply (hX (subspaceMap Y K)).1
        rw [map_zero]
        exact (counit_germ F V (subspaceMap Y K) hKV w).trans hwK
      obtain ⟨V', i, hKV', hres⟩ := germ_eq_zero _ _ _ _ w hgerm
      let W'' : Opens Y := ⟨interior N ∩ Subtype.val ⁻¹' V'.1,
        isOpen_interior.inter (V'.2.preimage continuous_subtype_val)⟩
      have hW'' : W'' ≤ W := fun y hy => hNW (interior_subset hy.1)
      have hKW'' : K.1 ⊆ W''.1 := fun y hy => ⟨hKN hy, hKV' ⟨y, hy, rfl⟩⟩
      have hzero : (alphaToOpen (onSubspace F Y)).res W W'' hW'' w' = 0 := by
        apply Concrete.limit_ext (compactInsideDiagram (onSubspace F Y) W'')
        intro j
        obtain ⟨⟨L, hL⟩⟩ := j
        change insideπ (onSubspace F Y) W'' L hL
            (insideRes (onSubspace F Y) hW'' w') =
          insideπ (onSubspace F Y) W'' L hL 0
        rw [map_zero]
        have hLN : L ≤ NN := fun y hy => interior_subset (hL hy).1
        have hLV' : (subspaceMap Y L).1 ⊆ V'.1 := by
          rintro _ ⟨y, hy, rfl⟩
          exact (hL hy).2
        have e1 := ConcreteCategory.congr_hom
          (insideRes_π (onSubspace F Y) hW'' L hL) w'
        have e2 := ConcreteCategory.congr_hom
          (insideπ_res (onSubspace F Y) W NN L hNW hLN) w'
        have e3 := ConcreteCategory.congr_hom (insideπ_res F V (subspaceMap Y NN)
          (subspaceMap Y L) hNV ((subspaceMap Y).monotone hLN)) w
        have e4 := ConcreteCategory.congr_hom (insideRes_π F i (subspaceMap Y L) hLV') w
        have e5 : insideπ F V (subspaceMap Y L) (hLV'.trans i) w = 0 := by
          refine e4.symm.trans ?_
          change insideπ F V' (subspaceMap Y L) hLV' ((alphaToOpen F).res V V' i w) = 0
          rw [hres, map_zero]
        refine e1.trans (e2.symm.trans ?_)
        have e6 : F.res (subspaceMap Y NN) (subspaceMap Y L) ((subspaceMap Y).monotone hLN)
            (insideπ F V (subspaceMap Y NN) hNV w) = 0 := e3.trans e5
        rw [hu] at e6
        exact e6
      rw [← germι_res (alphaToOpen (onSubspace F Y)) _ hW'' hKW'' w', hzero, map_zero]
    · intro z
      obtain ⟨u, hu⟩ := (hX (subspaceMap Y K)).2 z
      obtain ⟨V, hKV, w, rfl⟩ := germ_exists _ _ u
      rw [counit_germ] at hu
      let V' : Opens Y := ⟨Subtype.val ⁻¹' V.1, V.2.preimage continuous_subtype_val⟩
      have hsub (L : CompactInside V') : (subspaceMap Y L.1).1 ⊆ V.1 :=
        Set.image_subset_iff.mpr L.2
      let c : Cone (compactInsideDiagram (onSubspace F Y) V') :=
        { pt := (alphaToOpen F).obj V
          π :=
            { app := fun L => insideπ F V (subspaceMap Y L.unop.1) (hsub L.unop)
              naturality := fun L L' i =>
                (Category.id_comp _).trans (insideπ_res F V (subspaceMap Y L.unop.1)
                  (subspaceMap Y L'.unop.1) (hsub L.unop)
                  ((subspaceMap Y).monotone (leOfHom i.unop))).symm } }
      let w' : (alphaToOpen (onSubspace F Y)).obj V' :=
        limit.lift (compactInsideDiagram (onSubspace F Y) V') c w
      have hKV' : K.1 ⊆ V'.1 := Set.image_subset_iff.mp hKV
      refine ⟨germι (alphaToOpen (onSubspace F Y)) K.1 V' hKV' w', ?_⟩
      refine (counit_germY V' K hKV' w').trans ?_
      have e := ConcreteCategory.congr_hom (limit.lift_π c (op ⟨K, hKV'⟩)) w
      exact e.trans hu

/-! ### Comparing germs of duals -/

variable [T2Space X] [LocallyCompactSpace X] (hF : finiteLocal F) (M : ModuleCat.{0} R)
  (hY : IsClosed Y)

def preim (Y : Set X) (V : Opens X) : Opens Y :=
  ⟨Subtype.val ⁻¹' V.1, V.2.preimage continuous_subtype_val⟩

theorem preim_mono {V V' : Opens X} (h : V' ≤ V) : preim Y V' ≤ preim Y V :=
  fun _ hz => h hz

theorem preim_lc [LocallyCompactSpace Y] {V : Opens X} (φ : (G F M).obj V) :
    LCfam (onSubspace F Y) M (preim Y V)
      (fun y hy => fib hF φ y.1 hy ∘ₗ (rho Y y).toLinearMap) := by
  intro y hy
  obtain ⟨S0, a, ψ, N, hNV, hNS, hyN, hv⟩ := fib_lc hF φ y.1 hy
  refine ⟨preim Y S0, frameOn a Y, ψ, preim Y N, preim_mono hNV,
    preim_mono hNS, hyN, fun z hz => ?_⟩
  apply LinearMap.ext
  intro c
  have e1 := LinearMap.congr_fun (hv z.1 hz) (rho Y z c)
  have e2 := congrArg ψ (frameOn_fiber a z (hNS hz) c)
  exact e1.trans e2.symm

variable [LocallyCompactSpace Y]

def rMap (V : Opens X) : (G F M).obj V →ₗ[R] (G (onSubspace F Y) M).obj (preim Y V) where
  toFun φ := realise (F := onSubspace F Y) _ (preim_lc hF M φ)
  map_add' φ ψ := by
    apply hom_ext_fib (finiteLocal_on hF Y)
    intro y hy
    rw [fib_add, fib_realise, fib_realise, fib_realise, fib_add, LinearMap.add_comp]
  map_smul' r φ := by
    apply hom_ext_fib (finiteLocal_on hF Y)
    intro y hy
    rw [RingHom.id_apply, fib_smul, fib_realise, fib_realise, fib_smul, LinearMap.smul_comp]

theorem fib_rMap {V : Opens X} (φ : (G F M).obj V) (y : Y) (hy : y ∈ preim Y V) :
    fib (finiteLocal_on hF Y) (rMap hF M V φ) y hy =
      fib hF φ y.1 hy ∘ₗ (rho Y y).toLinearMap :=
  fib_realise (finiteLocal_on hF Y) _ (preim_lc hF M φ) y hy

theorem rMap_res {V V' : Opens X} (h : V' ≤ V) (φ : (G F M).obj V) :
    rMap (Y := Y) hF M V' ((G F M).res V V' h φ) =
      (G (onSubspace F Y) M).res (preim Y V) (preim Y V') (preim_mono h)
        (rMap hF M V φ) := by
  apply hom_ext_fib (finiteLocal_on hF Y)
  intro y hy
  rw [fib_res, fib_rMap, fib_rMap, fib_res]

def compCone (K : KSet Y) : Cocone (openAroundDiagram (G F M) (subspaceMap Y K).1) where
  pt := aroundSections (G (onSubspace F Y) M) K.1
  ι :=
    { app := fun V => ModuleCat.ofHom (rMap hF M V.unop.1) ≫
        germι (G (onSubspace F Y) M) K.1 (preim Y V.unop.1)
          (Set.image_subset_iff.mp V.unop.2)
      naturality := fun V W i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro φ
        have h : W.unop.1 ≤ V.unop.1 := leOfHom i.unop
        change germι (G (onSubspace F Y) M) K.1 (preim Y W.unop.1) _
            (rMap hF M W.unop.1 ((G F M).res V.unop.1 W.unop.1 h φ)) =
          germι (G (onSubspace F Y) M) K.1 (preim Y V.unop.1) _ (rMap hF M V.unop.1 φ)
        rw [rMap_res]
        exact germι_res (G (onSubspace F Y) M) K.1 (preim_mono h) _ _ }

def compMap (K : KSet Y) : aroundSections (G F M) (subspaceMap Y K).1 ⟶
    aroundSections (G (onSubspace F Y) M) K.1 :=
  colimit.desc _ (compCone hF M K)

theorem compMap_germ (K : KSet Y) (V : Opens X) (h : (subspaceMap Y K).1 ⊆ V.1)
    (φ : (G F M).obj V) :
    compMap hF M K (germι (G F M) (subspaceMap Y K).1 V h φ) =
      germι (G (onSubspace F Y) M) K.1 (preim Y V) (Set.image_subset_iff.mp h)
        (rMap hF M V φ) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (compCone hF M K) (op ⟨V, h⟩)) φ

theorem compMap_injective (K : KSet Y) : Function.Injective (compMap hF M K) := by
  change Function.Injective (compMap hF M K).hom
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, h, φ, rfl⟩ := germ_exists _ _ z
  have h0 := (compMap_germ hF M K V h φ).symm.trans hz
  obtain ⟨W, i, hKW, hres⟩ := germ_eq_zero _ _ _ _ _ h0
  let Z : Set X := {x | ∃ hx : x ∈ V, fib hF φ x hx = 0}
  have hZ : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hx, h1⟩
    obtain ⟨S0, a, ψ, N, hNV, hNS, hxN, hv⟩ := fib_lc hF φ x hx
    have hψ : ψ = 0 := by
      apply LinearMap.ext
      intro c
      have e := LinearMap.congr_fun ((hv x hxN).symm.trans h1)
        ((a.fiber x (hNS hxN)).symm c)
      simpa using e
    refine ⟨N.1, fun w hw => ⟨hNV hw, ?_⟩, N.2, hxN⟩
    rw [hv w hw, hψ, LinearMap.zero_comp]
  let ZZ : Opens X := ⟨Z, hZ⟩
  have hZV : ZZ ≤ V := fun x hx => hx.1
  have hKZ : (subspaceMap Y K).1 ⊆ ZZ.1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hyV : y.1 ∈ V := h ⟨y, hy, rfl⟩
    refine ⟨hyV, ?_⟩
    have hyW : y ∈ W := hKW hy
    have e : fib (finiteLocal_on hF Y) (rMap hF M V φ) y (i hyW) = 0 := by
      rw [← fib_res (finiteLocal_on hF Y) i _ y hyW, hres, fib_zero]
    rw [fib_rMap] at e
    apply LinearMap.ext
    intro c
    have := LinearMap.congr_fun e ((rho Y y).symm c)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using this
  have hr : (G F M).res V ZZ hZV φ = 0 := by
    apply hom_ext_fib hF
    intro x hx
    rw [fib_res, fib_zero]
    exact hx.2
  rw [← germι_res (G F M) _ hZV hKZ φ, hr, map_zero]

theorem compMap_surjective (K : KSet Y) : Function.Surjective (compMap hF M K) := by
  intro z
  obtain ⟨W, hKW, g, rfl⟩ := germ_exists _ _ z
  have hFY := finiteLocal_on hF Y
  have loc : ∀ x ∈ (subspaceMap Y K).1, ∃ (C : Set X) (U : Opens X) (n : ℕ)
      (a : Frame F U.1) (m : Fin a.rank → M), IsCompact C ∧ x ∈ interior C ∧ C ⊆ U.1 ∧
      n = a.rank ∧ ∀ (z : Y) (hz : z.1 ∈ U), ∃ hzW : z ∈ W,
        fib hFY g z hzW = (pairing a m ∘ₗ (a.fiber z.1 hz).toLinearMap) ∘ₗ
          (rho Y z).toLinearMap := by
    rintro x ⟨y, hy, rfl⟩
    let L := localFrame hF y.1
    let aY := frameOn L.a Y
    have hyW : y ∈ W := hKW hy
    let W1 : Opens Y := W ⊓ preim Y L.S
    have hyW1 : y ∈ W1 := ⟨hyW, L.mem⟩
    have hW1S : W1.1 ⊆ (Subtype.val ⁻¹' L.S.1 : Set Y) := Set.inter_subset_right
    let g1 := (G (onSubspace F Y) M).res W W1 inf_le_left g
    let m := trivEquiv hFY aY W1 hW1S (L.S.2.preimage continuous_subtype_val) g1
    obtain ⟨O, hO, hyO, hc⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp m.isLocallyConstant ⟨y, hyW1⟩
    have hOY : IsOpen (Subtype.val '' O : Set Y) := W1.2.isOpenMap_subtype_val _ hO
    obtain ⟨O', hO', hOO⟩ := isOpen_induced_iff.mp hOY
    have hyO' : y.1 ∈ O' := by
      have : y ∈ Subtype.val ⁻¹' O' := by
        rw [hOO]
        exact ⟨⟨y, hyW1⟩, hyO, rfl⟩
      exact this
    let U : Opens X := L.S ⊓ ⟨O', hO'⟩
    have hyU : y.1 ∈ U := ⟨L.mem, hyO'⟩
    obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset U.2 hyU
    let a : Frame F U.1 := L.a.restrict Set.inter_subset_left
    refine ⟨C, U, a.rank, a, m ⟨y, hyW1⟩, hC, hxC, hCU, rfl, fun z hz => ?_⟩
    have hzO : z ∈ (Subtype.val '' O : Set Y) := by
      rw [← hOO]
      exact hz.2
    obtain ⟨w, hw, rfl⟩ := hzO
    refine ⟨w.2.1, ?_⟩
    have em : m w = m ⟨y, hyW1⟩ := hc w hw
    have e2 : ∀ i, fib hFY g1 w.1 w.2 ((aY.fiber w.1 (hW1S w.2)).symm (Pi.single i 1)) =
        m ⟨y, hyW1⟩ i := fun i => congrFun em i
    apply LinearMap.ext
    intro c
    have lin : pairing L.a (m ⟨y, hyW1⟩) =
        fib hFY g1 w.1 w.2 ∘ₗ (aY.fiber w.1 (hW1S w.2)).symm.toLinearMap := by
      apply (Pi.basisFun R (Fin L.a.rank)).ext
      intro i
      rw [Pi.basisFun_apply, pairing_single]
      exact (e2 i).symm
    have e3 := LinearMap.congr_fun lin (L.a.fiber w.1.1 hz.1 (rho Y w.1 c))
    have e4 : (aY.fiber w.1 (hW1S w.2)).symm (L.a.fiber w.1.1 hz.1 (rho Y w.1 c)) = c := by
      rw [← frameOn_fiber L.a w.1 hz.1]
      exact (aY.fiber w.1 (hW1S w.2)).symm_apply_apply c
    change fib hFY g w.1 _ c = pairing L.a (m ⟨y, hyW1⟩) (L.a.fiber w.1.1 hz.1 (rho Y w.1 c))
    rw [e3]
    change _ = fib hFY g1 w.1 w.2 ((aY.fiber w.1 (hW1S w.2)).symm
      (L.a.fiber w.1.1 hz.1 (rho Y w.1 c)))
    rw [e4, fib_res]
  choose C U n a m hC hxC hCU hn hval using loc
  have hK : IsCompact (subspaceMap Y K).1 := (subspaceMap Y K).2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : (subspaceMap Y K).1 => interior (C x.1 x.2)) (fun _ => isOpen_interior)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxC x hx⟩)
  let I := (subspaceMap Y K).1
  let H : ∀ j : I, ∀ z, z ∈ U j.1 j.2 → F.obj (pointK z) →ₗ[R] M := fun j z hz =>
    pairing (a j.1 j.2) (m j.1 j.2) ∘ₗ ((a j.1 j.2).fiber z hz).toLinearMap
  have hH : ∀ j : I, LCfam F M (U j.1 j.2) (H j) := fun j y hy =>
    ⟨U j.1 j.2, a j.1 j.2, pairing (a j.1 j.2) (m j.1 j.2), U j.1 j.2, le_rfl, le_rfl, hy,
      fun z _ => rfl⟩
  let φ : ∀ j : I, (G F M).obj (U j.1 j.2) := fun j => realise (H j) (hH j)
  have hφ : ∀ (j : I) (z : X) (hz : z ∈ U j.1 j.2), fib hF (φ j) z hz = H j z hz :=
    fun j z hz => fib_realise hF (H j) (hH j) z hz
  let agree : I → I → Set X := fun j k => {z | ∃ (h1 : z ∈ U j.1 j.2) (h2 : z ∈ U k.1 k.2),
    fib hF (φ j) z h1 = fib hF (φ k) z h2}
  have hagree : ∀ j k, IsOpen (agree j k) := by
    intro j k
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨h1, h2, he⟩
    obtain ⟨S0, b, ψ, N, hNV, hNS, hxN, hv⟩ := fib_lc hF (φ j) x h1
    obtain ⟨S0', b', ψ', N', hNV', hNS', hxN', hv'⟩ := fib_lc hF (φ k) x h2
    have hw1 : ∀ w (hw : w ∈ N), fib hF (φ j) w (hNV hw) = H j w (hNV hw) :=
      fun w hw => hφ j w (hNV hw)
    have hxj : x ∈ U j.1 j.2 ⊓ U k.1 k.2 := ⟨h1, h2⟩
    -- both sections restrict to the same neighbourhood
    let P : Opens X := U j.1 j.2 ⊓ U k.1 k.2
    let δ : (G F M).obj P := (G F M).res (U j.1 j.2) P inf_le_left (φ j) +
      (-1 : R) • (G F M).res (U k.1 k.2) P inf_le_right (φ k)
    have hδ : ∀ w (hw : w ∈ P), fib hF δ w hw =
        fib hF (φ j) w hw.1 + (-1 : R) • fib hF (φ k) w hw.2 := by
      intro w hw
      rw [fib_add, fib_smul, fib_res, fib_res]
    obtain ⟨S1, c1, χ, N1, hN1V, hN1S, hxN1, hv1⟩ := fib_lc hF δ x hxj
    have hχ : χ = 0 := by
      apply LinearMap.ext
      intro c
      have e0 : fib hF δ x hxj = 0 := by
        rw [hδ x hxj, he, neg_one_smul, add_neg_cancel]
      have e := LinearMap.congr_fun ((hv1 x hxN1).symm.trans e0)
        ((c1.fiber x (hN1S hxN1)).symm c)
      simpa using e
    refine ⟨N1.1, fun w hw => ?_, N1.2, hxN1⟩
    have hwP : w ∈ P := hN1V hw
    refine ⟨hwP.1, hwP.2, ?_⟩
    have e := (hv1 w hw).trans (by rw [hχ, LinearMap.zero_comp])
    rw [hδ w hwP, neg_one_smul, add_neg_eq_zero] at e
    exact e
  let E : I → I → Set X := fun j k => (C j.1 j.2 ∩ C k.1 k.2) \ agree j k
  have hE : ∀ j k, IsClosed (E j k) := fun j k =>
    (((hC j.1 j.2).inter (hC k.1 k.2)).diff (hagree j k)).isClosed
  let N0 : Set X := (⋃ j ∈ t, interior (C j.1 j.2)) \ ⋃ j ∈ t, ⋃ k ∈ t, E j k
  have hN0 : IsOpen N0 :=
    (isOpen_biUnion fun j _ => isOpen_interior).sdiff
      (t.finite_toSet.isClosed_biUnion fun j _ =>
        t.finite_toSet.isClosed_biUnion fun k _ => hE j k)
  let N : Opens X := ⟨N0, hN0⟩
  have cover : ∀ z, z ∈ N → ∃ j : I, j ∈ t ∧ z ∈ interior (C j.1 j.2) := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hz.1
    exact ⟨j, hj, hzj⟩
  have inU : ∀ (j : I) z, z ∈ interior (C j.1 j.2) → z ∈ U j.1 j.2 := fun j z hz =>
    hCU j.1 j.2 (interior_subset hz)
  let h : ∀ z, z ∈ N → F.obj (pointK z) →ₗ[R] M := fun z hz =>
    fib hF (φ (Classical.choose (cover z hz))) z
      (inU _ z (Classical.choose_spec (cover z hz)).2)
  have hh_eq : ∀ (j : I), j ∈ t → ∀ z (hz : z ∈ N) (hzj : z ∈ interior (C j.1 j.2)),
      h z hz = fib hF (φ j) z (inU j z hzj) := by
    intro j hj z hz hzj
    have hk := Classical.choose_spec (cover z hz)
    by_contra hne
    apply hz.2
    refine Set.mem_iUnion₂.mpr ⟨_, hk.1, Set.mem_iUnion₂.mpr ⟨j, hj,
      ⟨interior_subset hk.2, interior_subset hzj⟩, ?_⟩⟩
    rintro ⟨_, _, he⟩
    exact hne he
  have hh : LCfam F M N h := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := cover y hy
    obtain ⟨S0, b, ψ, N', hNV, hNS, hyN, hv⟩ := fib_lc hF (φ j) y (inU j y hyj)
    let P : Opens X := N' ⊓ N ⊓ ⟨interior (C j.1 j.2), isOpen_interior⟩
    refine ⟨S0, b, ψ, P, inf_le_left.trans inf_le_right,
      (inf_le_left.trans inf_le_left).trans hNS, ⟨⟨hyN, hy⟩, hyj⟩, fun z hz => ?_⟩
    rw [hh_eq j hj z hz.1.2 hz.2]
    exact hv z hz.1.1
  have hKN : (subspaceMap Y K).1 ⊆ N.1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩
    · intro hbad
      obtain ⟨j, _, hbad⟩ := Set.mem_iUnion₂.mp hbad
      obtain ⟨k, _, hbad⟩ := Set.mem_iUnion₂.mp hbad
      apply hbad.2
      have h1 := hCU j.1 j.2 hbad.1.1
      have h2 := hCU k.1 k.2 hbad.1.2
      refine ⟨h1, h2, ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨_, ej⟩ := hval j.1 j.2 y h1
      obtain ⟨_, ek⟩ := hval k.1 k.2 y h2
      have e := ej.symm.trans ek
      rw [hφ j, hφ k]
      apply LinearMap.ext
      intro c
      have := LinearMap.congr_fun e ((rho Y y).symm c)
      change pairing (a j.1 j.2) (m j.1 j.2)
          ((a j.1 j.2).fiber y.1 h1 (rho Y y ((rho Y y).symm c))) =
        pairing (a k.1 k.2) (m k.1 k.2)
          ((a k.1 k.2).fiber y.1 h2 (rho Y y ((rho Y y).symm c))) at this
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
  let φ0 : (G F M).obj N := realise h hh
  let W2 : Opens Y := preim Y N ⊓ W
  have hKW2 : K.1 ⊆ W2.1 := fun y hy => ⟨hKN ⟨y, hy, rfl⟩, hKW hy⟩
  have eres : (G (onSubspace F Y) M).res (preim Y N) W2 inf_le_left (rMap hF M N φ0) =
      (G (onSubspace F Y) M).res W W2 inf_le_right g := by
    apply hom_ext_fib hFY
    intro y hy
    rw [fib_res, fib_res, fib_rMap]
    obtain ⟨j, hj, hyj⟩ := cover y.1 hy.1
    obtain ⟨_, ej⟩ := hval j.1 j.2 y (inU j y.1 hyj)
    refine Eq.trans ?_ ej.symm
    rw [fib_realise hF h hh, hh_eq j hj y.1 hy.1 hyj, hφ j]
  refine ⟨germι (G F M) (subspaceMap Y K).1 N hKN φ0, ?_⟩
  rw [compMap_germ, ← germι_res (G (onSubspace F Y) M) K.1
    (show W2 ≤ preim Y N from inf_le_left) hKW2, eres, germι_res]

include hF in
theorem comp_iso (p : ClosedPair F) [LocallyCompactSpace p.Y] :
    Nonempty ((p.dualSource M).diagram ≅ (localDual p.source M).diagram) := by
  let e : ∀ K : KSet p.Y, aroundSections (G F M) (subspaceMap p.Y K).1 ≃ₗ[R]
      aroundSections (G (onSubspace F p.Y) M) K.1 := fun K =>
    LinearEquiv.ofBijective (compMap hF M K).hom
      ⟨compMap_injective hF M K, compMap_surjective hF M K⟩
  refine ⟨NatIso.ofComponents (fun K => (e K.unop).toModuleIso) ?_⟩
  intro K L i
  have h : L.unop ≤ K.unop := leOfHom i.unop
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨V, hV, φ, rfl⟩ := germ_exists _ _ z
  have hKL : (subspaceMap p.Y L.unop).1 ⊆ (subspaceMap p.Y K.unop).1 := Set.image_mono h
  have r1 : aroundRes (G F M) hKL (germι (G F M) (subspaceMap p.Y K.unop).1 V hV φ) =
      germι (G F M) (subspaceMap p.Y L.unop).1 V (hKL.trans hV) φ :=
    ConcreteCategory.congr_hom (aroundRes_ι (G F M) hKL (op ⟨V, hV⟩)) φ
  have r2 : aroundRes (G (onSubspace F p.Y) M) (show L.unop.1 ⊆ K.unop.1 from h)
      (germι (G (onSubspace F p.Y) M) K.unop.1 (preim p.Y V) (Set.image_subset_iff.mp hV)
        (rMap hF M V φ)) =
      germι (G (onSubspace F p.Y) M) L.unop.1 (preim p.Y V)
        ((show L.unop.1 ⊆ K.unop.1 from h).trans (Set.image_subset_iff.mp hV))
        (rMap hF M V φ) :=
    ConcreteCategory.congr_hom (aroundRes_ι (G (onSubspace F p.Y) M)
      (show L.unop.1 ⊆ K.unop.1 from h) (op ⟨preim p.Y V, Set.image_subset_iff.mp hV⟩)) _
  change compMap hF M L.unop (aroundRes (G F M) hKL
      (germι (G F M) (subspaceMap p.Y K.unop).1 V hV φ)) =
    aroundRes (G (onSubspace F p.Y) M) (show L.unop.1 ⊆ K.unop.1 from h)
      (compMap hF M K.unop (germι (G F M) (subspaceMap p.Y K.unop).1 V hV φ))
  rw [r1, compMap_germ, compMap_germ, r2]

end ImplicitAtlas.Full.DR.DualSheaf
end
