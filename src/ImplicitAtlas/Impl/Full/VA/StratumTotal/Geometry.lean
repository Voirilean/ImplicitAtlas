import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

/-! Pardon, Section 6.2: the atlases on closed strata, the maps of deformation spaces between
closed strata, to the whole space and to its boundary, and the induced maps of invariant chains. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA.StratumTotal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-- The restrictions of the atlas to all closed strata satisfy the atlas axioms. This is the
validity part of `StratifiedAtlas.ClosedStratumRestrictionStatement` (Def. 6.1.6). -/
def ClosedStratumValid : Prop :=
  ∀ s : S, (SA.closedStratumPre s).Valid (SA.baseStrata.dim s)

variable (hv : ClosedStratumValid SA)

/-- The implicit atlas on `X_{≤ s}`. -/
def closedAtlas (s : S) :
    GA.Atlas ↥(closedStratum SA.baseStrata s) ι (SA.baseStrata.dim s) :=
  GA.Atlas.ofPre (SA.closedStratumPre s) (hv s)

/-- `K ∩ X_{≤ s}`. -/
def closedK (K : KSet X) (s : S) : KSet ↥(closedStratum SA.baseStrata s) :=
  ⟨Subtype.val ⁻¹' K.1, Subtype.isCompact_iff.mpr (by
    rw [Subtype.image_preimage_coe]
    exact K.2.inter_left (isClosed_closedStratum SA.baseStrata s))⟩

theorem foot_closed (s : S) (I J : Finset ι) (y : (closedAtlas SA hv s).charts.space J)
    (x : (closedAtlas SA hv s).charts.space I) :
    GA.Foot (closedAtlas SA hv s).transitions I J y x ↔
      GA.Foot SA.atlas.transitions I J y.val x.val := by
  constructor
  · rintro ⟨h, z, hz⟩
    exact ⟨h, z, congrArg Subtype.val hz⟩
  · rintro ⟨h, z, hz⟩
    exact ⟨h, z, Subtype.ext hz⟩

theorem level_of_base (J : Finset ι) (y : SA.atlas.charts.space J) (x : X)
    (h : GA.Foot SA.atlas.transitions ∅ J y (SA.atlas.base x)) :
    SA.chartLevel J y = SA.baseStrata.level x := by
  rw [SA.agree.2.2 ∅ J y _ h, SA.agree.2.1]

theorem level_foot {I J : Finset ι} {y : SA.atlas.charts.space J} {x : SA.atlas.charts.space I}
    (h : GA.Foot SA.atlas.transitions I J y x) : SA.chartLevel J y = SA.chartLevel I x :=
  SA.agree.2.2 I J y x h

/-! ## Maps of deformation spaces -/

variable (I J : Finset ι)

theorem incl_mem (s : S) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    (p.val.1, p.val.2.1, p.val.2.2.val) ∈ deform SA.atlas I J := by
  have hp := p.property
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  obtain ⟨y, hy, hf⟩ := hp.2.2.2.2.2
  exact ⟨y.val, hy, (foot_closed SA hv s _ _ _ _).1 hf⟩

/-- `X_{≤ s}` deformation space into the deformation space of the whole atlas. -/
def incl (s : S) : C(↥(deform (closedAtlas SA hv s) I J), ↥(deform SA.atlas I J)) where
  toFun p := ⟨(p.val.1, p.val.2.1, p.val.2.2.val), incl_mem SA hv I J s p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

theorem inclStratum_mem {s t : S} (hst : s ≤ t) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    (p.val.1, p.val.2.1,
      (⟨p.val.2.2.val, le_trans p.val.2.2.property hst⟩ :
        (closedAtlas SA hv t).charts.space J)) ∈ deform (closedAtlas SA hv t) I J := by
  have hp := p.property
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  obtain ⟨y, hy, hf⟩ := hp.2.2.2.2.2
  refine ⟨⟨y.val, le_trans y.property hst⟩, hy, ?_⟩
  exact (foot_closed SA hv t _ _ _ _).2 ((foot_closed SA hv s _ _ _ _).1 hf)

/-- Inclusion of the deformation space of a closed stratum into that of a larger one. -/
def inclStratum {s t : S} (hst : s ≤ t) :
    C(↥(deform (closedAtlas SA hv s) I J), ↥(deform (closedAtlas SA hv t) I J)) where
  toFun p := ⟨_, inclStratum_mem SA hv I J hst p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _))) _

theorem mem_bd_of_boundary {s : S} (hs : s ∈ SA.baseStrata.boundary) (x : SA.atlas.charts.space J)
    (hx : SA.chartLevel J x ≤ s) : x ∈ SA.atlas.charts.bd J := by
  rw [← SA.chart_bd J]
  exact SA.baseStrata.boundary_downward hx hs

/-- A boundary stratum lands in the atlas-boundary part. -/
def inclBoundary {s : S} (hs : s ∈ SA.baseStrata.boundary) :
    C(↥(deform (closedAtlas SA hv s) I J), ↥(boundaryPart SA.atlas I J)) where
  toFun p := ⟨incl SA hv I J s p, mem_bd_of_boundary SA J hs _ p.val.2.2.property⟩
  continuous_toFun := (incl SA hv I J s).continuous.subtype_mk _

/-- The support condition of a closed stratum is pulled back from that of the whole space. -/
theorem mem_supp_incl (s : S) (K : KSet X) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    p ∈ supp (closedAtlas SA hv s) I J (closedK SA K s) ↔
      incl SA hv I J s p ∈ supp SA.atlas I J K := by
  constructor
  · rintro ⟨h0, x, hx, hf⟩
    exact ⟨h0, x.val, hx, (foot_closed SA hv s _ _ _ _).1 hf⟩
  · rintro ⟨h0, x, hx, hf⟩
    have hlev : x ∈ closedStratum SA.baseStrata s := by
      show SA.baseStrata.level x ≤ s
      rw [← level_of_base SA J _ x hf]
      exact p.val.2.2.property
    exact ⟨h0, ⟨x, hlev⟩, hx, (foot_closed SA hv s _ _ _ _).2 hf⟩

theorem mem_supp_inclStratum {s t : S} (hst : s ≤ t) (K : KSet X)
    (p : ↥(deform (closedAtlas SA hv s) I J)) :
    inclStratum SA hv I J hst p ∈ supp (closedAtlas SA hv t) I J (closedK SA K t) ↔
      p ∈ supp (closedAtlas SA hv s) I J (closedK SA K s) := by
  rw [mem_supp_incl, mem_supp_incl]
  rfl

variable (R : Type) [CommRing R]

/-! ## Maps of relative chains -/

variable (K : KSet X)

/-- Weighted pushforward from a closed stratum to the whole space. -/
def rawTop (s : S) (c : ↥(deform (closedAtlas SA hv s) I J) → R) (hc : IsLocallyConstant c) :
    HA.singularPair R (supp (closedAtlas SA hv s) I J (closedK SA K s))ᶜ ⟶
      HA.singularPair R (supp SA.atlas I J K)ᶜ :=
  weightedPush _ _ (incl SA hv I J s)
    (fun p hp hq => hp ((mem_supp_incl SA hv I J s K p).2 hq)) c hc

/-- Pushforward between closed strata (the term of the differential). -/
def rawStratum {s t : S} (hst : s ≤ t) :
    HA.singularPair R (supp (closedAtlas SA hv s) I J (closedK SA K s))ᶜ ⟶
      HA.singularPair R (supp (closedAtlas SA hv t) I J (closedK SA K t))ᶜ :=
  HA.pairMap R _ _ (inclStratum SA hv I J hst)
    (fun p hp hq => hp ((mem_supp_inclStratum SA hv I J hst K p).1 hq))

/-- Weighted pushforward from a boundary stratum into the boundary of the whole space. -/
def rawBdy {s : S} (hs : s ∈ SA.baseStrata.boundary)
    (c : ↥(deform (closedAtlas SA hv s) I J) → R) (hc : IsLocallyConstant c) :
    HA.singularPair R (supp (closedAtlas SA hv s) I J (closedK SA K s))ᶜ ⟶
      HA.singularPair R (boundarySupport SA.atlas I J K)ᶜ :=
  weightedPush _ _ (inclBoundary SA hv I J hs)
    (fun p hp hq => hp ((mem_supp_incl SA hv I J s K p).2 hq)) c hc

theorem rawTop_equivariant (s : S) (c : ↥(deform (closedAtlas SA hv s) I J) → R)
    (hc : IsLocallyConstant c) (g : GA.Gamma SA.atlas.lab Finset.univ)
    (hg : ∀ p, c (deformAct (closedAtlas SA hv s) I J g p) = c p) :
    deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s) g ≫ rawTop SA hv I J R K s c hc =
      rawTop SA hv I J R K s c hc ≫ deformChainAct SA.atlas R I J K g :=
  weightedPush_equivariant _ _ (incl SA hv I J s) _ c hc
    ⟨deformAct (closedAtlas SA hv s) I J g, continuous_deformAct (closedAtlas SA hv s) I J g⟩ _
    ⟨deformAct SA.atlas I J g, continuous_deformAct SA.atlas I J g⟩ _ (fun _ => rfl) hg

theorem rawStratum_equivariant {s t : S} (hst : s ≤ t) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s) g ≫ rawStratum SA hv I J R K hst =
      rawStratum SA hv I J R K hst ≫
        deformChainAct (closedAtlas SA hv t) R I J (closedK SA K t) g := by
  unfold rawStratum deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem rawBdy_equivariant {s : S} (hs : s ∈ SA.baseStrata.boundary)
    (c : ↥(deform (closedAtlas SA hv s) I J) → R)
    (hc : IsLocallyConstant c) (g : GA.Gamma SA.atlas.lab Finset.univ)
    (hg : ∀ p, c (deformAct (closedAtlas SA hv s) I J g p) = c p) :
    deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s) g ≫
        rawBdy SA hv I J R K hs c hc =
      rawBdy SA hv I J R K hs c hc ≫ boundaryChainAct SA.atlas R I J K g :=
  weightedPush_equivariant _ _ (inclBoundary SA hv I J hs) _ c hc
    ⟨deformAct (closedAtlas SA hv s) I J g, continuous_deformAct (closedAtlas SA hv s) I J g⟩ _
    (boundaryAct SA.atlas I J g) _ (fun _ => rfl) hg

theorem rawStratum_comp {s t u : S} (hst : s ≤ t) (htu : t ≤ u) :
    rawStratum SA hv I J R K hst ≫ rawStratum SA hv I J R K htu =
      rawStratum SA hv I J R K (hst.trans htu) := by
  unfold rawStratum
  rw [HA.pairMap_comp]
  rfl

theorem rawStratum_rawTop {s t : S} (hst : s ≤ t) (c : ↥(deform (closedAtlas SA hv t) I J) → R)
    (hc : IsLocallyConstant c) (c' : ↥(deform (closedAtlas SA hv s) I J) → R)
    (hc' : IsLocallyConstant c') (h : ∀ p, c (inclStratum SA hv I J hst p) = c' p) :
    rawStratum SA hv I J R K hst ≫ rawTop SA hv I J R K t c hc =
      rawTop SA hv I J R K s c' hc' := by
  unfold rawStratum rawTop weightedPush
  rw [← Category.assoc, ← weightPair_natural _ _ (inclStratum SA hv I J hst) _ c' hc' c hc h,
    Category.assoc, HA.pairMap_comp]
  rfl

theorem rawStratum_rawBdy {s t : S} (hst : s ≤ t) (ht : t ∈ SA.baseStrata.boundary)
    (hs : s ∈ SA.baseStrata.boundary)
    (c : ↥(deform (closedAtlas SA hv t) I J) → R)
    (hc : IsLocallyConstant c) (c' : ↥(deform (closedAtlas SA hv s) I J) → R)
    (hc' : IsLocallyConstant c') (h : ∀ p, c (inclStratum SA hv I J hst p) = c' p) :
    rawStratum SA hv I J R K hst ≫ rawBdy SA hv I J R K ht c hc =
      rawBdy SA hv I J R K hs c' hc' := by
  unfold rawStratum rawBdy weightedPush
  rw [← Category.assoc, ← weightPair_natural _ _ (inclStratum SA hv I J hst) _ c' hc' c hc h,
    Category.assoc, HA.pairMap_comp]
  rfl

theorem rawBdy_rawBoundaryIncl {s : S} (hs : s ∈ SA.baseStrata.boundary)
    (c : ↥(deform (closedAtlas SA hv s) I J) → R) (hc : IsLocallyConstant c) :
    rawBdy SA hv I J R K hs c hc ≫ rawBoundaryIncl SA.atlas R I J K =
      rawTop SA hv I J R K s c hc := by
  unfold rawBdy rawTop weightedPush rawBoundaryIncl
  rw [Category.assoc, HA.pairMap_comp]
  rfl

/-! ### Naturality in the chart indices -/

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

theorem incl_deformMap (s : S) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    incl SA hv I' J' s (deformMap (closedAtlas SA hv s) I J a b c p) =
      deformMap SA.atlas I J a b c (incl SA hv I J s p) := rfl

theorem rawTransfer_rawTop (s : S)
    (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (w' : ↥(deform (closedAtlas SA hv s) I' J') → R) (hw' : IsLocallyConstant w')
    (h : ∀ p, w' (deformMap (closedAtlas SA hv s) I J a b c p) = w p) :
    rawTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
        rawTop SA hv I' J' R K s w' hw' =
      rawTop SA hv I J R K s w hw ≫ rawTransfer SA.atlas R I J a b c K := by
  unfold rawTransfer rawTop weightedPush
  rw [← Category.assoc, ← weightPair_natural _ _
    (deformMap (closedAtlas SA hv s) I J a b c) _ w hw w' hw' h, Category.assoc, Category.assoc,
    HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem rawTransfer_rawStratum {s t : S} (hst : s ≤ t) :
    rawTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
        rawStratum SA hv I' J' R K hst =
      rawStratum SA hv I J R K hst ≫
        rawTransfer (closedAtlas SA hv t) R I J a b c (closedK SA K t) := by
  unfold rawTransfer rawStratum
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem rawTransfer_rawBdy {s : S} (hs : s ∈ SA.baseStrata.boundary)
    (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (w' : ↥(deform (closedAtlas SA hv s) I' J') → R) (hw' : IsLocallyConstant w')
    (h : ∀ p, w' (deformMap (closedAtlas SA hv s) I J a b c p) = w p) :
    rawTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
        rawBdy SA hv I' J' R K hs w' hw' =
      rawBdy SA hv I J R K hs w hw ≫ boundaryRawTransfer SA.atlas R I J a b c K := by
  unfold rawTransfer rawBdy weightedPush boundaryRawTransfer
  rw [← Category.assoc, ← weightPair_natural _ _
    (deformMap (closedAtlas SA hv s) I J a b c) _ w hw w' hw' h, Category.assoc, Category.assoc,
    HA.pairMap_comp, HA.pairMap_comp]
  rfl

/-! ## Invariant chains -/

section Fixed
variable {L : GA.Labels.{0,0} ι} {C D : ChainComplex (ModuleCat.{0} R) ℕ}
  {ρ : GA.Gamma L Finset.univ → (C ⟶ C)} {τ : GA.Gamma L Finset.univ → (D ⟶ D)}

theorem fixedMap_f_add (F F₁ F₂ : C ⟶ D) (h : ∀ g, ρ g ≫ F = F ≫ τ g)
    (h₁ : ∀ g, ρ g ≫ F₁ = F₁ ≫ τ g) (h₂ : ∀ g, ρ g ≫ F₂ = F₂ ≫ τ g) (e : F = F₁ + F₂)
    (n : ℕ) (z : (fixedChains R L Finset.univ C ρ).X n) :
    ((fixedMap R L Finset.univ C ρ D τ F h).f n).hom z =
      ((fixedMap R L Finset.univ C ρ D τ F₁ h₁).f n).hom z +
        ((fixedMap R L Finset.univ C ρ D τ F₂ h₂).f n).hom z := by
  apply fixedVal_injective R L Finset.univ D τ n
  rw [map_add, fixedMap_val, fixedMap_val, fixedMap_val, e, HomologicalComplex.add_f_apply,
    ModuleCat.hom_add, TensorProduct.map_add_left, LinearMap.add_apply]

end Fixed

variable (s : S)

/-- Invariant chains: weighted pushforward to the whole space. -/
def fixTop (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (hg : ∀ g p, w (deformAct (closedAtlas SA hv s) I J g p) = w p) :
    twistedChains (closedAtlas SA hv s) R I J (closedK SA K s) ⟶ twistedChains SA.atlas R I J K :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s))
    _ (deformChainAct SA.atlas R I J K) (rawTop SA hv I J R K s w hw)
    (fun g => rawTop_equivariant SA hv I J R K s w hw g (hg g))

/-- Invariant chains: pushforward between closed strata. -/
def fixStratum {s t : S} (hst : s ≤ t) :
    twistedChains (closedAtlas SA hv s) R I J (closedK SA K s) ⟶
      twistedChains (closedAtlas SA hv t) R I J (closedK SA K t) :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s))
    _ (deformChainAct (closedAtlas SA hv t) R I J (closedK SA K t))
    (rawStratum SA hv I J R K hst) (rawStratum_equivariant SA hv I J R K hst)

/-- Invariant chains: weighted pushforward into the boundary of the whole space. -/
def fixBdy {s : S} (hs : s ∈ SA.baseStrata.boundary)
    (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (hg : ∀ g p, w (deformAct (closedAtlas SA hv s) I J g p) = w p) :
    twistedChains (closedAtlas SA hv s) R I J (closedK SA K s) ⟶ boundaryChains SA.atlas R I J K :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv s) R I J (closedK SA K s))
    _ (boundaryChainAct SA.atlas R I J K) (rawBdy SA hv I J R K hs w hw)
    (fun g => rawBdy_equivariant SA hv I J R K hs w hw g (hg g))


/-! ## A lower stratum inside the boundary of a closed stratum -/

theorem inclStratum_mem_boundary {t s : S} (hts : t < s) (I J : Finset ι)
    (p : ↥(deform (closedAtlas SA hv t) I J)) :
    inclStratum SA hv I J hts.le p ∈ boundaryPart (closedAtlas SA hv s) I J :=
  show SA.chartLevel J p.val.2.2.val < s from lt_of_le_of_lt p.val.2.2.property hts

/-- `X_{≤ t}` lands in the boundary of `X_{≤ s}` when `t < s`. -/
def inclStratumBdy {t s : S} (hts : t < s) (I J : Finset ι) :
    C(↥(deform (closedAtlas SA hv t) I J), ↥(boundaryPart (closedAtlas SA hv s) I J)) where
  toFun p := ⟨inclStratum SA hv I J hts.le p, inclStratum_mem_boundary SA hv hts I J p⟩
  continuous_toFun := (inclStratum SA hv I J hts.le).continuous.subtype_mk _

def rawStratumBdy {t s : S} (hts : t < s) (I J : Finset ι) (R : Type) [CommRing R] (K : KSet X) :
    HA.singularPair R (supp (closedAtlas SA hv t) I J (closedK SA K t))ᶜ ⟶
      HA.singularPair R (boundarySupport (closedAtlas SA hv s) I J (closedK SA K s))ᶜ :=
  HA.pairMap R _ _ (inclStratumBdy SA hv hts I J)
    (fun p hp hq => hp ((mem_supp_inclStratum SA hv I J hts.le K p).1 hq))

theorem rawStratumBdy_equivariant {t s : S} (hts : t < s) (I J : Finset ι) (R : Type) [CommRing R]
    (K : KSet X) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv t) R I J (closedK SA K t) g ≫
        rawStratumBdy SA hv hts I J R K =
      rawStratumBdy SA hv hts I J R K ≫
        boundaryChainAct (closedAtlas SA hv s) R I J (closedK SA K s) g := by
  unfold rawStratumBdy deformChainAct boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

/-- Invariant chains: a lower stratum pushed into the boundary of a closed stratum. -/
def fixStratumBdy {t s : S} (hts : t < s) (I J : Finset ι) (R : Type) [CommRing R] (K : KSet X) :
    twistedChains (closedAtlas SA hv t) R I J (closedK SA K t) ⟶
      boundaryChains (closedAtlas SA hv s) R I J (closedK SA K s) :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv t) R I J (closedK SA K t))
    _ (boundaryChainAct (closedAtlas SA hv s) R I J (closedK SA K s))
    (rawStratumBdy SA hv hts I J R K) (rawStratumBdy_equivariant SA hv hts I J R K)

/-! ## Chains of an empty chart -/

theorem partialRel_eq_zero_of_isEmpty {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {e : ℤ} (A : GA.Atlas Y ι e) (R : Type) [CommRing R] (I J : Finset ι) (K : KSet Y) (m : ℤ)
    [IsEmpty ↥(deform A I J)] (x : ((partialRel A R I J).obj K).X m) : x = 0 := by
  have h0 : ∀ i : ℕ, IsZero ((HA.singularPair R (supp A I J K)ᶜ).X i) := by
    intro i
    have hz : IsZero (((HA.singularFunctor R).obj (TopCat.of ↥(deform A I J))).X i) := by
      have : IsEmpty (C(SPt i, ↥(deform A I J))) :=
        ⟨fun f => IsEmpty.false (f (vertex0 i))⟩
      have : Subsingleton (C(SPt i, ↥(deform A I J)) →₀ R) := inferInstance
      exact @ModuleCat.isZero_of_subsingleton R _
        (((HA.singularFunctor R).obj (TopCat.of ↥(deform A I J))).X i) this
    have hepi : Epi ((HA.singularPairProj R (supp A I J K)ᶜ).f i) := by
      have : Epi (HA.singularPairProj R (supp A I J K)ᶜ) := by
        unfold HA.singularPairProj
        infer_instance
      infer_instance
    exact IsZero.of_epi_eq_zero ((HA.singularPairProj R (supp A I J K)ᶜ).f i) (hz.eq_of_src _ _)
  by_cases hm : m ≤ e + (GA.dimE A.lab Finset.univ : ℤ)
  · have hz : IsZero (((partialRel A R I J).obj K).X m) := by
      have hf : (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))).f
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat = m := chainIndex_toNat _ _ hm
      refine IsZero.of_iso ?_ (HomologicalComplex.extendXIso (twistedChains A R I J K)
        (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))) hf)
      have hsub : Subsingleton (rawChains A R I J K
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) :=
        ⟨fun a b => (eq_zero_of_isZero (h0 _) a).trans (eq_zero_of_isZero (h0 _) b).symm⟩
      have : Subsingleton ((twistedChains A R I J K).X
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) := by
        refine ⟨fun a b => ?_⟩
        apply fixedVal_injective R A.lab Finset.univ _ (deformChainAct A R I J K)
        exact Subsingleton.elim (α := rawChains A R I J K _ ⊗[R]
          Module.Dual R (GA.ObsLine A.lab Finset.univ R)) _ _
      exact ModuleCat.isZero_of_subsingleton _
    exact eq_zero_of_isZero hz x
  · exact eq_zero_of_isZero (HA.regrade_isZero_of_lt R _ m (twistedChains A R I J K) (by omega)) x

end ImplicitAtlas.Full.VA.StratumTotal
end
