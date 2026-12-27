import Mathlib
import ImplicitAtlas.Specs.Full.FA.CornerAtlas

/-!
Transport of a stratified implicit atlas (Pardon, Definition 6.1.6) along a homeomorphism of the
spaces, an order isomorphism of the stratum posets and a reindexing of the index set.

The data of a transport (`TransportData`) contains three fields (`E`, `b`, `str`) which are
uniquely determined by the accompanying heterogeneous equality, so two transport data agree as
soon as `g`, `φ`, `r` and `J` agree.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback

/-! ### Casts -/

section Casts

variable {ι : Type}

theorem heq_app {α : Type*} {β : α → Type*} (f : ∀ a, β a) {x y : α} (h : x = y) :
    HEq (f x) (f y) := by
  subst h; rfl

/-- Reindexing of the labels along `r`. -/
def relabel {κ : Type} (L : GA.Labels.{0, 0} ι) (r : κ → ι) : GA.Labels.{0, 0} κ where
  Γ k := L.Γ (r k)
  group k := L.group (r k)
  finiteGroup k := L.finiteGroup (r k)
  E k := L.E (r k)
  normed k := L.normed (r k)
  normedSpace k := L.normedSpace (r k)
  finiteDimensional k := L.finiteDimensional (r k)
  ρ k := L.ρ (r k)

def castΓ (L : GA.Labels.{0, 0} ι) {a b : ι} (h : a = b) : L.Γ a ≃* L.Γ b := by
  subst h; exact MulEquiv.refl _

theorem castΓ_heq (L : GA.Labels.{0, 0} ι) {a b : ι} (h : a = b) (x : L.Γ a) :
    HEq (castΓ L h x) x := by
  subst h; rfl

variable {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)

def spaceCongr {A B : Finset ι} (h : A = B) : C.space A ≃ₜ C.space B := by
  subst h; exact Homeomorph.refl _

theorem spaceCongr_heq {A B : Finset ι} (h : A = B) (x : C.space A) :
    HEq (spaceCongr C h x) x := by
  subst h; rfl

theorem act_congr {A B : Finset ι} (h : A = B) (x : GA.Gamma L A) (x' : GA.Gamma L B)
    (hx : ∀ (a : ↥A) (b : ↥B), a.1 = b.1 → HEq (x a) (x' b)) (y : C.space A) :
    spaceCongr C h (C.act A x y) = C.act B x' (spaceCongr C h y) := by
  subst h
  have : x = x' := funext fun a => eq_of_heq (hx a a rfl)
  subst this
  rfl

theorem coord_heq {A B : Finset ι} (h : A = B) (i : ι) (hi : i ∈ A) (hi' : i ∈ B)
    (y : C.space A) :
    HEq (C.coord B ⟨i, hi'⟩ (spaceCongr C h y)) (C.coord A ⟨i, hi⟩ y) := by
  subst h; rfl

theorem foot_mem_congr {A B A' B' : Finset ι} (h : A = B) (h' : A' = B') {y : C.space A}
    {y' : C.space B} (hy : HEq y y') : y ∈ C.foot A A' ↔ y' ∈ C.foot B B' := by
  subst h h'; rw [eq_of_heq hy]

theorem reg_mem_congr {A B : Finset ι} (h : A = B) {y : C.space A} {y' : C.space B}
    (hy : HEq y y') : y ∈ C.reg A ↔ y' ∈ C.reg B := by
  subst h; rw [eq_of_heq hy]

theorem bd_mem_congr {A B : Finset ι} (h : A = B) {y : C.space A} {y' : C.space B}
    (hy : HEq y y') : y ∈ C.bd A ↔ y' ∈ C.bd B := by
  subst h; rw [eq_of_heq hy]

theorem level_congr {S : Type*} (u : ∀ I, C.space I → S) {A B : Finset ι} (h : A = B)
    {y : C.space A} {y' : C.space B} (hy : HEq y y') : u A y = u B y' := by
  subst h; rw [eq_of_heq hy]

theorem graph_congr [DecidableEq ι] (P : GA.Footprints C) {A B A' B' : Finset ι} (h : A = B)
    (h' : A' = B') {y : C.space A'} {y' : C.space B'} (hy : HEq y y') {x : C.space A}
    {x' : C.space B} (hx : HEq x x') : GA.Foot P A A' y x ↔ GA.Foot P B B' y' x' := by
  subst h h'; rw [eq_of_heq hy, eq_of_heq hx]

end Casts

/-! ### Orientation systems on equal subsets -/

section Orient

variable {A : Type} [TopologicalSpace A]

def castOS {T T' : Set A} (h : T = T') (O : GA.OrientationSystem ↥T' ℤ) :
    GA.OrientationSystem ↥T ℤ := by
  subst h; exact O

theorem castOS_heq {T T' : Set A} (h : T = T') (O : GA.OrientationSystem ↥T' ℤ) :
    HEq (castOS h O) O := by
  subst h; rfl

def fiberEquiv {T T' : Set A} (h : T = T') (O : GA.OrientationSystem ↥T ℤ)
    (O' : GA.OrientationSystem ↥T' ℤ) (hO : HEq O O') (x : ↥T) (x' : ↥T') (e : x.1 = x'.1) :
    O.fiber x ≃ₗ[ℤ] O'.fiber x' := by
  subst h
  obtain rfl := eq_of_heq hO
  obtain rfl : x = x' := Subtype.ext e
  exact LinearEquiv.refl _ _

theorem fiberEquiv_heq {T T' : Set A} (h : T = T') (O : GA.OrientationSystem ↥T ℤ)
    (O' : GA.OrientationSystem ↥T' ℤ) (hO : HEq O O') (x : ↥T) (x' : ↥T') (e : x.1 = x'.1)
    (ω : O.fiber x) : HEq (fiberEquiv h O O' hO x x' e ω) ω := by
  subst h
  obtain rfl := eq_of_heq hO
  obtain rfl : x = x' := Subtype.ext e
  rfl

theorem isSection_transfer {T T' : Set A} (h : T = T') (O : GA.OrientationSystem ↥T ℤ)
    (O' : GA.OrientationSystem ↥T' ℤ) (hO : HEq O O') (K : Set ↥T)
    (sec : ∀ y : ↥K, O.fiber y.1) (K' : Set ↥T') (sec' : ∀ y : ↥K', O'.fiber y.1)
    (hK : ∀ (y : ↥T) (y' : ↥T'), y.1 = y'.1 → (y ∈ K ↔ y' ∈ K'))
    (hsec : ∀ (y : ↥K) (y' : ↥K'), y.1.1 = y'.1.1 → HEq (sec' y') (sec y))
    (hs : GA.IsSection O K sec) : GA.IsSection O' K' sec' := by
  subst h
  obtain rfl := eq_of_heq hO
  obtain rfl : K = K' := Set.ext fun y => hK y y rfl
  have : sec' = sec := funext fun y => eq_of_heq (hsec y y rfl)
  rw [this]; exact hs

theorem isSection_congr {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y ℤ)
    {K₁ K₂ : Set Y} {s₁ : ∀ y : ↥K₁, O.fiber y.1} {s₂ : ∀ y : ↥K₂, O.fiber y.1} (hK : K₁ = K₂)
    (hs : ∀ (z₁ : ↥K₁) (z₂ : ↥K₂), z₁.1 = z₂.1 → HEq (s₁ z₁) (s₂ z₂))
    (h : GA.IsSection O K₁ s₁) : GA.IsSection O K₂ s₂ := by
  subst hK
  have : s₁ = s₂ := funext fun z => eq_of_heq (hs z z rfl)
  exact this ▸ h

end Orient

/-! ### Relabelling stratifications -/

section Strata

variable {M S S' : Type} [TopologicalSpace M] [PartialOrder S] [PartialOrder S']

def relabelStrata (φ : S ≃o S') (τ : VA.Stratification M S') : VA.Stratification M S where
  level x := φ.symm (τ.level x)
  upper_open s := by
    have : {x : M | s ≤ φ.symm (τ.level x)} = {x | φ s ≤ τ.level x} := by
      ext x; exact φ.le_symm_apply
    rw [this]; exact τ.upper_open _
  boundary := φ ⁻¹' τ.boundary
  boundary_downward _ _ hst ht := τ.boundary_downward (φ.monotone hst) ht
  dim s := τ.dim (φ s)

theorem manifold_congr {A A' B B' : Set M} (hA : A = A') (hB : B = B') (k : ℤ)
    (h : VA.IsTopologicalManifoldWithBoundary (Subtype.val ⁻¹' B : Set ↥A) k) :
    VA.IsTopologicalManifoldWithBoundary (Subtype.val ⁻¹' B' : Set ↥A') k := by
  subst hA hB; exact h

theorem isCellLike_relabel (φ : S ≃o S') (τ : VA.Stratification M S') (n : ℤ)
    (h : VA.IsCellLike τ n) : VA.IsCellLike (relabelStrata φ τ) n := by
  refine ⟨?_, fun s => ?_⟩
  · have : VA.boundarySet (relabelStrata φ τ) = VA.boundarySet τ := by
      ext x
      show φ (φ.symm (τ.level x)) ∈ τ.boundary ↔ τ.level x ∈ τ.boundary
      rw [φ.apply_symm_apply]
    rw [this]; exact h.1
  · have h1 : VA.closedStratum τ (φ s) = VA.closedStratum (relabelStrata φ τ) s := by
      ext x; exact φ.symm_apply_le.symm
    have h2 : VA.lowerStrata τ (φ s) = VA.lowerStrata (relabelStrata φ τ) s := by
      ext x
      show τ.level x < φ s ↔ φ.symm (τ.level x) < s
      rw [← φ.lt_iff_lt, φ.apply_symm_apply]
    exact manifold_congr h1 h2 _ (h.2 (φ s))

end Strata

/-! ### Transport data -/

variable {X' S' ι : Type} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  [PartialOrder S'] [Fintype S'] [DecidableEq ι] {d : ℤ}

/-- The closed strata of the transported atlas. -/
def tset {S : Type} [PartialOrder S] (SA : VA.StratifiedAtlas X' S' ι d) (φ : S ≃o S')
    (A : Finset ι) (s : S) : Set ↥(SA.atlas.charts.reg A) :=
  {y | φ.symm (SA.chartLevel A y.val) ≤ s}

theorem tset_eq {S : Type} [PartialOrder S] (SA : VA.StratifiedAtlas X' S' ι d) (φ : S ≃o S')
    (A : Finset ι) (s : S) :
    tset SA φ A s = VA.regClosedStratum SA.atlas SA.chartLevel A (φ s) := by
  ext y; exact φ.symm_apply_le

structure TransportData (SA : VA.StratifiedAtlas X' S' ι d) (X S : Type) [TopologicalSpace X]
    [PartialOrder S] (κ : Type) [DecidableEq κ] where
  g : X ≃ₜ X'
  φ : S ≃o S'
  r : κ → ι
  r_inj : Function.Injective r
  r_surj : Function.Surjective r
  J : Finset κ → Finset ι
  hJ : ∀ I, J I = I.image r
  E : ∀ I, GA.Gamma (relabel SA.atlas.lab r) I ≃* GA.Gamma SA.atlas.lab (J I)
  E_heq : ∀ (I : Finset κ) (x : GA.Gamma (relabel SA.atlas.lab r) I) (a : ↥I) (c : ↥(J I)),
    r a.1 = c.1 → HEq (E I x c) (x a)
  b : X ≃ₜ SA.atlas.charts.space (J ∅)
  hb : ∀ x, HEq (b x) (SA.atlas.base (g x))
  str : ∀ (I : Finset κ) (s : S), GA.OrientationSystem ↥(tset SA φ (J I) s) ℤ
  str_heq : ∀ I s, HEq (str I s) (SA.normalCompat.stratumOrient (J I) (φ s))

namespace TransportData

variable {X S κ : Type} [TopologicalSpace X] [PartialOrder S] [DecidableEq κ]
  {SA : VA.StratifiedAtlas X' S' ι d} (D : TransportData SA X S κ)

theorem mem {I : Finset κ} {k : κ} (h : k ∈ I) : D.r k ∈ D.J I := by
  rw [D.hJ]; exact Finset.mem_image_of_mem _ h

theorem mem_iff {I : Finset κ} {k : κ} : D.r k ∈ D.J I ↔ k ∈ I := by
  refine ⟨fun h => ?_, D.mem⟩
  rw [D.hJ] at h
  obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
  exact D.r_inj e ▸ ha

theorem preim {I : Finset κ} {c : ι} (h : c ∈ D.J I) : ∃ a ∈ I, D.r a = c := by
  rw [D.hJ] at h; exact Finset.mem_image.1 h

theorem sub {I I' : Finset κ} (h : I ⊆ I') : D.J I ⊆ D.J I' := by
  rw [D.hJ, D.hJ]; exact Finset.image_subset_image h

theorem sub_iff {I I' : Finset κ} : D.J I ⊆ D.J I' ↔ I ⊆ I' :=
  ⟨fun h _ ha => D.mem_iff.1 (h (D.mem ha)), D.sub⟩

theorem union (I I' : Finset κ) : D.J (I ∪ I') = D.J I ∪ D.J I' := by
  rw [D.hJ, D.hJ, D.hJ, Finset.image_union]

theorem empty : D.J ∅ = ∅ := by rw [D.hJ, Finset.image_empty]

theorem surj (A : Finset ι) : ∃ I, D.J I = A := by
  refine ⟨A.image (Function.surjInv D.r_surj), ?_⟩
  rw [D.hJ, Finset.image_image]
  have : D.r ∘ Function.surjInv D.r_surj = id := funext (Function.surjInv_eq D.r_surj)
  rw [this, Finset.image_id]

theorem E_res {I I' : Finset κ} (h : I ⊆ I') (x : GA.Gamma (relabel SA.atlas.lab D.r) I') :
    D.E I (GA.gammaRes _ h x) = GA.gammaRes _ (D.sub h) (D.E I' x) := by
  funext c
  obtain ⟨a, ha, hac⟩ := D.preim c.2
  exact eq_of_heq ((D.E_heq I _ ⟨a, ha⟩ c hac).trans
    (D.E_heq I' x ⟨a, h ha⟩ ⟨c.1, D.sub h c.2⟩ hac).symm)

theorem dimE_eq (I : Finset κ) :
    GA.dimE (relabel SA.atlas.lab D.r) I = GA.dimE SA.atlas.lab (D.J I) := by
  unfold GA.dimE
  rw [D.hJ, Finset.sum_image (fun a _ b _ h => D.r_inj h)]
  rfl

def dEquiv (I I' : Finset κ) : ↥(I' \ I) ≃ ↥(D.J I' \ D.J I) :=
  Equiv.ofBijective
    (fun a => ⟨D.r a.1, Finset.mem_sdiff.2 ⟨D.mem (Finset.mem_sdiff.1 a.2).1,
      fun h => (Finset.mem_sdiff.1 a.2).2 (D.mem_iff.1 h)⟩⟩)
    ⟨fun _ _ h => Subtype.ext (D.r_inj (congrArg Subtype.val h)), fun c => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 c.2
      obtain ⟨a, ha, hac⟩ := D.preim h1
      exact ⟨⟨a, Finset.mem_sdiff.2 ⟨ha, fun h => h2 (hac ▸ D.mem h)⟩⟩, Subtype.ext hac⟩⟩

def eDiff (I I' : Finset κ) :
    GA.E SA.atlas.lab (D.J I' \ D.J I) ≃ₜ GA.E (relabel SA.atlas.lab D.r) (I' \ I) :=
  (Homeomorph.piCongrLeft (Y := fun c : ↥(D.J I' \ D.J I) => SA.atlas.lab.E c.1)
    (D.dEquiv I I')).symm

/-! ### Charts and footprint maps -/

def charts : GA.Charts.{0, 0, 0} (relabel SA.atlas.lab D.r) where
  space I := SA.atlas.charts.space (D.J I)
  topology I := SA.atlas.charts.topology (D.J I)
  hausdorff I := SA.atlas.charts.hausdorff (D.J I)
  act I x y := SA.atlas.charts.act (D.J I) (D.E I x) y
  act_continuous I x := SA.atlas.charts.act_continuous _ _
  act_one I y := by
    show SA.atlas.charts.act (D.J I) (D.E I 1) y = y
    rw [map_one]; exact SA.atlas.charts.act_one _ _
  act_mul I x x' y := by
    show SA.atlas.charts.act (D.J I) (D.E I (x * x')) y = _
    rw [map_mul]; exact SA.atlas.charts.act_mul _ _ _ _
  coord I a y := SA.atlas.charts.coord (D.J I) ⟨D.r a.1, D.mem a.2⟩ y
  continuous_coord I a := SA.atlas.charts.continuous_coord _ _
  coord_act I a x y := by
    have h1 : D.E I x ⟨D.r a.1, D.mem a.2⟩ = x a :=
      eq_of_heq (D.E_heq I x a ⟨_, D.mem a.2⟩ rfl)
    have h2 := SA.atlas.charts.coord_act (D.J I) ⟨D.r a.1, D.mem a.2⟩ (D.E I x) y
    rw [h1] at h2
    exact h2
  foot I I' := SA.atlas.charts.foot (D.J I) (D.J I')
  foot_open I I' h := SA.atlas.charts.foot_open _ _ (D.sub h)
  foot_act I I' h x y hy := SA.atlas.charts.foot_act _ _ (D.sub h) _ _ hy
  reg I := SA.atlas.charts.reg (D.J I)
  reg_act I x y hy := SA.atlas.charts.reg_act _ _ _ hy
  bd I := SA.atlas.charts.bd (D.J I)
  bd_closed I := SA.atlas.charts.bd_closed _
  bd_act I x y hy := SA.atlas.charts.bd_act _ _ _ hy

theorem extraZero_eq (I I' : Finset κ) :
    GA.extraZero D.charts I I' = GA.extraZero SA.atlas.charts (D.J I) (D.J I') := by
  ext y
  constructor
  · intro H c hc
    obtain ⟨k, hk, hkc⟩ := D.preim c.2
    have hkI : k ∉ I := fun h => hc (hkc ▸ D.mem h)
    have h1 := H ⟨k, hk⟩ hkI
    have e : (⟨D.r k, D.mem hk⟩ : ↥(D.J I')) = c := Subtype.ext hkc
    exact e ▸ h1
  · intro H a ha
    exact H ⟨D.r a.1, D.mem a.2⟩ (fun h => ha (D.mem_iff.1 h))

def footprints : GA.Footprints D.charts where
  psi I I' h y := SA.atlas.transitions.psi (D.J I) (D.J I') (D.sub h)
    (Homeomorph.setCongr (D.extraZero_eq I I') y)
  cont I I' h := (SA.atlas.transitions.cont _ _ _).comp
    (Homeomorph.setCongr (D.extraZero_eq I I')).continuous
  opn I I' h := (SA.atlas.transitions.opn _ _ _).comp
    (Homeomorph.setCongr (D.extraZero_eq I I')).isOpenMap
  surj I I' h := (SA.atlas.transitions.surj _ _ _).comp
    (Homeomorph.setCongr (D.extraZero_eq I I')).surjective
  orbit I I' h y z := by
    refine (SA.atlas.transitions.orbit (D.J I) (D.J I') (D.sub h) _ _).trans ?_
    constructor
    · rintro ⟨x', hx', hact⟩
      refine ⟨(D.E I').symm x', ?_, ?_⟩
      · apply (D.E I).injective
        rw [D.E_res, MulEquiv.apply_symm_apply, hx']
        exact (map_one (D.E I)).symm
      · show SA.atlas.charts.act (D.J I') (D.E I' ((D.E I').symm x')) y.val = z.val
        rw [MulEquiv.apply_symm_apply]; exact hact
    · rintro ⟨x, hx, hact⟩
      refine ⟨D.E I' x, ?_, hact⟩
      rw [← D.E_res, hx]; exact map_one (D.E I)
  equivariant I I' h x y := by
    show _ = SA.atlas.charts.act (D.J I) (D.E I (GA.gammaRes _ h x)) _
    rw [D.E_res]
    exact SA.atlas.transitions.equivariant (D.J I) (D.J I') (D.sub h) (D.E I' x)
      (Homeomorph.setCongr (D.extraZero_eq I I') y)

theorem graph_iff (I I' : Finset κ) (y : D.charts.space I') (x : D.charts.space I) :
    GA.Foot D.footprints I I' y x ↔
      GA.Foot SA.atlas.transitions (D.J I) (D.J I') y x := by
  constructor
  · rintro ⟨h, z, hψ⟩
    exact ⟨D.sub h, (Set.ext_iff.1 (D.extraZero_eq I I') y).1 z, hψ⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨D.sub_iff.1 h, (Set.ext_iff.1 (D.extraZero_eq I I') y).2 z, hψ⟩

theorem compatible : GA.Compatible D.footprints := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := SA.atlas.compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [D.graph_iff]
    exact c1 (D.J I) x y
  · intro I I' K h1 h2 z x
    rw [D.graph_iff]
    refine (c2 _ _ _ (D.sub h1) (D.sub h2) z x).trans ?_
    exact exists_congr fun y => and_congr (D.graph_iff _ _ _ _).symm (D.graph_iff _ _ _ _).symm
  · intro I I' h y x hf a
    exact c3 (D.J I) (D.J I') (D.sub h) y x ((D.graph_iff _ _ _ _).1 hf) ⟨D.r a.1, D.mem a.2⟩
  · intro I
    exact c4 (D.J I)
  · intro I I' K h1 h2
    show SA.atlas.charts.foot (D.J I) (D.J I') ∩ SA.atlas.charts.foot (D.J I) (D.J K) =
      SA.atlas.charts.foot (D.J I) (D.J (I' ∪ K))
    rw [D.union]
    exact c5 _ _ _ (D.sub h1) (D.sub h2)
  · intro I I' K h y x hf
    exact c6 _ _ _ (D.sub h) y x ((D.graph_iff _ _ _ _).1 hf)
  · intro I I' y x hf
    exact c7 _ _ y x ((D.graph_iff _ _ _ _).1 hf)

theorem localProjection {I I' : Finset κ} (y : D.charts.space I')
    (hp : GA.LocalProjection SA.atlas.charts d (D.J I) (D.J I') y) :
    GA.LocalProjection D.charts d I I' y := by
  rcases hp with ⟨m, hm, e, he, H⟩ | ⟨m, hm, e, he, hbd, H⟩
  · refine Or.inl ⟨m, by rw [D.dimE_eq]; exact hm,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (D.eDiff I I')), ?_, ?_⟩
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := H z hz'
      refine ⟨?_, h2⟩
      show D.eDiff I I' (e z).2 = _
      rw [h1]; rfl
  · refine Or.inr ⟨m, by rw [D.dimE_eq]; exact hm,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (D.eDiff I I')), ?_, hbd, ?_⟩
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := H z hz'
      refine ⟨?_, h2⟩
      show D.eDiff I I' (e z).2 = _
      rw [h1]; rfl

variable [CompactSpace X] [T2Space X]

def atlas : GA.Atlas X κ d where
  lab := relabel SA.atlas.lab D.r
  charts := D.charts
  transitions := D.footprints
  base := D.b
  compatible := D.compatible
  reg_open I := SA.atlas.reg_open (D.J I)
  lifts I I' h y x hf hx := by
    obtain ⟨hy, hlp, hfree⟩ := SA.atlas.lifts (D.J I) (D.J I') (D.sub h) y x
      ((D.graph_iff _ _ _ _).1 hf) hx
    refine ⟨hy, D.localProjection y hlp, fun g hg hact => ?_⟩
    have h1 : GA.gammaRes SA.atlas.lab (D.sub h) (D.E I' g) =
        GA.gammaOne SA.atlas.lab (D.J I) := by
      rw [← D.E_res, hg]; exact map_one (D.E I)
    have h2 := hfree (D.E I' g) h1 hact
    exact (D.E I').injective (h2.trans (map_one (D.E I')).symm)
  covering x := by
    obtain ⟨A, y, hy, hf⟩ := SA.atlas.covering (D.g x)
    obtain ⟨I, rfl⟩ := D.surj A
    refine ⟨I, y, hy, (D.graph_iff _ _ _ _).2 ?_⟩
    exact (graph_congr SA.atlas.charts SA.atlas.transitions D.empty rfl HEq.rfl (D.hb x)).2 hf

def strata : VA.Stratification X S where
  level x := D.φ.symm (SA.baseStrata.level (D.g x))
  upper_open s := by
    have : {x : X | s ≤ D.φ.symm (SA.baseStrata.level (D.g x))} =
        D.g ⁻¹' {x' | D.φ s ≤ SA.baseStrata.level x'} := by
      ext x; exact D.φ.le_symm_apply
    rw [this]; exact (SA.baseStrata.upper_open _).preimage D.g.continuous
  boundary := D.φ ⁻¹' SA.baseStrata.boundary
  boundary_downward _ _ hst ht := SA.baseStrata.boundary_downward (D.φ.monotone hst) ht
  dim s := SA.baseStrata.dim (D.φ s)

def level (I : Finset κ) (y : D.atlas.charts.space I) : S := D.φ.symm (SA.chartLevel (D.J I) y)

theorem agree : VA.strataAgree D.strata D.atlas D.level := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    show D.φ (D.φ.symm (SA.baseStrata.level (D.g x))) ∈ SA.baseStrata.boundary ↔
      D.b x ∈ SA.atlas.charts.bd (D.J ∅)
    rw [D.φ.apply_symm_apply, bd_mem_congr SA.atlas.charts D.empty (D.hb x)]
    exact Set.ext_iff.1 SA.agree.1 (D.g x)
  · intro x
    show D.φ.symm (SA.chartLevel (D.J ∅) (D.b x)) = D.φ.symm (SA.baseStrata.level (D.g x))
    rw [level_congr SA.atlas.charts SA.chartLevel D.empty (D.hb x), SA.agree.2.1]
  · intro I I' y x hf
    exact congrArg D.φ.symm (SA.agree.2.2 (D.J I) (D.J I') y x ((D.graph_iff _ _ _ _).1 hf))

theorem stratifiedProjection {I I' : Finset κ} (y : D.atlas.charts.space I')
    (hp : VA.StratifiedLocalProjection SA.baseStrata SA.atlas SA.chartLevel (D.J I) (D.J I') y) :
    VA.StratifiedLocalProjection D.strata D.atlas D.level I I' y := by
  rcases hp with ⟨m, hm, e, he, H, τ, hτb, hτd, hτc, hτu⟩ |
    ⟨m, hm, e, he, hbd, H, τ, hτb, hτd, hτc, hτu⟩
  · refine Or.inl ⟨m, ?_,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (D.eDiff I I')), ?_, ?_,
      relabelStrata D.φ τ, ?_, ?_, isCellLike_relabel _ _ _ hτc, ?_⟩
    · show (m : ℤ) = d + (GA.dimE (relabel SA.atlas.lab D.r) I : ℤ)
      rw [D.dimE_eq]; exact hm
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := H z hz'
      refine ⟨?_, h2⟩
      show D.eDiff I I' (e z).2 = _
      rw [h1]; rfl
    · show D.φ ⁻¹' τ.boundary = D.φ ⁻¹' SA.baseStrata.boundary
      rw [hτb]
    · intro s
      show τ.dim (D.φ s) = SA.baseStrata.dim (D.φ s) +
        (GA.dimE (relabel SA.atlas.lab D.r) I : ℤ)
      rw [D.dimE_eq]; exact hτd _
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      exact congrArg D.φ.symm (hτu z hz')
  · refine Or.inr ⟨m, ?_,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (D.eDiff I I')), ?_, hbd, ?_,
      relabelStrata D.φ τ, ?_, ?_, isCellLike_relabel _ _ _ hτc, ?_⟩
    · show (m : ℤ) + 1 = d + (GA.dimE (relabel SA.atlas.lab D.r) I : ℤ)
      rw [D.dimE_eq]; exact hm
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := H z hz'
      refine ⟨?_, h2⟩
      show D.eDiff I I' (e z).2 = _
      rw [h1]; rfl
    · show D.φ ⁻¹' τ.boundary = D.φ ⁻¹' SA.baseStrata.boundary
      rw [hτb]
    · intro s
      show τ.dim (D.φ s) = SA.baseStrata.dim (D.φ s) +
        (GA.dimE (relabel SA.atlas.lab D.r) I : ℤ)
      rw [D.dimE_eq]; exact hτd _
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      exact congrArg D.φ.symm (hτu z hz')

def orient : VA.StratumOrientationData S D.strata.dim where
  line s := SA.orientData.line (D.φ s)
  coboundary _ _ hst hdim := SA.orientData.coboundary (D.φ.monotone hst) hdim
  coboundary_odd _ _ hst hdim := SA.orientData.coboundary_odd (D.φ.monotone hst) hdim

/-! ### Normal orientations -/

/-- A point of a transported closed stratum, seen in the original closed stratum. -/
def up (I : Finset κ) (s : S) (y : ↥(tset SA D.φ (D.J I) s)) :
    ↥(VA.regClosedStratum SA.atlas SA.chartLevel (D.J I) (D.φ s)) :=
  ⟨y.1, (Set.ext_iff.1 (tset_eq SA D.φ (D.J I) s) y.1).1 y.2⟩

def down (I : Finset κ) (s : S)
    (y : ↥(VA.regClosedStratum SA.atlas SA.chartLevel (D.J I) (D.φ s))) :
    ↥(tset SA D.φ (D.J I) s) :=
  ⟨y.1, (Set.ext_iff.1 (tset_eq SA D.φ (D.J I) s) y.1).2 y.2⟩

def iso (I : Finset κ) (s : S) (y : ↥(tset SA D.φ (D.J I) s)) :
    (D.str I s).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient (D.J I) (D.φ s)).fiber (D.up I s y) :=
  fiberEquiv (tset_eq SA D.φ (D.J I) s) _ _ (D.str_heq I s) y (D.up I s y) rfl

theorem iso_heq (I : Finset κ) (s : S) (y : ↥(tset SA D.φ (D.J I) s))
    (ω : (D.str I s).fiber y) : HEq (D.iso I s y ω) ω :=
  fiberEquiv_heq _ _ _ _ _ _ _ _

theorem normal_value (I : Finset κ) (s : S) (K : Set ↥(tset SA D.φ (D.J I) s))
    (sec : ∀ y : ↥K, (D.str I s).fiber y.val) (v : (SA.orientData.line (D.φ s)).carrier)
    (c₁ : ↥(D.down I s ⁻¹' K)) (c₂ : ↥K) (h : c₁.1.1 = c₂.1.1) :
    HEq (SA.normalCompat.normalIso (D.J I) (D.φ s) c₁.1
          (TensorProduct.tmul ℤ (D.iso I s (D.down I s c₁.1) (sec ⟨D.down I s c₁.1, c₁.2⟩)) v))
      (SA.normalCompat.normalIso (D.J I) (D.φ s) (D.up I s c₂.1)
          (TensorProduct.tmul ℤ (D.iso I s c₂.1 (sec c₂)) v)) := by
  obtain rfl : c₁ = ⟨D.up I s c₂.1, c₂.2⟩ := Subtype.ext (Subtype.ext h)
  rfl

def normal : VA.NormalOrientationCompatibility D.strata D.atlas D.level D.orient where
  regOrient I := SA.normalCompat.regOrient (D.J I)
  stratumOrient I s := D.str I s
  boundaryIso I s t hst hdim y :=
    (D.iso I t ⟨y.1, le_trans y.2 hst⟩).trans
      ((SA.normalCompat.boundaryIso (D.J I) (D.φ.monotone hst) hdim (D.up I s y)).trans
        (D.iso I s y).symm)
  footRegIso I I' y x hf :=
    SA.normalCompat.footRegIso (D.J I) (D.J I') y x ((D.graph_iff _ _ _ _).1 hf)
  footStratumIso I I' s y x hf :=
    (D.iso I s x).trans
      ((SA.normalCompat.footStratumIso (D.J I) (D.J I') (D.φ s) (D.up I' s y) (D.up I s x)
          ((D.graph_iff _ _ _ _).1 hf)).trans (D.iso I' s y).symm)
  normalIso I s y :=
    (TensorProduct.congr (D.iso I s y)
        (LinearEquiv.refl ℤ (SA.orientData.line (D.φ s)).carrier)).trans
      (SA.normalCompat.normalIso (D.J I) (D.φ s) (D.up I s y))
  normalIso_sections I s K sec v hsec := by
    have h' : GA.IsSection (SA.normalCompat.stratumOrient (D.J I) (D.φ s)) (D.down I s ⁻¹' K)
        (fun y' => D.iso I s (D.down I s y'.1) (sec ⟨D.down I s y'.1, y'.2⟩)) := by
      refine isSection_transfer (tset_eq SA D.φ (D.J I) s) (D.str I s) _ (D.str_heq I s) K sec _ _
        (fun y y' e => ?_) (fun y y' e => ?_) hsec
      · have : y = D.down I s y' := Subtype.ext e
        subst this; rfl
      · refine (D.iso_heq _ _ _ _).trans (heq_app sec ?_)
        exact Subtype.ext (Subtype.ext e.symm)
    have h'' := SA.normalCompat.normalIso_sections (D.J I) (D.φ s) (D.down I s ⁻¹' K) _ v h'
    refine isSection_congr _ ?_ (fun z₁ z₂ hz => ?_) h''
    · ext z
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact ⟨D.down I s y', hy', rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨D.up I s y, hy, rfl⟩
    · simp only [eqRec_heq_iff_heq, heq_eqRec_iff_heq]
      refine D.normal_value I s K sec v _ _ ?_
      generalize_proofs p₁ p₂
      exact p₁.choose_spec.trans (hz.trans p₂.choose_spec.symm)
  foot_compat I I' s y x hf ω v :=
    (congrArg (fun z : (SA.normalCompat.stratumOrient (D.J I') (D.φ s)).fiber (D.up I' s y) =>
        SA.normalCompat.normalIso (D.J I') (D.φ s) (D.up I' s y) (TensorProduct.tmul ℤ z v))
      ((D.iso I' s y).apply_symm_apply _)).trans
      (SA.normalCompat.foot_compat (D.J I) (D.J I') (D.φ s) (D.up I' s y) (D.up I s x)
        ((D.graph_iff _ _ _ _).1 hf) (D.iso I s x ω) v)
  diagram_611 I s t hst hdim y ω v :=
    (congrArg (fun z : (SA.normalCompat.stratumOrient (D.J I) (D.φ t)).fiber
          (D.up I t ⟨y.1, le_trans y.2 hst⟩) =>
        SA.normalCompat.normalIso (D.J I) (D.φ t) (D.up I t ⟨y.1, le_trans y.2 hst⟩)
          (TensorProduct.tmul ℤ z (SA.orientData.coboundary (D.φ.monotone hst) hdim v)))
      ((D.iso I t ⟨y.1, le_trans y.2 hst⟩).apply_symm_apply _)).trans
      (SA.normalCompat.diagram_611 (D.J I) (D.φ.monotone hst) hdim (D.up I s y)
        (D.iso I s y ω) v)
  boundaryIso_anticomm I s t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ := by
    have key := SA.normalCompat.boundaryIso_anticomm (D.J I) (D.φ.monotone h₁)
      (D.φ.monotone h₁') (D.φ.monotone h₂) (D.φ.monotone h₂') d₁ d₁' d₂ d₂'
      (fun e => hne (D.φ.injective e)) (D.up I s y)
      (D.iso I w ⟨y.1, le_trans y.2 (le_trans h₁ h₁')⟩ θ)
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact (congrArg (D.iso I s y).symm key).trans (map_neg _ _)

variable [Fintype S]

/-- The transported stratified atlas. -/
def stratified : VA.StratifiedAtlas X S κ d where
  atlas := D.atlas
  baseStrata := D.strata
  chartLevel := D.level
  chart_lsc I s := by
    have : {y : D.atlas.charts.space I | s ≤ D.level I y} =
        {y : SA.atlas.charts.space (D.J I) | D.φ s ≤ SA.chartLevel (D.J I) y} := by
      ext y; exact D.φ.le_symm_apply
    rw [this]; exact SA.chart_lsc _ _
  chart_bd I := by
    ext y
    show D.φ (D.φ.symm (SA.chartLevel (D.J I) y)) ∈ SA.baseStrata.boundary ↔
      y ∈ SA.atlas.charts.bd (D.J I)
    rw [D.φ.apply_symm_apply]
    exact Set.ext_iff.1 (SA.chart_bd (D.J I)) y
  chart_inv I g y := congrArg D.φ.symm (SA.chart_inv (D.J I) (D.E I g) y)
  agree := D.agree
  stratified_lifts I I' h y x hf hx := D.stratifiedProjection y
    (SA.stratified_lifts (D.J I) (D.J I') (D.sub h) y x ((D.graph_iff _ _ _ _).1 hf) hx)
  orientData := D.orient
  normalCompat := D.normal

end TransportData

end ImplicitAtlas.Full.FA.ResolutionPullback

end
