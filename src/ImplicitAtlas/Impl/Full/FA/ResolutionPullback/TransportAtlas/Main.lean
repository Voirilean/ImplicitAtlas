import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportAtlas.Basic

/-!
Transport of stratified implicit atlases: the public definitions `transportAtlas`,
`transportSpace`, the restriction property, and the identity and composition laws.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback

theorem nc_ext {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [DecidableEq ι] {d : ℤ} {σ : VA.Stratification X S} {A : GA.Atlas X ι d}
    {u : ∀ I, A.charts.space I → S} {O : VA.StratumOrientationData S σ.dim}
    {N N' : VA.NormalOrientationCompatibility σ A u O}
    (h1 : N.regOrient = N'.regOrient) (h2 : N.stratumOrient = N'.stratumOrient)
    (h3 : HEq N.boundaryIso N'.boundaryIso) (h4 : HEq N.footRegIso N'.footRegIso)
    (h5 : HEq N.footStratumIso N'.footStratumIso) (h6 : HEq N.normalIso N'.normalIso) :
    N = N' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := N
  obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _, _⟩ := N'
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  obtain rfl := eq_of_heq h5
  obtain rfl := eq_of_heq h6
  rfl

theorem satlas_congr {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] {d : ℤ} (SB : VA.StratifiedAtlas X S ι d)
    (N : VA.NormalOrientationCompatibility SB.baseStrata SB.atlas SB.chartLevel SB.orientData)
    (h : SB.normalCompat = N) : SB = { SB with normalCompat := N } := by
  subst h; rfl

namespace TransportData

variable {X' S' ι : Type} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  [PartialOrder S'] [Fintype S'] [DecidableEq ι] {d : ℤ}

theorem ext' {SA : VA.StratifiedAtlas X' S' ι d} {X S κ : Type} [TopologicalSpace X]
    [PartialOrder S] [DecidableEq κ] (D D' : TransportData SA X S κ) (hg : D.g = D'.g)
    (hφ : D.φ = D'.φ) (hr : D.r = D'.r) (hJ : D.J = D'.J) : D = D' := by
  obtain ⟨g, φ, r, ri, rs, J, hJ1, E, EH, b, hb, str, sh⟩ := D
  obtain ⟨g', φ', r', ri', rs', J', hJ1', E', EH', b', hb', str', sh'⟩ := D'
  dsimp only at hg hφ hr hJ
  subst hg hφ hr hJ
  have h1 : E = E' := funext fun I => MulEquiv.ext fun x => funext fun c => by
    obtain ⟨a, ha, hac⟩ : ∃ a ∈ I, r a = c.1 :=
      Finset.mem_image.1 ((Finset.ext_iff.1 (hJ1 I) c.1).1 c.2)
    exact eq_of_heq ((EH I x ⟨a, ha⟩ c hac).trans (EH' I x ⟨a, ha⟩ c hac).symm)
  have h2 : b = b' := Homeomorph.ext fun x => eq_of_heq ((hb x).trans (hb' x).symm)
  have h3 : str = str' := funext fun I => funext fun s => eq_of_heq ((sh I s).trans (sh' I s).symm)
  subst h1 h2 h3
  rfl

section Comp

variable {SA : VA.StratifiedAtlas X' S' ι d} {X S κ Y T μ : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S] [DecidableEq κ] [TopologicalSpace Y]
  [PartialOrder T] [DecidableEq μ]

/-- The composite of two transports. -/
def comp (D₁ : TransportData SA X S κ) (D₂ : TransportData D₁.stratified Y T μ) :
    TransportData SA Y T μ where
  g := D₂.g.trans D₁.g
  φ := D₂.φ.trans D₁.φ
  r := D₁.r ∘ D₂.r
  r_inj := D₁.r_inj.comp D₂.r_inj
  r_surj := D₁.r_surj.comp D₂.r_surj
  J I := D₁.J (D₂.J I)
  hJ I := by
    show D₁.J (D₂.J I) = I.image (D₁.r ∘ D₂.r)
    rw [D₁.hJ, D₂.hJ, Finset.image_image]
  E I := (D₂.E I).trans (D₁.E (D₂.J I))
  E_heq I x a c h :=
    (D₁.E_heq (D₂.J I) (D₂.E I x) ⟨D₂.r a.1, D₂.mem a.2⟩ c h).trans
      (D₂.E_heq I x a ⟨_, D₂.mem a.2⟩ rfl)
  b := D₂.b
  hb y := (D₂.hb y).trans (D₁.hb (D₂.g y))
  str I s := D₂.str I s
  str_heq I s := (D₂.str_heq I s).trans (D₁.str_heq (D₂.J I) (D₂.φ s))

variable [CompactSpace Y] [T2Space Y] [Fintype T]

theorem stratified_comp (D₁ : TransportData SA X S κ) (D₂ : TransportData D₁.stratified Y T μ) :
    D₂.stratified = (comp D₁ D₂).stratified := by
  have hiso : ∀ (I : Finset μ) (t : T) (y),
      (comp D₁ D₂).iso I t y =
        (D₂.iso I t y).trans (D₁.iso (D₂.J I) (D₂.φ t) (D₂.up I t y)) := fun I t y =>
    LinearEquiv.ext fun ω => eq_of_heq (((comp D₁ D₂).iso_heq I t y ω).trans
      (((D₁.iso_heq _ _ _ _).trans (D₂.iso_heq I t y ω)).symm))
  have hn : D₂.normal = (comp D₁ D₂).normal := by
    refine nc_ext rfl rfl (heq_of_eq ?_) HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · funext I s t hst hdim y
      dsimp only [TransportData.normal]
      rw [hiso, hiso]
      rfl
    · funext I I' s y x hf
      dsimp only [TransportData.normal]
      rw [hiso, hiso]
      rfl
    · funext I s y
      dsimp only [TransportData.normal]
      rw [hiso]
      refine LinearEquiv.ext fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
  refine (satlas_congr D₂.stratified (comp D₁ D₂).normal hn).trans ?_
  rfl

end Comp

/-- The identity transport. -/
def idData (SA : VA.StratifiedAtlas X' S' ι d) : TransportData SA X' S' ι where
  g := Homeomorph.refl X'
  φ := OrderIso.refl S'
  r := id
  r_inj := Function.injective_id
  r_surj := Function.surjective_id
  J I := I
  hJ I := Finset.image_id.symm
  E I := MulEquiv.refl _
  E_heq I x a c h := by
    have : a = c := Subtype.ext h
    subst this; exact HEq.rfl
  b := SA.atlas.base
  hb _ := HEq.rfl
  str I s := SA.normalCompat.stratumOrient I s
  str_heq _ _ := HEq.rfl

theorem stratified_id (SA : VA.StratifiedAtlas X' S' ι d) : (idData SA).stratified = SA := by
  have h1 : ∀ (I : Finset ι) (s : S') (y) (ω), (idData SA).iso I s y ω = ω :=
    fun I s y ω => eq_of_heq ((idData SA).iso_heq I s y ω)
  have h2 : ∀ (I : Finset ι) (s : S') (y) (z), ((idData SA).iso I s y).symm z = z := by
    intro I s y z
    apply ((idData SA).iso I s y).injective
    rw [LinearEquiv.apply_symm_apply, h1]
  have hn : (idData SA).normal = SA.normalCompat := by
    refine nc_ext rfl rfl (heq_of_eq ?_) HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · funext I s t hst hdim y
      refine LinearEquiv.ext fun ω => ?_
      show ((idData SA).iso I s y).symm (SA.normalCompat.boundaryIso I hst hdim y
        ((idData SA).iso I t _ ω)) = SA.normalCompat.boundaryIso I hst hdim y ω
      rw [h2, h1]
    · funext I I' s y x hf
      refine LinearEquiv.ext fun ω => ?_
      show ((idData SA).iso I' s y).symm (SA.normalCompat.footStratumIso I I' s y x hf
        ((idData SA).iso I s x ω)) = SA.normalCompat.footStratumIso I I' s y x hf ω
      rw [h2, h1]
    · funext I s y
      refine LinearEquiv.ext fun z => ?_
      show SA.normalCompat.normalIso I s y (TensorProduct.congr ((idData SA).iso I s y)
        (LinearEquiv.refl ℤ (SA.orientData.line s).carrier) z) =
        SA.normalCompat.normalIso I s y z
      refine congrArg _ ?_
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => rw [TensorProduct.congr_tmul, h1]; rfl
      | add a b ha hb => rw [map_add, ha, hb]
  refine (satlas_congr (idData SA).stratified SA.normalCompat hn).trans ?_
  rfl

end TransportData

/-! ### Transport along a bijection of index sets -/

section Mk

variable {X X' S S' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [PartialOrder S] [Fintype S]
  [PartialOrder S'] [Fintype S'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}

def gammaEquiv (L : GA.Labels.{0, 0} ι) (r : κ ≃ ι) (J : Finset κ → Finset ι)
    (hJ : ∀ I, J I = I.image r) (I : Finset κ) :
    GA.Gamma (relabel L r) I ≃* GA.Gamma L (J I) where
  toFun x c := castΓ L (r.apply_symm_apply c.1) (x ⟨r.symm c.1, by
    have h : c.1 ∈ I.image r := (Finset.ext_iff.1 (hJ I) c.1).1 c.2
    obtain ⟨a, ha, hac⟩ := Finset.mem_image.1 h
    rw [← hac, r.symm_apply_apply]; exact ha⟩)
  invFun y a := y ⟨r a.1, by rw [hJ]; exact Finset.mem_image_of_mem r a.2⟩
  left_inv x := funext fun a => eq_of_heq ((castΓ_heq _ _ _).trans
    (heq_app x (Subtype.ext (r.symm_apply_apply a.1))))
  right_inv y := funext fun c => eq_of_heq ((castΓ_heq _ _ _).trans
    (heq_app y (Subtype.ext (r.apply_symm_apply c.1))))
  map_mul' x x' := funext fun c => map_mul (castΓ L (r.apply_symm_apply c.1)) _ _

def mkData (SA : VA.StratifiedAtlas X' S' ι d) (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) : TransportData SA X S κ where
  g := g
  φ := φ
  r := r
  r_inj := r.injective
  r_surj := r.surjective
  J := J
  hJ := congrFun hJ
  E I := gammaEquiv SA.atlas.lab r J (congrFun hJ) I
  E_heq I x a c h := (castΓ_heq _ _ _).trans
    (heq_app x (Subtype.ext (show r.symm c.1 = a.1 by rw [← h, r.symm_apply_apply])))
  b := g.trans (SA.atlas.base.trans (spaceCongr SA.atlas.charts
    (show (∅ : Finset ι) = J ∅ by rw [hJ]; exact (Finset.image_empty _).symm)))
  hb x := spaceCongr_heq _ _ _
  str I s := castOS (tset_eq SA φ (J I) s) (SA.normalCompat.stratumOrient (J I) (φ s))
  str_heq _ _ := castOS_heq _ _

/-- Transport of a stratified atlas along `g`, `φ` and `r`. -/
def transportAtlas (SA : VA.StratifiedAtlas X' S' ι d') (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) (hd : d = d') :
    VA.StratifiedAtlas X S κ d := by
  subst hd
  exact (mkData SA g φ r J hJ).stratified

/-- The identification of the transported thickenings with the original ones. -/
def transportSpace (SA : VA.StratifiedAtlas X' S' ι d') (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) (hd : d = d') (I : Finset κ) :
    (transportAtlas SA g φ r J hJ hd).atlas.charts.space I ≃ₜ
      SA.atlas.charts.space (I.image r) := by
  subst hd
  exact spaceCongr SA.atlas.charts (congrFun hJ I)

end Mk

theorem tatlas_proved :
    (∀ {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {S S' ι κ : Type} [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
    [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
    (SA : VA.StratifiedAtlas X' S' ι d') (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) (hd : d = d'),
    (∀ I, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.charts.space I = SA.atlas.charts.space (J I)) ∧
    (∀ I (y : (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.charts.space I), HEq (ResolutionPullback.transportSpace SA g φ r J hJ hd I y) y) ∧
    IsRestriction (ResolutionPullback.transportAtlas SA g φ r J hJ hd).atlas.toPre SA.atlas.toPre r (fun x y => y = g x)
      (ResolutionPullback.transportSpace SA g φ r J hJ hd) ∧
    (∀ I y, SA.chartLevel _ (ResolutionPullback.transportSpace SA g φ r J hJ hd I y) = φ ((ResolutionPullback.transportAtlas SA g φ r J hJ hd).chartLevel I y)) ∧
    (∀ x, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.level x = φ.symm (SA.baseStrata.level (g x))) ∧
    (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.boundary = φ ⁻¹' SA.baseStrata.boundary ∧
    (∀ s, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).baseStrata.dim s = SA.baseStrata.dim (φ s)) ∧
    (∀ s, (ResolutionPullback.transportAtlas SA g φ r J hJ hd).orientData.line s = SA.orientData.line (φ s))) ∧
  (∀ {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
      [DecidableEq ι] {d : ℤ} (SA : VA.StratifiedAtlas X S ι d)
      (hJ : (fun I : Finset ι => I) = fun I => I.image (Equiv.refl ι)),
    ResolutionPullback.transportAtlas SA (Homeomorph.refl X) (OrderIso.refl S) (Equiv.refl ι)
      (fun I => I) hJ rfl = SA) ∧
  (∀ {X X' X'' S S' S'' ι κ μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S'] [PartialOrder S'']
      [Fintype S''] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {d d' d'' : ℤ}
      (SA : VA.StratifiedAtlas X'' S'' ι d'')
      (g₁ : X' ≃ₜ X'') (φ₁ : S' ≃o S'') (r₁ : κ ≃ ι) (J₁ : Finset κ → Finset ι)
      (h₁ : J₁ = fun I => I.image r₁) (e₁ : d' = d'')
      (g₂ : X ≃ₜ X') (φ₂ : S ≃o S') (r₂ : μ ≃ κ) (J₂ : Finset μ → Finset κ)
      (h₂ : J₂ = fun I => I.image r₂) (e₂ : d = d')
      (J₃ : Finset μ → Finset ι) (h₃ : J₃ = fun I => I.image (r₂.trans r₁)),
    ResolutionPullback.transportAtlas
        (ResolutionPullback.transportAtlas SA g₁ φ₁ r₁ J₁ h₁ e₁) g₂ φ₂ r₂ J₂ h₂ e₂ =
      ResolutionPullback.transportAtlas SA (g₂.trans g₁) (φ₂.trans φ₁) (r₂.trans r₁) J₃ h₃
        (e₂.trans e₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X X' _ _ _ _ _ _ S S' ι κ _ _ _ _ _ _ d d' SA g φ r J hJ hd
    subst hd
    refine ⟨fun I => rfl, fun I y => spaceCongr_heq _ _ _, ?_, fun I y => ?_, fun x => rfl, rfl,
      fun s => rfl, fun s => rfl⟩
    · refine ⟨r.injective, fun a => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ⟨g x, rfl⟩,
        fun y => ⟨g.symm y, (g.apply_symm_apply y).symm⟩, ?_⟩
      · intro I x x' hx y
        refine act_congr SA.atlas.charts (congrFun hJ I) _ x' (fun a b hab => ?_) y
        obtain ⟨k, hk, hkb⟩ := Finset.mem_image.1 b.2
        refine ((mkData SA g φ r J hJ).E_heq I x ⟨k, hk⟩ a (hkb.trans hab.symm)).trans ?_
        exact (hx ⟨k, hk⟩).symm.trans (heq_app x' (Subtype.ext hkb))
      · intro I a y
        exact coord_heq SA.atlas.charts (congrFun hJ I) (r a.1) _ _ y
      · intro I I' _ y
        exact foot_mem_congr SA.atlas.charts (congrFun hJ I) (congrFun hJ I')
          (spaceCongr_heq SA.atlas.charts (congrFun hJ I) y).symm
      · intro I y
        exact reg_mem_congr SA.atlas.charts (congrFun hJ I)
          (spaceCongr_heq SA.atlas.charts (congrFun hJ I) y).symm
      · intro I y
        exact bd_mem_congr SA.atlas.charts (congrFun hJ I)
          (spaceCongr_heq SA.atlas.charts (congrFun hJ I) y).symm
      · intro I I' y x
        refine ((mkData SA g φ r J hJ).graph_iff I I' y x).trans ?_
        exact graph_congr SA.atlas.charts SA.atlas.transitions (congrFun hJ I) (congrFun hJ I')
          (spaceCongr_heq SA.atlas.charts (congrFun hJ I') y).symm
          (spaceCongr_heq SA.atlas.charts (congrFun hJ I) x).symm
      · rintro x y rfl
        exact (spaceCongr_heq _ _ _).trans ((mkData SA g φ r J hJ).hb x)
    · show SA.chartLevel (I.image r) (spaceCongr SA.atlas.charts (congrFun hJ I) y) =
        φ (φ.symm (SA.chartLevel (J I) y))
      rw [φ.apply_symm_apply]
      exact level_congr SA.atlas.charts SA.chartLevel (congrFun hJ I).symm (spaceCongr_heq _ _ _)
  · intro X S ι _ _ _ _ _ _ d SA hJ
    show (mkData SA (Homeomorph.refl X) (OrderIso.refl S) (Equiv.refl ι) (fun I => I)
      hJ).stratified = SA
    rw [TransportData.ext' (mkData SA (Homeomorph.refl X) (OrderIso.refl S) (Equiv.refl ι)
      (fun I => I) hJ) (TransportData.idData SA) rfl rfl rfl rfl]
    exact TransportData.stratified_id SA
  · intro X X' X'' S S' S'' ι κ μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d d' d'' SA g₁ φ₁ r₁ J₁ h₁
      e₁ g₂ φ₂ r₂ J₂ h₂ e₂ J₃ h₃
    subst e₁ e₂
    show (mkData (mkData SA g₁ φ₁ r₁ J₁ h₁).stratified g₂ φ₂ r₂ J₂ h₂).stratified =
      (mkData SA (g₂.trans g₁) (φ₂.trans φ₁) (r₂.trans r₁) J₃ h₃).stratified
    have hD : TransportData.comp (mkData SA g₁ φ₁ r₁ J₁ h₁)
        (mkData (mkData SA g₁ φ₁ r₁ J₁ h₁).stratified g₂ φ₂ r₂ J₂ h₂) =
        mkData SA (g₂.trans g₁) (φ₂.trans φ₁) (r₂.trans r₁) J₃ h₃ := by
      refine TransportData.ext' _ _ rfl rfl rfl ?_
      funext I
      show J₁ (J₂ I) = J₃ I
      rw [h₃, h₁, h₂]
      show (I.image r₂).image r₁ = I.image (r₂.trans r₁)
      rw [Finset.image_image]
      rfl
    rw [TransportData.stratified_comp]
    simp only [hD]

end ImplicitAtlas.Full.FA.ResolutionPullback

end
