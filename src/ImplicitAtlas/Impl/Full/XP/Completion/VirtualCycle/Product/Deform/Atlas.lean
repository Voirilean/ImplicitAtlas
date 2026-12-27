/-
Pardon, *The implicit atlas theorem*, Definition 6.3.1: the product implicit atlas `A ⊔ B` on
`X × Y`, with index set `ι ⊕ κ` and dimension `d + e`.

The thickening of `K ⊆ ι ⊕ κ` is the product of the thickenings of `K.toLeft` and `K.toRight`, and
all chart data are the products of the data of the factors.  At points lying over the boundary of
both factors the local projection uses the homeomorphism `[0,∞)² ≃ [0,∞) × ℝ`,
`(a, b) ↦ (min a b, a - b)`.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Index bookkeeping -/

section Index

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

theorem toLeft_mono {K K' : Finset (ι ⊕ κ)} (h : K ⊆ K') : K.toLeft ⊆ K'.toLeft :=
  fun _ ha => Finset.mem_toLeft.2 (h (Finset.mem_toLeft.1 ha))

theorem toRight_mono {K K' : Finset (ι ⊕ κ)} (h : K ⊆ K') : K.toRight ⊆ K'.toRight :=
  fun _ hb => Finset.mem_toRight.2 (h (Finset.mem_toRight.1 hb))

theorem subset_of_sides {K K' : Finset (ι ⊕ κ)} (h₁ : K.toLeft ⊆ K'.toLeft)
    (h₂ : K.toRight ⊆ K'.toRight) : K ⊆ K' := by
  rintro (a | b) hx
  · exact Finset.mem_toLeft.1 (h₁ (Finset.mem_toLeft.2 hx))
  · exact Finset.mem_toRight.1 (h₂ (Finset.mem_toRight.2 hx))

theorem toLeft_productIndex (I : Finset ι) (J : Finset κ) : (productIndex I J).toLeft = I := by
  ext a
  simp [productIndex]

theorem toRight_productIndex (I : Finset ι) (J : Finset κ) : (productIndex I J).toRight = J := by
  ext b
  simp [productIndex]

theorem toLeft_empty' : (∅ : Finset (ι ⊕ κ)).toLeft = ∅ := by ext a; simp

theorem toRight_empty' : (∅ : Finset (ι ⊕ κ)).toRight = ∅ := by ext a; simp

theorem productIndex_sides (K : Finset (ι ⊕ κ)) : productIndex K.toLeft K.toRight = K := by
  ext (a | b)
  · simp [productIndex]
  · simp [productIndex]

end Index

/-! ### Transport of chart data along an equality of index sets -/

section Cast

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)

/-- The identification of the thickenings of two equal index sets. -/
def spaceCast {I I' : Finset ι} (h : I = I') : A.charts.space I ≃ₜ A.charts.space I' := by
  subst h; exact Homeomorph.refl _

theorem spaceCast_rfl {I : Finset ι} (z : A.charts.space I) : spaceCast A rfl z = z := rfl

theorem coord_spaceCast {I I' : Finset ι} (h : I = I') (z : A.charts.space I) (a : ι) (ha : a ∈ I)
    (ha' : a ∈ I') : A.charts.coord I' ⟨a, ha'⟩ (spaceCast A h z) = A.charts.coord I ⟨a, ha⟩ z := by
  subst h; rfl

theorem reg_spaceCast {I I' : Finset ι} (h : I = I') (z : A.charts.space I) :
    spaceCast A h z ∈ A.charts.reg I' ↔ z ∈ A.charts.reg I := by
  subst h; rfl

theorem bd_spaceCast {I I' : Finset ι} (h : I = I') (z : A.charts.space I) :
    spaceCast A h z ∈ A.charts.bd I' ↔ z ∈ A.charts.bd I := by
  subst h; rfl

theorem foot_spaceCast {I I' J J' : Finset ι} (h : I = I') (k : J = J') (y : A.charts.space J)
    (x : A.charts.space I) :
    GA.Foot A.transitions I' J' (spaceCast A k y) (spaceCast A h x) ↔
      GA.Foot A.transitions I J y x := by
  subst h; subst k; rfl

theorem act_spaceCast {I I' : Finset ι} (h : I = I') (g : GA.Gamma A.lab I) (g' : GA.Gamma A.lab I')
    (hg : ∀ (a : ι) (ha : a ∈ I) (ha' : a ∈ I'), g' ⟨a, ha'⟩ = g ⟨a, ha⟩) (z : A.charts.space I) :
    A.charts.act I' g' (spaceCast A h z) = spaceCast A h (A.charts.act I g z) := by
  subst h
  have : g' = g := funext fun a => hg a.1 a.2 a.2
  subst this; rfl

end Cast

/-! ### Obstruction spaces of the product labels -/

section Obstruction

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (L₁ : GA.Labels.{0,0} ι)
  (L₂ : GA.Labels.{0,0} κ)

/-- `E_K ≃ E_I × E_J` when `I`, `J` are the two sides of `K`. -/
def splitE (K : Finset (ι ⊕ κ)) (I : Finset ι) (J : Finset κ) (hI : ∀ a, a ∈ I ↔ Sum.inl a ∈ K)
    (hJ : ∀ b, b ∈ J ↔ Sum.inr b ∈ K) :
    GA.E (productLabels L₁ L₂) K ≃L[ℝ] GA.E L₁ I × GA.E L₂ J where
  toFun v := (fun a => v ⟨Sum.inl a.1, (hI _).1 a.2⟩, fun b => v ⟨Sum.inr b.1, (hJ _).1 b.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w c :=
    match c with
    | ⟨Sum.inl a, h⟩ => w.1 ⟨a, (hI a).2 h⟩
    | ⟨Sum.inr b, h⟩ => w.2 ⟨b, (hJ b).2 h⟩
  left_inv v := by
    funext ⟨c, hc⟩
    cases c <;> rfl
  right_inv w := Prod.ext rfl rfl
  continuous_toFun :=
    Continuous.prod_mk
      (continuous_pi fun a : I => continuous_apply (⟨Sum.inl a.1, (hI _).1 a.2⟩ : K))
      (continuous_pi fun b : J => continuous_apply (⟨Sum.inr b.1, (hJ _).1 b.2⟩ : K))
  continuous_invFun := by
    refine continuous_pi fun c => ?_
    rcases c with ⟨a | b, h⟩
    · exact (continuous_apply (⟨a, (hI a).2 h⟩ : I)).comp continuous_fst
    · exact (continuous_apply (⟨b, (hJ b).2 h⟩ : J)).comp continuous_snd

/-- `E_K ≃ E_{K.toLeft} × E_{K.toRight}`. -/
def sidesE (K : Finset (ι ⊕ κ)) :
    GA.E (productLabels L₁ L₂) K ≃L[ℝ] GA.E L₁ K.toLeft × GA.E L₂ K.toRight :=
  splitE L₁ L₂ K K.toLeft K.toRight (fun _ => Finset.mem_toLeft) (fun _ => Finset.mem_toRight)

theorem dimE_sides (K : Finset (ι ⊕ κ)) :
    GA.dimE (productLabels L₁ L₂) K = GA.dimE L₁ K.toLeft + GA.dimE L₂ K.toRight := by
  rw [← finrank_obstruction (productLabels L₁ L₂), ← finrank_obstruction L₁,
    ← finrank_obstruction L₂, ← Module.finrank_prod]
  exact (sidesE L₁ L₂ K).toLinearEquiv.finrank_eq

/-- The covering group of the left side. -/
def gammaL {K : Finset (ι ⊕ κ)} (g : GA.Gamma (productLabels L₁ L₂) K) : GA.Gamma L₁ K.toLeft :=
  fun a => g ⟨Sum.inl a.1, Finset.mem_toLeft.1 a.2⟩

/-- The covering group of the right side. -/
def gammaR {K : Finset (ι ⊕ κ)} (g : GA.Gamma (productLabels L₁ L₂) K) : GA.Gamma L₂ K.toRight :=
  fun b => g ⟨Sum.inr b.1, Finset.mem_toRight.1 b.2⟩

/-- Pairs of elements of the two sides. -/
def gammaPair {K : Finset (ι ⊕ κ)} (g₁ : GA.Gamma L₁ K.toLeft) (g₂ : GA.Gamma L₂ K.toRight) :
    GA.Gamma (productLabels L₁ L₂) K :=
  fun c =>
    match c with
    | ⟨Sum.inl a, h⟩ => g₁ ⟨a, Finset.mem_toLeft.2 h⟩
    | ⟨Sum.inr b, h⟩ => g₂ ⟨b, Finset.mem_toRight.2 h⟩

theorem gamma_ext_sides {K : Finset (ι ⊕ κ)} (g g' : GA.Gamma (productLabels L₁ L₂) K)
    (h₁ : gammaL L₁ L₂ g = gammaL L₁ L₂ g') (h₂ : gammaR L₁ L₂ g = gammaR L₁ L₂ g') : g = g' := by
  funext ⟨c, hc⟩
  cases c with
  | inl a => exact congrFun h₁ ⟨a, Finset.mem_toLeft.2 hc⟩
  | inr b => exact congrFun h₂ ⟨b, Finset.mem_toRight.2 hc⟩

theorem gammaL_one {K : Finset (ι ⊕ κ)} :
    gammaL L₁ L₂ (1 : GA.Gamma (productLabels L₁ L₂) K) = 1 := rfl

theorem gammaR_one {K : Finset (ι ⊕ κ)} :
    gammaR L₁ L₂ (1 : GA.Gamma (productLabels L₁ L₂) K) = 1 := rfl

theorem gammaL_mul {K : Finset (ι ⊕ κ)} (g h : GA.Gamma (productLabels L₁ L₂) K) :
    gammaL L₁ L₂ (g * h) = gammaL L₁ L₂ g * gammaL L₁ L₂ h := rfl

theorem gammaR_mul {K : Finset (ι ⊕ κ)} (g h : GA.Gamma (productLabels L₁ L₂) K) :
    gammaR L₁ L₂ (g * h) = gammaR L₁ L₂ g * gammaR L₁ L₂ h := rfl

theorem gammaL_res {I J : Finset (ι ⊕ κ)} (h : I ⊆ J) (g : GA.Gamma (productLabels L₁ L₂) J) :
    gammaL L₁ L₂ (GA.gammaRes (productLabels L₁ L₂) h g) =
      GA.gammaRes L₁ (toLeft_mono h) (gammaL L₁ L₂ g) := rfl

theorem gammaR_res {I J : Finset (ι ⊕ κ)} (h : I ⊆ J) (g : GA.Gamma (productLabels L₁ L₂) J) :
    gammaR L₁ L₂ (GA.gammaRes (productLabels L₁ L₂) h g) =
      GA.gammaRes L₂ (toRight_mono h) (gammaR L₁ L₂ g) := rfl

end Obstruction

/-! ### Local projections of a product -/

section Models

/-- The quadrant is a half-space. -/
def quadrant : (Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) ≃ₜ (Set.Ici (0 : ℝ) × ℝ) where
  toFun p := (⟨min p.1.1 p.2.1,
      Set.mem_Ici.2 (le_min (Set.mem_Ici.1 p.1.2) (Set.mem_Ici.1 p.2.2))⟩, p.1.1 - p.2.1)
  invFun q := (⟨q.1.1 + max q.2 0,
      Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 q.1.2) (le_max_right q.2 0))⟩,
    ⟨q.1.1 + max (-q.2) 0,
      Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 q.1.2) (le_max_right (-q.2) 0))⟩)
  left_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    rcases le_total a b with h | h
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show min a b + max (a - b) 0 = a
        rw [min_eq_left h, max_eq_right (by linarith), add_zero]
      · show min a b + max (-(a - b)) 0 = b
        rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show min a b + max (a - b) 0 = a
        rw [min_eq_right h, max_eq_left (by linarith)]; ring
      · show min a b + max (-(a - b)) 0 = b
        rw [min_eq_right h, max_eq_right (by linarith), add_zero]
  right_inv q := by
    obtain ⟨⟨m, hm⟩, t⟩ := q
    rcases le_total 0 t with h | h
    · refine Prod.ext (Subtype.ext ?_) ?_
      · show min (m + max t 0) (m + max (-t) 0) = m
        rw [max_eq_left h, max_eq_right (by linarith), add_zero, min_eq_right (by linarith)]
      · show (m + max t 0) - (m + max (-t) 0) = t
        rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · refine Prod.ext (Subtype.ext ?_) ?_
      · show min (m + max t 0) (m + max (-t) 0) = m
        rw [max_eq_right h, max_eq_left (by linarith), add_zero, min_eq_left (by linarith)]
      · show (m + max t 0) - (m + max (-t) 0) = t
        rw [max_eq_right h, max_eq_left (by linarith)]; ring
  continuous_toFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) ?_
    · exact (continuous_subtype_val.comp continuous_fst).min
        (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_subtype_val.comp continuous_fst).add
        (continuous_snd.max continuous_const)
    · exact (continuous_subtype_val.comp continuous_fst).add
        (continuous_snd.neg.max continuous_const)

theorem quadrant_fst_eq_zero (p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) :
    (quadrant p).1.1 = 0 ↔ p.1.1 = 0 ∨ p.2.1 = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  have e : (quadrant (⟨a, ha⟩, ⟨b, hb⟩)).1.1 = min a b := rfl
  rw [e]
  show min a b = 0 ↔ a = 0 ∨ b = 0
  have ha' : (0:ℝ) ≤ a := ha
  have hb' : (0:ℝ) ≤ b := hb
  constructor
  · intro h
    rcases le_total a b with hab | hab
    · exact Or.inl (by rwa [min_eq_left hab] at h)
    · exact Or.inr (by rwa [min_eq_right hab] at h)
  · rintro (rfl | rfl)
    · exact min_eq_left hb'
    · exact min_eq_right ha'

/-- Identification of finite dimensional real vector spaces of equal dimension. -/
def linHomeo (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₜ W :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph

def rnAdd (m n k : ℕ) (h : m + n = k) : VFC.Rn m × VFC.Rn n ≃ₜ VFC.Rn k :=
  linHomeo _ _ (by rw [Module.finrank_prod, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, h])

def rnAddOne (m n k : ℕ) (h : m + 1 + n = k) : VFC.Rn m × ℝ × VFC.Rn n ≃ₜ VFC.Rn k :=
  linHomeo _ _ (by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← h,
    add_assoc])

end Models

/-! ### The product atlas -/

section ProductAtlas

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)

/-- The chart data of `A ⊔ B`. -/
def prodCharts : GA.Charts (productLabels A.lab B.lab) where
  space K := A.charts.space K.toLeft × B.charts.space K.toRight
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act K g z := (A.charts.act K.toLeft (gammaL A.lab B.lab g) z.1,
    B.charts.act K.toRight (gammaR A.lab B.lab g) z.2)
  act_continuous K g := Continuous.prod_mk
    ((A.charts.act_continuous _ _).comp continuous_fst)
    ((B.charts.act_continuous _ _).comp continuous_snd)
  act_one K z := Prod.ext (A.charts.act_one _ _) (B.charts.act_one _ _)
  act_mul K g h z := Prod.ext (A.charts.act_mul _ _ _ _) (B.charts.act_mul _ _ _ _)
  coord K c z :=
    match c with
    | ⟨Sum.inl a, h⟩ => A.charts.coord K.toLeft ⟨a, Finset.mem_toLeft.2 h⟩ z.1
    | ⟨Sum.inr b, h⟩ => B.charts.coord K.toRight ⟨b, Finset.mem_toRight.2 h⟩ z.2
  continuous_coord K c := by
    rcases c with ⟨a | b, h⟩
    · exact (A.charts.continuous_coord _ _).comp continuous_fst
    · exact (B.charts.continuous_coord _ _).comp continuous_snd
  coord_act K c g z := by
    rcases c with ⟨a | b, h⟩
    · exact A.charts.coord_act _ _ _ _
    · exact B.charts.coord_act _ _ _ _
  foot K K' := A.charts.foot K.toLeft K'.toLeft ×ˢ B.charts.foot K.toRight K'.toRight
  foot_open K K' h := (A.charts.foot_open _ _ (toLeft_mono h)).prod
    (B.charts.foot_open _ _ (toRight_mono h))
  foot_act K K' h g z hz := ⟨A.charts.foot_act _ _ (toLeft_mono h) _ _ hz.1,
    B.charts.foot_act _ _ (toRight_mono h) _ _ hz.2⟩
  reg K := A.charts.reg K.toLeft ×ˢ B.charts.reg K.toRight
  reg_act K g z hz := ⟨A.charts.reg_act _ _ _ hz.1, B.charts.reg_act _ _ _ hz.2⟩
  bd K := {z | z.1 ∈ A.charts.bd K.toLeft ∨ z.2 ∈ B.charts.bd K.toRight}
  bd_closed K := ((A.charts.bd_closed _).preimage continuous_fst).union
    ((B.charts.bd_closed _).preimage continuous_snd)
  bd_act K g z hz := hz.imp (A.charts.bd_act _ _ _) (B.charts.bd_act _ _ _)

theorem mem_extraZero_prod {I J : Finset (ι ⊕ κ)}
    (y : A.charts.space J.toLeft × B.charts.space J.toRight) :
    y ∈ GA.extraZero (prodCharts A B) I J ↔
      y.1 ∈ GA.extraZero A.charts I.toLeft J.toLeft ∧
        y.2 ∈ GA.extraZero B.charts I.toRight J.toRight := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact h ⟨Sum.inl a.1, Finset.mem_toLeft.1 a.2⟩ (fun hI => ha (Finset.mem_toLeft.2 hI))
    · exact h ⟨Sum.inr b.1, Finset.mem_toRight.1 b.2⟩ (fun hI => hb (Finset.mem_toRight.2 hI))
  · rintro ⟨h₁, h₂⟩ ⟨c, hc⟩ hcI
    cases c with
    | inl a => exact h₁ ⟨a, Finset.mem_toLeft.2 hc⟩ (fun hI => hcI (Finset.mem_toLeft.1 hI))
    | inr b => exact h₂ ⟨b, Finset.mem_toRight.2 hc⟩ (fun hI => hcI (Finset.mem_toRight.1 hI))

/-- The zero set of the added coordinates is the product of the zero sets. -/
def extraZeroProd (I J : Finset (ι ⊕ κ)) :
    ↥(GA.extraZero (prodCharts A B) I J) ≃ₜ
      ↥(GA.extraZero A.charts I.toLeft J.toLeft) × ↥(GA.extraZero B.charts I.toRight J.toRight) where
  toFun y := (⟨y.1.1, ((mem_extraZero_prod A B y.1).1 y.2).1⟩,
    ⟨y.1.2, ((mem_extraZero_prod A B y.1).1 y.2).2⟩)
  invFun w := ⟨(w.1.1, w.2.1), (mem_extraZero_prod A B _).2 ⟨w.1.2, w.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.prod_mk
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  continuous_invFun := Continuous.subtype_mk
    (Continuous.prod_mk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) _

/-- The target open set is the product of the target open sets. -/
def footProd (I J : Finset (ι ⊕ κ)) :
    ↥(A.charts.foot I.toLeft J.toLeft) × ↥(B.charts.foot I.toRight J.toRight) ≃ₜ
      ↥((prodCharts A B).foot I J) where
  toFun w := ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  invFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (Continuous.prod_mk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_invFun := Continuous.prod_mk
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)

/-- The footprint maps of `A ⊔ B`. -/
def prodPsi (I J : Finset (ι ⊕ κ)) (h : I ⊆ J) (y : ↥(GA.extraZero (prodCharts A B) I J)) :
    ↥((prodCharts A B).foot I J) :=
  footProd A B I J
    (A.transitions.psi I.toLeft J.toLeft (toLeft_mono h) (extraZeroProd A B I J y).1,
      B.transitions.psi I.toRight J.toRight (toRight_mono h) (extraZeroProd A B I J y).2)

def prodTransitions : GA.Footprints (prodCharts A B) where
  psi := prodPsi A B
  cont I J h := (footProd A B I J).continuous.comp
    (((A.transitions.cont _ _ _).prodMap (B.transitions.cont _ _ _)).comp
      (extraZeroProd A B I J).continuous)
  opn I J h := (footProd A B I J).isOpenMap.comp
    (((A.transitions.opn _ _ _).prodMap (B.transitions.opn _ _ _)).comp
      (extraZeroProd A B I J).isOpenMap)
  surj I J h := by
    refine (footProd A B I J).surjective.comp ?_
    refine Function.Surjective.comp (g := Prod.map
      (A.transitions.psi I.toLeft J.toLeft (toLeft_mono h))
      (B.transitions.psi I.toRight J.toRight (toRight_mono h))) ?_
      (extraZeroProd A B I J).surjective
    exact (A.transitions.surj _ _ _).prodMap (B.transitions.surj _ _ _)
  orbit I J h y z := by
    constructor
    · intro hyz
      have h' := (footProd A B I J).injective hyz
      have h₁ := (A.transitions.orbit _ _ _ _ _).1 (congrArg Prod.fst h')
      have h₂ := (B.transitions.orbit _ _ _ _ _).1 (congrArg Prod.snd h')
      obtain ⟨g₁, hg₁, hy₁⟩ := h₁
      obtain ⟨g₂, hg₂, hy₂⟩ := h₂
      refine ⟨gammaPair A.lab B.lab g₁ g₂, ?_, ?_⟩
      · exact gamma_ext_sides A.lab B.lab _ _ hg₁ hg₂
      · exact Prod.ext hy₁ hy₂
    · rintro ⟨g, hg, hyz⟩
      refine congrArg (footProd A B I J) (Prod.ext ?_ ?_)
      · exact (A.transitions.orbit _ _ _ _ _).2 ⟨gammaL A.lab B.lab g,
          congrArg (gammaL A.lab B.lab) hg, congrArg Prod.fst hyz⟩
      · exact (B.transitions.orbit _ _ _ _ _).2 ⟨gammaR A.lab B.lab g,
          congrArg (gammaR A.lab B.lab) hg, congrArg Prod.snd hyz⟩
  equivariant I J h g y := by
    refine Prod.ext ?_ ?_
    · exact A.transitions.equivariant _ _ (toLeft_mono h) (gammaL A.lab B.lab g)
        (extraZeroProd A B I J y).1
    · exact B.transitions.equivariant _ _ (toRight_mono h) (gammaR A.lab B.lab g)
        (extraZeroProd A B I J y).2

/-- The footprint graph of `A ⊔ B` is the product of the footprint graphs. -/
theorem foot_prod (I J : Finset (ι ⊕ κ)) (y : A.charts.space J.toLeft × B.charts.space J.toRight)
    (x : A.charts.space I.toLeft × B.charts.space I.toRight) :
    GA.Foot (prodTransitions A B) I J y x ↔
      GA.Foot A.transitions I.toLeft J.toLeft y.1 x.1 ∧
        GA.Foot B.transitions I.toRight J.toRight y.2 x.2 := by
  constructor
  · rintro ⟨h, z, hx⟩
    have z' := (mem_extraZero_prod A B y).1 z
    exact ⟨⟨toLeft_mono h, z'.1, congrArg Prod.fst hx⟩,
      ⟨toRight_mono h, z'.2, congrArg Prod.snd hx⟩⟩
  · rintro ⟨⟨h₁, z₁, e₁⟩, ⟨h₂, z₂, e₂⟩⟩
    exact ⟨subset_of_sides h₁ h₂, (mem_extraZero_prod A B y).2 ⟨z₁, z₂⟩, Prod.ext e₁ e₂⟩

theorem prod_compatible : GA.Compatible (prodTransitions A B) := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := A.compatible
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := B.compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    refine (foot_prod A B I I y x).trans ?_
    rw [a₁, b₁]
    exact Prod.ext_iff.symm
  · intro I J K hIJ hJK z x
    refine (foot_prod A B I K z x).trans ?_
    rw [a₂ _ _ _ (toLeft_mono hIJ) (toLeft_mono hJK),
      b₂ _ _ _ (toRight_mono hIJ) (toRight_mono hJK)]
    constructor
    · rintro ⟨⟨y₁, h₁, h₁'⟩, ⟨y₂, h₂, h₂'⟩⟩
      exact ⟨(y₁, y₂), (foot_prod A B J K z (y₁, y₂)).2 ⟨h₁, h₂⟩,
        (foot_prod A B I J (y₁, y₂) x).2 ⟨h₁', h₂'⟩⟩
    · rintro ⟨y, hy, hy'⟩
      have h := (foot_prod A B J K z y).1 hy
      have h' := (foot_prod A B I J y x).1 hy'
      exact ⟨⟨y.1, h.1, h'.1⟩, ⟨y.2, h.2, h'.2⟩⟩
  · intro I J h y x hf c
    have h' := (foot_prod A B I J y x).1 hf
    rcases c with ⟨a | b, hc⟩
    · exact a₃ _ _ (toLeft_mono h) _ _ h'.1 ⟨a, Finset.mem_toLeft.2 hc⟩
    · exact b₃ _ _ (toRight_mono h) _ _ h'.2 ⟨b, Finset.mem_toRight.2 hc⟩
  · intro I
    show A.charts.foot I.toLeft I.toLeft ×ˢ B.charts.foot I.toRight I.toRight = Set.univ
    rw [a₄, b₄, Set.univ_prod_univ]
  · intro I J K hIJ hIK
    show A.charts.foot I.toLeft J.toLeft ×ˢ B.charts.foot I.toRight J.toRight ∩
        A.charts.foot I.toLeft K.toLeft ×ˢ B.charts.foot I.toRight K.toRight =
      A.charts.foot I.toLeft (J ∪ K).toLeft ×ˢ B.charts.foot I.toRight (J ∪ K).toRight
    have el : (J ∪ K).toLeft = J.toLeft ∪ K.toLeft := by ext a; simp
    have er : (J ∪ K).toRight = J.toRight ∪ K.toRight := by ext a; simp
    rw [Set.prod_inter_prod, a₅ _ _ _ (toLeft_mono hIJ) (toLeft_mono hIK),
      b₅ _ _ _ (toRight_mono hIJ) (toRight_mono hIK), el, er]
  · intro I J K hJK y x hf
    have h' := (foot_prod A B I J y x).1 hf
    exact and_congr (a₆ _ _ _ (toLeft_mono hJK) _ _ h'.1) (b₆ _ _ _ (toRight_mono hJK) _ _ h'.2)
  · intro I J y x hf
    have h' := (foot_prod A B I J y x).1 hf
    exact or_congr (a₇ _ _ _ _ h'.1) (b₇ _ _ _ _ h'.2)

/-- The added coordinates of `A ⊔ B` are the added coordinates of the factors. -/
def addedSplit (I J : Finset (ι ⊕ κ)) :
    GA.E (productLabels A.lab B.lab) (J \ I) ≃L[ℝ]
      GA.E A.lab (J.toLeft \ I.toLeft) × GA.E B.lab (J.toRight \ I.toRight) :=
  splitE A.lab B.lab (J \ I) _ _ (fun a => by simp) (fun b => by simp)

theorem addedSplit_added (I J : Finset (ι ⊕ κ))
    (z : A.charts.space J.toLeft × B.charts.space J.toRight) :
    addedSplit A B I J (GA.added (prodCharts A B) I J z) =
      (GA.added A.charts I.toLeft J.toLeft z.1, GA.added B.charts I.toRight J.toRight z.2) := rfl

theorem prod_localProjection (I J : Finset (ι ⊕ κ))
    (y : A.charts.space J.toLeft × B.charts.space J.toRight)
    (h₁ : GA.LocalProjection A.charts d I.toLeft J.toLeft y.1)
    (h₂ : GA.LocalProjection B.charts e I.toRight J.toRight y.2) :
    GA.LocalProjection (prodCharts A B) (d + e) I J y := by
  have hdim := dimE_sides A.lab B.lab I
  have hadd : ∀ z : A.charts.space J.toLeft × B.charts.space J.toRight,
      (addedSplit A B I J).symm (GA.added A.charts I.toLeft J.toLeft z.1,
        GA.added B.charts I.toRight J.toRight z.2) = GA.added (prodCharts A B) I J z := by
    intro z
    rw [← addedSplit_added A B I J z, ContinuousLinearEquiv.symm_apply_apply]
  set E₁ := GA.E A.lab (J.toLeft \ I.toLeft)
  set E₂ := GA.E B.lab (J.toRight \ I.toRight)
  set W := (addedSplit A B I J).symm.toHomeomorph with hW
  rcases h₁ with ⟨m₁, hm₁, f₁, hy₁, hf₁⟩ | ⟨m₁, hm₁, f₁, hy₁, hb₁, hf₁⟩ <;>
    rcases h₂ with ⟨m₂, hm₂, f₂, hy₂, hf₂⟩ | ⟨m₂, hm₂, f₂, hy₂, hb₂, hf₂⟩
  · refine Or.inl ⟨m₁ + m₂, by push_cast [hdim]; omega, ?_⟩
    refine ⟨(f₁.prod f₂).transHomeomorph
      ((Homeomorph.prodProdProdComm _ _ _ _).trans ((rnAdd m₁ m₂ _ rfl).prodCongr W)),
      ⟨hy₁, hy₂⟩, fun z hz => ⟨?_, ?_⟩⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · rintro (h | h)
      · exact (hf₁ z.1 hz.1).2 h
      · exact (hf₂ z.2 hz.2).2 h
  · refine Or.inr ⟨m₁ + m₂, by push_cast [hdim]; omega, ?_⟩
    let H : (VFC.Rn m₁ × E₁) × ((Set.Ici (0 : ℝ) × VFC.Rn m₂) × E₂) ≃ₜ
        (Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂)) × GA.E (productLabels A.lab B.lab) (J \ I) :=
      (Homeomorph.prodProdProdComm _ _ _ _).trans
        (Homeomorph.prodCongr
          (((Homeomorph.prodAssoc _ _ _).symm.trans
            ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
              (Homeomorph.prodAssoc _ _ _))).trans
            (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))) W)
    refine ⟨(f₁.prod f₂).transHomeomorph H, ⟨hy₁, hy₂⟩, Or.inr hb₂, fun z hz => ⟨?_, ?_⟩⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ A.charts.bd _ ∨ z.2 ∈ B.charts.bd _) ↔ (f₂ z.2).1.1.1 = 0
      rw [← (hf₂ z.2 hz.2).2]
      exact or_iff_right (hf₁ z.1 hz.1).2
  · refine Or.inr ⟨m₁ + m₂, by push_cast [hdim]; omega, ?_⟩
    let H : ((Set.Ici (0 : ℝ) × VFC.Rn m₁) × E₁) × (VFC.Rn m₂ × E₂) ≃ₜ
        (Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂)) × GA.E (productLabels A.lab B.lab) (J \ I) :=
      (Homeomorph.prodProdProdComm _ _ _ _).trans
        (Homeomorph.prodCongr
          ((Homeomorph.prodAssoc _ _ _).trans
            (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))) W)
    refine ⟨(f₁.prod f₂).transHomeomorph H, ⟨hy₁, hy₂⟩, Or.inl hb₁, fun z hz => ⟨?_, ?_⟩⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ A.charts.bd _ ∨ z.2 ∈ B.charts.bd _) ↔ (f₁ z.1).1.1.1 = 0
      rw [← (hf₁ z.1 hz.1).2]
      exact or_iff_left (hf₂ z.2 hz.2).2
  · refine Or.inr ⟨m₁ + 1 + m₂, by push_cast [hdim]; omega, ?_⟩
    let H : ((Set.Ici (0 : ℝ) × VFC.Rn m₁) × E₁) × ((Set.Ici (0 : ℝ) × VFC.Rn m₂) × E₂) ≃ₜ
        (Set.Ici (0 : ℝ) × VFC.Rn (m₁ + 1 + m₂)) × GA.E (productLabels A.lab B.lab) (J \ I) :=
      (Homeomorph.prodProdProdComm _ _ _ _).trans
        (Homeomorph.prodCongr
          ((Homeomorph.prodProdProdComm _ _ _ _).trans
            ((Homeomorph.prodCongr quadrant (Homeomorph.refl _)).trans
              ((Homeomorph.prodAssoc _ _ _).trans
                (Homeomorph.prodCongr (Homeomorph.refl _)
                  (((Homeomorph.prodAssoc ℝ (VFC.Rn m₁) (VFC.Rn m₂)).symm.trans
                    ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
                      (Homeomorph.prodAssoc _ _ _))).trans (rnAddOne m₁ m₂ _ rfl))))))
          W)
    refine ⟨(f₁.prod f₂).transHomeomorph H, ⟨hy₁, hy₂⟩, Or.inl hb₁, fun z hz => ⟨?_, ?_⟩⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ A.charts.bd _ ∨ z.2 ∈ B.charts.bd _) ↔
        (quadrant ((f₁ z.1).1.1, (f₂ z.2).1.1)).1.1 = 0
      rw [quadrant_fst_eq_zero, (hf₁ z.1 hz.1).2, (hf₂ z.2 hz.2).2]

/-- The base homeomorphism of `A ⊔ B`. -/
def prodBase : X × Y ≃ₜ (prodCharts A B).space ∅ :=
  (A.base.trans (spaceCast A (toLeft_empty' (ι := ι) (κ := κ)).symm)).prodCongr
    (B.base.trans (spaceCast B (toRight_empty' (ι := ι) (κ := κ)).symm))

/-- Pardon Def. 6.3.1: the product implicit atlas `A ⊔ B`. -/
def productAtlas : GA.Atlas (X × Y) (ι ⊕ κ) (d + e) where
  lab := productLabels A.lab B.lab
  charts := prodCharts A B
  transitions := prodTransitions A B
  base := prodBase A B
  compatible := prod_compatible A B
  reg_open K := (A.reg_open _).prod (B.reg_open _)
  lifts I J h y x hf hx := by
    have h' := (foot_prod A B I J y x).1 hf
    have a := A.lifts _ _ (toLeft_mono h) _ _ h'.1 hx.1
    have b := B.lifts _ _ (toRight_mono h) _ _ h'.2 hx.2
    refine ⟨⟨a.1, b.1⟩, prod_localProjection A B I J y a.2.1 b.2.1, fun g hg hgy => ?_⟩
    refine gamma_ext_sides A.lab B.lab _ _ ?_ ?_
    · exact a.2.2 (gammaL A.lab B.lab g) (congrArg (gammaL A.lab B.lab) hg)
        (congrArg Prod.fst hgy)
    · exact b.2.2 (gammaR A.lab B.lab g) (congrArg (gammaR A.lab B.lab) hg)
        (congrArg Prod.snd hgy)
  covering x := by
    obtain ⟨I₁, y₁, hy₁, hf₁⟩ := A.covering x.1
    obtain ⟨I₂, y₂, hy₂, hf₂⟩ := B.covering x.2
    have el := (toLeft_productIndex I₁ I₂).symm
    have er := (toRight_productIndex I₁ I₂).symm
    refine ⟨productIndex I₁ I₂, (spaceCast A el y₁, spaceCast B er y₂), ⟨?_, ?_⟩, ?_⟩
    · exact (reg_spaceCast A el y₁).2 hy₁
    · exact (reg_spaceCast B er y₂).2 hy₂
    · refine (foot_prod A B ∅ (productIndex I₁ I₂) _ _).2 ⟨?_, ?_⟩
      · exact (foot_spaceCast A (toLeft_empty' (ι := ι) (κ := κ)).symm el y₁
          (A.base x.1)).2 hf₁
      · exact (foot_spaceCast B (toRight_empty' (ι := ι) (κ := κ)).symm er y₂
          (B.base x.2)).2 hf₂

theorem productAtlas_lab : (productAtlas A B).lab = productLabels A.lab B.lab := rfl

theorem productAtlas_boundary :
    (productAtlas A B).boundary = productBoundary A.boundary B.boundary := by
  ext p
  show (spaceCast A (toLeft_empty' (ι := ι) (κ := κ)).symm (A.base p.1) ∈ A.charts.bd _ ∨
      spaceCast B (toRight_empty' (ι := ι) (κ := κ)).symm (B.base p.2) ∈ B.charts.bd _) ↔ _
  rw [bd_spaceCast, bd_spaceCast]
  rfl

/-- The chart identification `(X × Y)_{I ⊔ J} ≃ X_I × Y_J`. -/
def prodChart (I : Finset ι) (J : Finset κ) :
    (productAtlas A B).charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J :=
  (spaceCast A (toLeft_productIndex I J)).prodCongr (spaceCast B (toRight_productIndex I J))

end ProductAtlas

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
end

