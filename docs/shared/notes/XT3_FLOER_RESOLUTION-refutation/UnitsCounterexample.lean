import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation

noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace CxRes
open ImplicitAtlas.Full ImplicitAtlas.Full.FA CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression (X hom_of_isEmpty fromEmpty
  tensor_empty trivialAction Γ₀)

/-! ### The base, the generators and the F-module -/

def P : Generators.{0, 0} X.toSemiBase where
  gen _ := Bool
  grade _ b := cond (b : Bool) 1 0
  action _ b := cond (b : Bool) 1 0

def tv (x : P.total) : Bool := x.2

instance (z : X.toSemiBase.cell 0) : Finite (P.gen z) := inferInstanceAs (Finite Bool)

theorem act_lt (a b : Bool) (h : (cond a (1:ℝ) 0) < cond b 1 0) : a = false ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢
  all_goals exact absurd h (by norm_num)

theorem bnd (a b : Bool) : (-1:ℝ) ≤ cond b 1 0 - cond a 1 0 := by
  cases a <;> cases b <;> norm_num

def Special (t : FlowTriple P) : Prop := t.n = 0 ∧ (t.p : Bool) = false ∧ (t.q : Bool) = true

def Sp (t : FlowTriple P) : TopCat.{0} := TopCat.of {x : PUnit.{1} // Special t}

theorem sp_empty (t : FlowTriple P) (h : ¬ Special t) : IsEmpty ↥(Sp t) :=
  ⟨fun x => h x.2⟩

def spPoint (t : FlowTriple P) (h : Special t) : ↥(Sp t) := ⟨PUnit.unit, h⟩

theorem not_both (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (X.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (hL : Special (t.left k q hl)) (hR : Special (t.right k q hr)) : False := by
  have e1 : ((t.left k q hl).q : Bool) = q := congrArg tv (t.left_q_total k q hl)
  have e2 : ((t.right k q hr).p : Bool) = q := congrArg tv (t.right_p_total k q hr)
  have e : (true : Bool) = false := ((hL.2.2.symm.trans e1).trans e2.symm).trans hR.2.1
  exact Bool.noConfusion e

theorem not_omit (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h : Special (t.omit k h0 hn)) : False := by
  have : t.n - 1 = 0 := h.1
  omega

theorem prodE (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (X.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    IsEmpty (Sp (t.left k q hl) ⊗ Sp (t.right k q hr) : TopCat) := by
  refine ⟨fun x => ?_⟩
  have y := TopCat.tensorHomeo _ _ x
  exact not_both t k q hl hr y.1.2 y.2.2

theorem prodE' {T A B : FlowTriple P} (d : ProdDatum T A B) : IsEmpty (Sp A ⊗ Sp B : TopCat) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact prodE T k q hl hr

theorem faceE {T Y : FlowTriple P} (d : FaceDatum T Y) : IsEmpty ↥(Sp Y) := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact sp_empty _ (not_omit T k h0 hn)

theorem tensor_empty' (A B : TopCat.{0}) (h : IsEmpty B) : IsEmpty (A ⊗ B : TopCat) :=
  ⟨fun x => h.false (TopCat.tensorHomeo A B x).2⟩

def W : FModule TopCat.{0} P where
  obj t := Sp t
  prod t k q hl hr := fromEmpty _ _ (prodE t k q hl hr)
  face t k h0 hn := fromEmpty _ _ (sp_empty _ (not_omit t k h0 hn))
  assoc d1 d2 d3 d4 := hom_of_isEmpty (tensor_empty _ _ (prodE' d1)) _ _
  face_face a b c d _ _ _ := hom_of_isEmpty (faceE c) _ _
  prod_face_left d e d' e' _ _ := hom_of_isEmpty (tensor_empty _ _ (faceE e)) _ _
  prod_face_right d e d' e' _ _ := hom_of_isEmpty (tensor_empty' _ _ (faceE e)) _ _

instance (t : FlowTriple P) : Subsingleton ↥(W.obj t) :=
  inferInstanceAs (Subsingleton {x : PUnit.{1} // Special t})
instance (t : FlowTriple P) : DiscreteTopology ↥(W.obj t) :=
  inferInstanceAs (DiscreteTopology {x : PUnit.{1} // Special t})
instance (t : FlowTriple P) : CompactSpace ↥(W.obj t) :=
  inferInstanceAs (CompactSpace {x : PUnit.{1} // Special t})
instance (t : FlowTriple P) : T2Space ↥(W.obj t) :=
  inferInstanceAs (T2Space {x : PUnit.{1} // Special t})

theorem supp_iff (t : FlowTriple P) : W.Supp t ↔ Special t := by
  constructor
  · refine FModule.Supp.minimal W Special ?_ ?_ ?_ t
    · intro t h
      by_contra hc
      exact h ((TopCat.isInitialObj_iff _).mpr (sp_empty t hc))
    · intro t k q hl hr a b
      exact (not_both t k q hl hr a b).elim
    · intro t k h0 hn h
      exact (not_omit t k h0 hn h).elim
  · intro h
    refine FModule.Supp.nonzero t (fun hi => ?_)
    exact ((TopCat.isInitialObj_iff _).mp hi).false (spPoint t h)

theorem factors_eq_top {t : FlowTriple P} (ht : Special t) (u : FlowFactors t) :
    u = FlowFactors.top t := by
  apply (FlowFactors.codim_eq_zero_iff u).mp
  have hn : t.n = 0 := ht.1
  have hell : u.ell = 0 := by
    have := Fintype.card_le_of_injective u.j u.j_mono.injective
    simp at this
    omega
  have hm : u.m ≤ 1 := by
    by_contra hc
    let lab : Fin (u.m + 1) → Bool := fun i => u.label i
    have adm : ∀ i : Fin u.m, lab i.castSucc = false ∧ lab i.succ = true := by
      intro i
      rcases u.admissible i with h | h
      · have h1 := (u.a i.castSucc).isLt
        have h2 := (u.a i.succ).isLt
        have h3 := Fin.lt_def.1 h
        omega
      · exact act_lt _ _ h
    have a0 := (adm ⟨0, by omega⟩).2
    have a1 := (adm ⟨1, by omega⟩).1
    have e : (⟨0, by omega⟩ : Fin u.m).succ = (⟨1, by omega⟩ : Fin u.m).castSucc := Fin.ext rfl
    rw [e] at a0
    rw [a0] at a1
    exact Bool.noConfusion a1
  unfold FlowFactors.codim
  omega

instance (t : FlowTriple P) : Subsingleton (W.Strata t) := by
  refine ⟨fun a b => ?_⟩
  have ht : Special t := (supp_iff t).mp ((FModule.Strata.nonempty_iff W t).mp ⟨a⟩)
  exact Subtype.ext ((factors_eq_top ht a.1).trans (factors_eq_top ht b.1).symm)

def strat (t : FlowTriple P) : VA.Stratification ↥(W.obj t) (W.Strata t) where
  level x := FModule.Strata.top W t ((supp_iff t).mpr x.2)
  upper_open _ := isOpen_discrete _
  boundary := {s | 0 < s.codim}
  boundary_downward _ _ hle ht := lt_of_lt_of_le ht (FModule.Strata.codim_antitone hle)
  dim s := P.grade (X.toSemiBase.lastVertex t.σ) t.q - P.grade (X.toSemiBase.vertex t.σ) t.p
    + (t.n : ℤ) - 1 - (s.codim : ℤ)

/-! ### The flow category diagram -/

def D : FlowCategoryDiagram X.toSemiBase P where
  X := W
  compactSpace t := inferInstance
  t2Space t := inferInstance
  strataFinite t := Finite.of_subsingleton
  stratification := strat
  stratification_boundary _ := rfl
  stratification_dim _ _ := rfl
  stratumHomeo t s := by
    have hsupp : W.Supp t := (FModule.Strata.nonempty_iff W t).mp ⟨s⟩
    have hs : s = FModule.Strata.top W t hsupp := Subsingleton.elim _ _
    subst hs
    have : IsIso (W.compose (FlowFactors.top t)) := by
      rw [FModule.compose_top]
      infer_instance
    have huniv : VA.closedStratum (strat t) (FModule.Strata.top W t hsupp) = Set.univ :=
      Set.eq_univ_of_forall fun x => show (strat t).level x ≤ _ from le_of_eq (Subsingleton.elim _ _)
    exact ⟨(TopCat.homeoOfIso (asIso (W.compose (FlowFactors.top t)))).trans
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm)),
      fun x => Subsingleton.elim _ _⟩
  level_face t k h0 hn x := ((sp_empty _ (not_omit t k h0 hn)).false x).elim
  level_prod t k q hl hr x y := (not_both t k q hl hr x.2 y.2).elim
  finiteness n σ := ⟨fun p M => Set.toFinite _, -1, fun p q _ => bnd p q⟩

def EX : EquivariantFlowCategoryDiagram X.toSemiBase P PUnit where
  toFlowCategoryDiagram := D
  gen := trivialAction
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_face _ _ _ d _ := ⟨d, rfl, rfl⟩
  act_prod _ _ _ _ d _ _ := ⟨d, rfl, HEq.rfl, rfl⟩
  strataAct _ {_} s := s
  strataAct_one := by intros; rfl
  strataAct_mul := by intros; rfl
  strataAct_level := by intros; rfl
  strataAct_mono := by intro g t s s' h; exact h

/-! ### The one-point atlas, with an arbitrary covering group acting trivially -/

open ImplicitAtlas.Full.GA

section Point
variable (ι : Type) [DecidableEq ι] (G : Type) [Group G] [Fintype G]

def pLab : Labels.{0, 0} ι where
  Γ := fun _ => G
  E := fun _ => VFC.Rn 0
  ρ := fun _ => 1

def pChts : Charts.{0, 0, 0} (pLab ι G) where
  space := fun _ => PUnit
  act := fun _ _ => id
  act_continuous := fun _ _ => continuous_id
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  coord := fun _ _ _ => (0 : VFC.Rn 0)
  continuous_coord := fun _ _ => continuous_const
  coord_act := fun _ _ _ _ => Subsingleton.elim (α := VFC.Rn 0) _ _
  foot := fun _ _ => Set.univ
  foot_open := fun _ _ _ => isOpen_univ
  foot_act := fun _ _ _ _ _ _ => Set.mem_univ _
  reg := fun I => {_x | I.Nonempty}
  reg_act := fun _ _ _ h => h
  bd := fun _ => ∅
  bd_closed := fun _ => isClosed_empty
  bd_act := fun _ _ _ hx => hx

instance (I : Finset ι) : Subsingleton ((pChts ι G).space I) :=
  inferInstanceAs (Subsingleton PUnit)
instance (I : Finset ι) : DiscreteTopology ((pChts ι G).space I) :=
  inferInstanceAs (DiscreteTopology PUnit)

def pTrs : Footprints (pChts ι G) where
  psi := fun _ _ _ _ => ⟨PUnit.unit, Set.mem_univ _⟩
  cont := fun _ _ _ => continuous_const
  opn := fun I J _ U _ => isOpen_discrete _
  surj := fun I J _ x => ⟨⟨PUnit.unit, fun _ _ => rfl⟩,
    Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
  orbit := fun I J h y z => ⟨fun _ => ⟨1, by simp [gammaOne], Subsingleton.elim (α := PUnit) _ _⟩,
    fun _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
  equivariant := fun _ _ _ _ _ => Subsingleton.elim (α := PUnit) _ _

theorem pFoot {I J : Finset ι} (h : I ⊆ J) (y : (pChts ι G).space J)
    (x : (pChts ι G).space I) : Foot (pTrs ι G) I J y x :=
  ⟨h, fun _ _ => rfl, Subsingleton.elim (α := PUnit) _ _⟩

theorem pFoot_iff {I J : Finset ι} (y : (pChts ι G).space J) (x : (pChts ι G).space I) :
    Foot (pTrs ι G) I J y x ↔ I ⊆ J :=
  ⟨fun h => h.choose, fun h => pFoot ι G h y x⟩

theorem pDim (I : Finset ι) : dimE (pLab ι G) I = 0 := by
  simp [dimE, Labels.dim, pLab, VFC.Rn]

def pModel (I J : Finset ι) : (pChts ι G).space J ≃ₜ (VFC.Rn 0 × E (pLab ι G) (J \ I)) where
  toFun := fun _ => (0, fun _ => (0 : VFC.Rn 0))
  invFun := fun _ => PUnit.unit
  left_inv := fun _ => Subsingleton.elim (α := PUnit) _ _
  right_inv := by
    intro x
    apply Prod.ext
    · exact Subsingleton.elim (α := VFC.Rn 0) _ _
    · funext a
      exact Subsingleton.elim (α := VFC.Rn 0) _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

variable [Subsingleton ι] [Nonempty ι] (B : Type) [TopologicalSpace B] [CompactSpace B]
  [T2Space B] [Subsingleton B] (b0 : B)

def pAtl (d : ℤ) (hd : d = 0) : Atlas B ι d where
  lab := pLab ι G
  charts := pChts ι G
  transitions := pTrs ι G
  base :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => b0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim (α := PUnit) _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  compatible := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro I x y
      exact ⟨fun _ => Subsingleton.elim (α := PUnit) _ _,
        fun _ => pFoot ι G (Finset.Subset.refl I) y x⟩
    · intro I J K hij hjk z x
      exact ⟨fun _ => ⟨PUnit.unit, pFoot ι G hjk z _, pFoot ι G hij _ x⟩,
        fun _ => pFoot ι G (hij.trans hjk) z x⟩
    · intros
      rfl
    · intros
      rfl
    · intros
      exact Set.inter_self _
    · intros
      exact Iff.rfl
    · intros
      exact Iff.rfl
  reg_open := fun _ => isOpen_const
  lifts := by
    intro I J h y x _ hx
    have hI : I.Nonempty := hx
    refine ⟨hI.mono h, Or.inl ⟨0, by simp [pDim, hd], (pModel ι G I J).toPartialHomeomorph,
      Set.mem_univ _, fun z _ => ⟨?_, fun he => he⟩⟩, ?_⟩
    · funext a
      exact Subsingleton.elim (α := VFC.Rn 0) _ _
    · intro g hg _
      funext a
      obtain ⟨b, hb⟩ := hI
      have ha : a.1 ∈ I := by rwa [Subsingleton.elim a.1 b]
      exact congrFun hg ⟨a.1, ha⟩
  covering := fun _ => by
    obtain ⟨a⟩ := ‹Nonempty ι›
    exact ⟨{a}, PUnit.unit, Finset.singleton_nonempty a,
      pFoot ι G (Finset.empty_subset _) _ _⟩

end Point

/-! ### Zero-dimensional manifolds -/

theorem mfd0 {M : Type} [TopologicalSpace M] [Subsingleton M] (B : Set M) (hB : B = ∅) (k : ℤ)
    (hk : k = 0) : VA.IsTopologicalManifoldWithBoundary B k := by
  subst hB hk
  refine ⟨isClosed_empty, fun p => Or.inl ⟨fun h => h, 0, rfl, ?_⟩⟩
  let e : M ≃ₜ VFC.Rn 0 :=
    { toFun := fun _ => 0
      invFun := fun _ => p
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim (α := VFC.Rn 0) _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨e.toPartialHomeomorph, Set.mem_univ _, fun _ _ h => h⟩

/-! ### A constant orientation system on a point -/

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata (pbSystem pbFib SecAlong
  secAlong_smul secAlong_pb isSection_image)

def triv : Atlas PUnit Unit 0 := pAtl Unit Unit PUnit PUnit.unit 0 rfl

theorem triv_units : UnitsAt triv.lab ℤ := fun _ => by
  change IsUnit ((Fintype.card Unit : ℕ) : ℤ)
  simp

theorem triv_lo : LocallyOrientable triv := by
  intro I x _ g h f
  have hg : g = 1 := funext fun _ => Subsingleton.elim (α := Unit) _ _
  subst hg
  rw [obsLineAction_one, chartLineAction_one, Category.id_comp, Category.comp_id]

def O0 : OrientationSystem PUnit ℤ :=
  (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
    Unit PUnit 0 triv ℤ triv_units triv_lo).choose

theorem cast_choose {α β : Type} (K : Set α) (v : α → β) (M : β → Type) (f : ∀ y : K, M (v y.1))
    (hinj : Function.Injective v) (z : K) (h : ∃ y : K, v y.1 = v z.1) :
    (h.choose_spec ▸ f h.choose : M (v z.1)) = f z := by
  have e : h.choose = z := Subtype.ext (hinj h.choose_spec)
  generalize h.choose_spec = p
  revert p
  rw [e]
  intro p
  rfl

def oData {S : Type} [PartialOrder S] (dim : S → ℤ) (h0 : ∀ u, dim u = 0) :
    VA.StratumOrientationData S dim where
  line _ := { carrier := ℤ, parity := 0, rankOne := ⟨LinearEquiv.refl ℤ ℤ⟩ }
  coboundary _ _ _ _ := LinearEquiv.refl ℤ ℤ
  coboundary_odd s t _ h := by
    rw [h0, h0] at h
    omega

def toAdd {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ≃ₗ[R] N) : ↑M ≃+ ↑N :=
  e.toAddEquiv

section NormalCompat
variable {Y S : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [PartialOrder S]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas Y ι d) (σ : VA.Stratification Y S)
  (h0 : ∀ u, σ.dim u = 0) (u : ∀ I, A.charts.space I → S)

def regSys (I : Finset ι) : OrientationSystem (A.Regular I) ℤ :=
  pbSystem O0 (fun _ : A.Regular I => PUnit.unit) continuous_const

def regFib (I : Finset ι) (x : A.Regular I) :
    ↑((regSys A I).fiber x) ≃+ ↑(O0.fiber PUnit.unit) :=
  toAdd (pbFib O0 (fun _ : A.Regular I => PUnit.unit) continuous_const x)

def strSys (I : Finset ι) (s : S) :
    OrientationSystem ↥(VA.regClosedStratum A u I s) ℤ :=
  pbSystem (regSys A I) Subtype.val continuous_subtype_val

def strFib (I : Finset ι) (s : S) (y : ↥(VA.regClosedStratum A u I s)) :
    ↑((strSys A u I s).fiber y) ≃+ ↑((regSys A I).fiber y.val) :=
  toAdd (pbFib (regSys A I) Subtype.val continuous_subtype_val y)

def ncompat : VA.NormalOrientationCompatibility σ A u (oData σ.dim h0) where
  regOrient I := regSys A I
  stratumOrient I s := strSys A u I s
  boundaryIso _ _ _ _ h _ := by
    rw [h0, h0] at h
    exact absurd h (by omega)
  footRegIso I J y x _ := ((regFib A I x).trans (regFib A J y).symm).toIntLinearEquiv
  footStratumIso I J s y x _ :=
    ((strFib A u I s x).trans (((regFib A I x.val).trans (regFib A J y.val).symm).trans
      (strFib A u J s y).symm)).toIntLinearEquiv
  normalIso I s y := ((TensorProduct.rid ℤ _).toAddEquiv.trans (strFib A u I s y)).toIntLinearEquiv
  normalIso_sections I s K sec v hsec := by
    have h1 : SecAlong (strSys A u I s) id K sec := fun z => by
      obtain ⟨V, hz, a, e⟩ := hsec z
      exact ⟨V, a, V.1, V.2, hz, fun z' hz' => ⟨hz', e z' hz'⟩⟩
    have h2 := (secAlong_pb (j := id) (K := K) Subtype.val continuous_subtype_val
      (regSys A I) continuous_id sec).mp h1
    have h3 := secAlong_smul (R := ℤ) (show ℤ from v) h2
    refine isSection_image Topology.IsInducing.subtypeVal h3 _ (fun z => ?_)
    refine (cast_choose K (fun y => y.val) (fun x => ↑((regSys A I).fiber x))
      (fun y => strFib A u I s y.val
        (TensorProduct.rid ℤ _ (TensorProduct.tmul ℤ (sec y) (show ℤ from v))))
      Subtype.val_injective z _).trans ?_
    rw [TensorProduct.rid_tmul, map_zsmul]
    exact (int_smul_eq_zsmul _ _ _).symm
  foot_compat I J s y x hf ω v := by
    change strFib A u J s y (TensorProduct.rid ℤ _ (TensorProduct.tmul ℤ
        ((strFib A u J s y).symm ((regFib A J y.val).symm (regFib A I x.val (strFib A u I s x ω))))
        (show ℤ from v))) =
      (regFib A J y.val).symm (regFib A I x.val
        (strFib A u I s x (TensorProduct.rid ℤ _ (TensorProduct.tmul ℤ ω (show ℤ from v)))))
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, AddEquiv.apply_symm_apply]
  diagram_611 _ _ _ _ h := by
    rw [h0, h0] at h
    exact absurd h (by omega)
  boundaryIso_anticomm _ _ _ _ _ _ _ _ _ h := by
    rw [h0, h0] at h
    exact absurd h (by omega)

end NormalCompat

/-! ### The corner atlas -/

theorem special_of_strata {t : FlowTriple P} (s : D.X.Strata t) : Special t :=
  (supp_iff t).mp ((FModule.Strata.nonempty_iff W t).mp ⟨s⟩)

instance (t : FlowTriple P) : Subsingleton (D.X.Strata t) :=
  inferInstanceAs (Subsingleton (W.Strata t))

instance (t : FlowTriple P) (s : D.X.Strata t) : Subsingleton (CornerSpace D t s) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := ↥(W.obj t)) a.1 b.1)⟩

instance (t : FlowTriple P) (s : D.X.Strata t) : DiscreteTopology (CornerSpace D t s) :=
  Subsingleton.discreteTopology

def cpt (t : FlowTriple P) (s : D.X.Strata t) : CornerSpace D t s :=
  ⟨spPoint t (special_of_strata s),
    show (strat t).level _ ≤ s from le_of_eq (Subsingleton.elim (α := D.X.Strata t) _ _)⟩

theorem codim0 {t : FlowTriple P} (s : D.X.Strata t) : s.codim = 0 := by
  have hsupp : W.Supp t := (supp_iff t).mpr (special_of_strata s)
  exact (FModule.Strata.codim_eq_zero_iff W t hsupp s).mpr (Subsingleton.elim (α := D.X.Strata t) _ _)

theorem dim0 {t : FlowTriple P} (s : D.X.Strata t) : (D.stratification t).dim s = 0 := by
  have ht := special_of_strata s
  have e1 : P.grade (X.toSemiBase.lastVertex t.σ) t.q = 1 := by
    change cond (t.q : Bool) (1:ℤ) 0 = 1
    rw [ht.2.2]
    rfl
  have e2 : P.grade (X.toSemiBase.vertex t.σ) t.p = 0 := by
    change cond (t.p : Bool) (1:ℤ) 0 = 0
    rw [ht.2.1]
    rfl
  rw [D.stratification_dim, e1, e2, codim0 s, ht.1]
  rfl

theorem cdim (t : FlowTriple P) (s : D.X.Strata t) : cornerDim D t s = 0 := by
  have h := dim0 s
  rw [D.stratification_dim] at h
  unfold cornerDim FlowTriple.vdim
  exact h

abbrev Idx (t : FlowTriple P) (s : D.X.Strata t) : Type := cornerIndex D (fun _ => PUnit) t s

instance idx_sub (t : FlowTriple P) (s : D.X.Strata t) : Subsingleton (Idx t s) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x1, h1⟩, a1⟩ := a
  obtain ⟨⟨x2, h2⟩, a2⟩ := b
  have hx : x1 = x2 := by
    obtain ⟨u1, _, i1, e1⟩ := h1
    obtain ⟨u2, _, i2, e2⟩ := h2
    have hu : u1 = u2 := Subsingleton.elim (α := D.X.Strata t) _ _
    subst hu
    have hm : u1.1.m = 1 := by
      rw [factors_eq_top (special_of_strata (t := t) u1) u1.1]
      rfl
    have hi : i1 = i2 := by
      apply Fin.ext
      have := i1.isLt
      have := i2.isLt
      omega
    subst hi
    exact e1.symm.trans e2
  subst hx
  cases a1
  cases a2
  rfl

instance idx_ne (t : FlowTriple P) (s : D.X.Strata t) : Nonempty (Idx t s) := by
  have hsupp : W.Supp t := (supp_iff t).mpr (special_of_strata s)
  exact ⟨⟨⟨(FlowFactors.top t).slot ⟨0, Nat.one_pos⟩, FModule.Strata.top W t hsupp,
    le_of_eq (Subsingleton.elim (α := D.X.Strata t) _ _), ⟨0, Nat.one_pos⟩, rfl⟩, PUnit.unit⟩⟩

abbrev G2 : Type := Equiv.Perm Bool

def cAtlas (t : FlowTriple P) (s : D.X.Strata t) :
    Atlas (CornerSpace D t s) (Idx t s) (cornerDim D t s) :=
  pAtl (Idx t s) G2 (CornerSpace D t s) (cpt t s) (cornerDim D t s) (cdim t s)

theorem rdim0 (t : FlowTriple P) (s : D.X.Strata t) (u : CornerStrata D t s) :
    ((D.stratification t).restrictClosed s).dim u = 0 := dim0 u.1

def cSA (t : FlowTriple P) (s : D.X.Strata t) :
    VA.StratifiedAtlas (CornerSpace D t s) (CornerStrata D t s) (Idx t s) (cornerDim D t s) where
  atlas := cAtlas t s
  baseStrata := (D.stratification t).restrictClosed s
  chartLevel _ _ := ⟨s, le_rfl⟩
  chart_lsc _ _ := isOpen_const
  chart_bd I := by
    ext y
    exact ⟨fun h => absurd h (lt_irrefl s), fun h => h.elim⟩
  chart_inv _ _ _ := rfl
  agree := by
    refine ⟨?_, fun x => Subtype.ext (Subsingleton.elim (α := D.X.Strata t) _ _),
      fun _ _ _ _ _ => rfl⟩
    ext x
    refine ⟨fun h => absurd h ?_, fun h => h.elim⟩
    change ¬ (D.stratification t).level x.val < s
    rw [Subsingleton.elim (α := D.X.Strata t) ((D.stratification t).level x.val) s]
    exact lt_irrefl s
  stratified_lifts I J _ y x _ _ := by
    refine Or.inl ⟨0, by
      have h1 : dimE (cAtlas t s).lab I = 0 := pDim _ _ I
      have h2 := cdim t s
      omega,
      (pModel (Idx t s) G2 I J).toPartialHomeomorph, Set.mem_univ _, fun z _ => ⟨?_, fun h => h⟩,
      { level := fun _ => ⟨s, le_rfl⟩
        upper_open := fun _ => isOpen_const
        boundary := ((D.stratification t).restrictClosed s).boundary
        boundary_downward := ((D.stratification t).restrictClosed s).boundary_downward
        dim := fun u => ((D.stratification t).restrictClosed s).dim u
          + (dimE (cAtlas t s).lab I : ℤ) }, rfl, fun _ => rfl, ?_, fun _ _ => rfl⟩
    · funext a
      exact Subsingleton.elim (α := VFC.Rn 0) _ _
    · refine ⟨mfd0 _ ?_ _ rfl, fun u => mfd0 _ ?_ _ ?_⟩
      · ext z
        exact ⟨fun h => absurd h (lt_irrefl s), fun h => h.elim⟩
      · ext z
        refine ⟨fun h => ?_, fun h => h.elim⟩
        have hu : (⟨s, le_rfl⟩ : CornerStrata D t s) = u :=
          Subtype.ext (Subsingleton.elim (α := D.X.Strata t) _ _)
        exact (lt_irrefl u (hu ▸ h : u < u)).elim
      · change ((D.stratification t).restrictClosed s).dim u
          + (dimE (cAtlas t s).lab I : ℤ) = 0
        have h1 : dimE (cAtlas t s).lab I = 0 := pDim _ _ I
        have h2 := rdim0 t s u
        omega
  orientData := oData _ (rdim0 t s)
  normalCompat := ncompat _ _ (rdim0 t s) _

def cA : CornerAtlas D where
  index _ := PUnit
  atlas t s := cSA t s
  baseStrata_eq _ _ := rfl

/-! ### Identifications with subatlases -/

theorem face_absurd {T Y : FlowTriple P} (d : FaceDatum T Y) (s : D.X.Strata Y) : False := by
  have h := (special_of_strata s).1
  obtain ⟨k, h0, hn, rfl⟩ := d
  have h' : T.n - 1 = 0 := h
  omega

theorem prod_absurd {T A B : FlowTriple P} (d : ProdDatum T A B) (sA : D.X.Strata A)
    (sB : D.X.Strata B) : False := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact not_both T k q hl hr (special_of_strata sA) (special_of_strata sB)

theorem heq_of_sub {κ : Type} (sp : Finset κ → Type) [∀ I, Subsingleton (sp I)] {I J : Finset κ}
    (h : I = J) (x : sp I) (y : sp J) : HEq x y := by
  subst h
  exact heq_of_eq (Subsingleton.elim _ _)

theorem isRestr {G : Type} [Group G] [Fintype G] {X₀ Y₀ : Type} [TopologicalSpace X₀]
    [TopologicalSpace Y₀] {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (PP : PreAtlas X₀ (pLab ι G)) (Q : PreAtlas Y₀ (pLab κ G)) (f : ι → κ) (r : X₀ → Y₀ → Prop)
    (h : ∀ I : Finset ι, PP.charts.space I ≃ₜ Q.charts.space (I.image f))
    (hf : Function.Injective f) (hQ : ∀ I, Subsingleton (Q.charts.space I))
    (hPfoot : ∀ I J y, y ∈ PP.charts.foot I J) (hQfoot : ∀ I J y, y ∈ Q.charts.foot I J)
    (hPreg : ∀ I y, y ∈ PP.charts.reg I ↔ I.Nonempty)
    (hQreg : ∀ I y, y ∈ Q.charts.reg I ↔ I.Nonempty)
    (hPbd : ∀ I y, y ∉ PP.charts.bd I) (hQbd : ∀ I y, y ∉ Q.charts.bd I)
    (hPF : ∀ I J y x, Foot PP.transitions I J y x ↔ I ⊆ J)
    (hQF : ∀ I J y x, Foot Q.transitions I J y x ↔ I ⊆ J)
    (r1 : ∀ x, ∃ y, r x y) (r2 : ∀ y, ∃ x, r x y) : IsRestriction PP Q f r h := by
  refine ⟨hf, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, r1, r2, ?_⟩
  · intro I g g' _ y
    haveI := hQ (I.image f)
    exact Subsingleton.elim _ _
  · intro I a y
    exact heq_of_eq (Subsingleton.elim (α := VFC.Rn 0) _ _)
  · intro I J _ y
    exact iff_of_true (hPfoot _ _ _) (hQfoot _ _ _)
  · intro I y
    rw [hPreg, hQreg, Finset.image_nonempty]
  · intro I y
    exact iff_of_false (hPbd _ _) (hQbd _ _)
  · intro I J y x
    rw [hPF, hQF, Finset.image_subset_image_iff hf]
  · intro x y _
    haveI := hQ
    exact heq_of_sub (fun I => Q.charts.space I) (Finset.image_empty f) _ _

theorem cFoot_iff (t : FlowTriple P) (s : D.X.Strata t) (I J : Finset (Idx t s))
    (y : (cAtlas t s).charts.space J) (x : (cAtlas t s).charts.space I) :
    Foot (cAtlas t s).transitions I J y x ↔ I ⊆ J :=
  pFoot_iff _ _ y x

def cRestr (t : FlowTriple P) (s s' : D.X.Strata t) (h : s ≤ s') (I : Finset (Idx t s')) :
    {y : (cAtlas t s').charts.space I // (cSA t s').chartLevel I y ≤ ⟨s, h⟩} ≃ₜ
      (cAtlas t s).charts.space (I.image (restrIdx (fun _ => PUnit) h)) where
  toFun _ := PUnit.unit
  invFun _ := ⟨PUnit.unit, show s' ≤ s from le_of_eq (Subsingleton.elim (α := D.X.Strata t) _ _)⟩
  left_inv _ := Subtype.ext (Subsingleton.elim (α := PUnit) _ _)
  right_inv _ := Subsingleton.elim (α := PUnit) _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def cId : CornerIdentification cA where
  restr := cRestr
  face d s _ := (face_absurd d s).elim
  prod d sA sB _ _ := (prod_absurd d sA sB).elim
  restr_isRestriction t s s' h := by
    refine isRestr (G := G2) ((cSA t s').closedStratumPre ⟨s, h⟩) (cAtlas t s).toPre
      (restrIdx (fun _ => PUnit) h) (fun x y => y.1 = x.1.1) (cRestr t s s' h) ?_
      (fun I => inferInstanceAs (Subsingleton PUnit)) (fun _ _ _ => Set.mem_univ _)
      (fun _ _ _ => Set.mem_univ _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_
      (fun _ _ h => h) ?_ (fun _ _ _ _ => cFoot_iff t s _ _ _ _) ?_ ?_
    · intro a b _
      exact Subsingleton.elim (α := Idx t s') _ _
    · intro I y hb
      have hb' : (⟨s', le_rfl⟩ : CornerStrata D t s') < ⟨s, h⟩ := hb
      exact lt_irrefl _ (lt_of_lt_of_eq hb' (Subsingleton.elim _ _))
    · intro I J y x
      refine ⟨fun hf => hf.choose, fun hij => ⟨hij, fun a _ =>
        Subsingleton.elim (α := VFC.Rn 0) _ _, ?_⟩⟩
      exact Subtype.ext (Subsingleton.elim (α := PUnit) _ _)
    · intro x
      exact ⟨⟨x.1.1, le_of_eq (Subsingleton.elim (α := D.X.Strata t) _ _)⟩, rfl⟩
    · intro y
      refine ⟨⟨⟨y.1, le_of_eq (Subsingleton.elim (α := D.X.Strata t) _ _)⟩, ?_⟩, rfl⟩
      exact le_of_eq (Subtype.ext (Subsingleton.elim (α := D.X.Strata t) _ _))
  restr_level t s s' h I y := Subsingleton.elim (α := D.X.Strata t) _ _
  face_isRestriction d s := (face_absurd d s).elim
  face_level d s _ _ := (face_absurd d s).elim
  prod_isRestrictionOfProd d sA sB := (prod_absurd d sA sB).elim
  prod_level d sA sB _ _ _ := (prod_absurd d sA sB).elim
  restr_trans _ _ _ _ _ _ _ _ _ _ _ := HEq.rfl
  face_restr d s _ _ _ _ _ _ := (face_absurd d s).elim
  prod_restr d sA _ sB _ _ _ _ _ _ _ _ _ := (prod_absurd d sA sB).elim
  face_face _ _ c _ _ _ _ s _ _ := (face_absurd c s).elim
  prod_face_left _ e _ _ _ _ sA _ _ _ _ := (face_absurd e sA).elim
  prod_face_right _ e _ _ _ _ _ sB _ _ _ := (face_absurd e sB).elim
  prod_assoc d₁ _ _ _ sA sB _ _ _ _ _ _ _ := (prod_absurd d₁ sA sB).elim

/-! ### The equivariant corner atlas -/

theorem transl_slot {t : FlowTriple P} (x : CornerSlot t) :
    IsTranslateSlot EX.gen PUnit.unit x x :=
  ⟨rfl, fun k l h => by rw [Fin.ext h], rfl, rfl⟩

def EA : EquivariantCornerAtlas EX where
  toCornerAtlas := cA
  identification := cId
  barAct _ _ a := a
  barAct_one _ _ := HEq.rfl
  barAct_mul _ _ _ _ := HEq.rfl
  strataAct_translate g t s := by
    refine ⟨rfl, rfl, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    exact transl_slot _
  lift _ _ _ a := a
  lift_spec _ _ _ _ := ⟨transl_slot _, HEq.rfl⟩
  chartAct _ _ _ _ := Homeomorph.refl PUnit
  chartAct_isRestriction g t s := by
    exact isRestr (G := G2) (cAtlas t s).toPre (cAtlas t s).toPre (fun a => a)
      (fun x y => y.1 = x.1) (fun _ => Homeomorph.refl PUnit) (fun _ _ h => h)
      (fun I => inferInstanceAs (Subsingleton PUnit)) (fun _ _ _ => Set.mem_univ _)
      (fun _ _ _ => Set.mem_univ _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ => cFoot_iff t s _ _ _ _)
      (fun _ _ _ _ => cFoot_iff t s _ _ _ _) (fun x => ⟨x, rfl⟩) (fun y => ⟨y, rfl⟩)
  chartAct_level _ t _ _ _ := Subsingleton.elim (α := D.X.Strata t) _ _
  chartAct_one _ _ _ _ := HEq.rfl
  chartAct_mul _ _ _ _ _ _ := HEq.rfl
  chartAct_restr _ _ _ _ _ _ _ _ _ := HEq.rfl
  chartAct_face _ _ _ d _ _ s _ _ := (face_absurd d s).elim
  chartAct_prod _ _ _ _ d _ _ _ sA sB _ _ _ := (prod_absurd d sA sB).elim

/-! ### Orientation data: from the trivial group to any group acting trivially -/

open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence (chartTransportFixed)

section Change
variable (ι : Type) [DecidableEq ι] [Subsingleton ι] [Nonempty ι] (B : Type) [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [Subsingleton B] (b0 : B) (d : ℤ) (hd : d = 0)

abbrev At (G : Type) [Group G] [Fintype G] : Atlas B ι d := pAtl ι G B b0 d hd

variable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]

theorem hobs (I : Finset ι) (g : Gamma (At ι B b0 d hd G).lab I) :
    (obsLineAction (At ι B b0 d hd G).lab I g :
      ObsLine (At ι B b0 d hd G).lab I ℤ ⟶ _) = 𝟙 _ :=
  obsLineAction_one (L := (At ι B b0 d hd G).lab) (I := I)

theorem hcl (I : Finset ι) (y : (At ι B b0 d hd G).Regular I)
    (g : Gamma (At ι B b0 d hd G).lab I)
    (h : (At ι B b0 d hd G).charts.act I g y.val = y.val) :
    chartLineAction (R := ℤ) (At ι B b0 d hd G) I y g h = 𝟙 _ :=
  chartLineAction_one (A := At ι B b0 d hd G) (I := I) (x := y) rfl

theorem lo_any : LocallyOrientable (At ι B b0 d hd G) := by
  intro I x _ g h f
  rw [hobs, hcl, Category.id_comp, Category.comp_id]

theorem eq_transport (O : OrientationSystem B ℤ)
    (e : OrientationIdentification (At ι B b0 d hd G) ℤ O) :
    EquivariantIdentification (At ι B b0 d hd G) ℤ O e := by
  refine ⟨?_, ?_⟩
  · intro I x y p g p' v w
    rw [hobs, chartTransportFixed (At ι B b0 d hd G) ℤ I y g rfl, hcl]
    rfl
  · intro I x y p g h v w
    rw [hobs, hcl]
    rfl

theorem homTr {R : Type} [CommRing R] (I : Finset ι) (y : (At ι B b0 d hd G).Regular I)
    (g : Gamma (At ι B b0 d hd G).lab I)
    (f : ObsLine (At ι B b0 d hd G).lab I R →ₗ[R] chartLine (At ι B b0 d hd G) I y R) :
    homTransport (At ι B b0 d hd G) R I y g f = f := by
  unfold homTransport
  rw [chartTransportFixed (At ι B b0 d hd G) R I y g rfl,
    show chartLineAction (R := R) (At ι B b0 d hd G) I y g rfl = 𝟙 _ from
      chartLineAction_one (A := At ι B b0 d hd G) (I := I) (x := y) rfl,
    show obsLineAction (R := R) (At ι B b0 d hd G).lab I g⁻¹ = 𝟙 _ from
      obsLineAction_one (L := (At ι B b0 d hd G).lab) (I := I)]
  rfl

def convModel {I J : Finset ι} {y : (At ι B b0 d hd G).Regular I}
    {z : (At ι B b0 d hd G).Regular J} (c : NormalModel (At ι B b0 d hd H) I J y z) :
    NormalModel (At ι B b0 d hd G) I J y z :=
  ⟨c.projection, c.chart, c.atSource, c.atPoint, c.normal, c.slice, c.boundary⟩

theorem convLaws (u : NormalComparisonLaws (At ι B b0 d hd H) ℤ) :
    NormalComparisonLaws (At ι B b0 d hd G) ℤ where
  excision := u.excision
  leibniz := u.leibniz
  obs := u.obs
  interior I J h y z p c hy := u.interior I J h y z p (convModel ι B b0 d hd c) hy
  boundary I J h y z p c hy := u.boundary I J h y z p (convModel ι B b0 d hd c) hy
  extension_bijective I J h y z p c :=
    u.extension_bijective I J h y z p (convModel ι B b0 d hd c)

def convZero {I : Finset ι} (z : RegularZero (At ι B b0 d hd H) I) :
    RegularZero (At ι B b0 d hd G) I :=
  ⟨z.base, z.chart, z.foot⟩

theorem continuous_convZero (I : Finset ι) :
    Continuous (convZero ι B b0 d hd (G := G) (H := H) (I := I)) :=
  continuous_induced_rng.mpr (RegularZero.continuous_toProd (At ι B b0 d hd H) I)

def convCycle {I : Finset ι} {K : _}
    (c : ReliefCycle (At ι B b0 d hd H) I ℤ K) : ReliefCycle (At ι B b0 d hd G) I ℤ K :=
  ⟨c.bdChain, c.chain, c.bd_closed, c.boundary_eq⟩

theorem sheaf_conv (O : OrientationSystem B ℤ)
    (e : OrientationIdentification (At ι B b0 d hd H) ℤ O)
    (he : SheafIdentification (At ι B b0 d hd H) ℤ O e) :
    SheafIdentification (At ι B b0 d hd G) ℤ O (fun I x y p => e I x y p) := by
  intro I S hS
  let S' : Set (RegularZero (At ι B b0 d hd H) I) := convZero ι B b0 d hd ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (continuous_convZero ι B b0 d hd I)
  let f : S' → S := fun z => ⟨convZero ι B b0 d hd z.1, z.2⟩
  let g : S → S' := fun z => ⟨convZero ι B b0 d hd z.1, z.2⟩
  have hf : Continuous f :=
    ((continuous_convZero ι B b0 d hd I).comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g :=
    ((continuous_convZero ι B b0 d hd I).comp continuous_subtype_val).subtype_mk _
  obtain ⟨h1, h2⟩ := he I S' hS'
  constructor
  · intro s hs z₀
    obtain ⟨K, hK, hc⟩ :=
      h1 (fun z => s (f z)) (IsPulledBackSection.comap O hs f hf) (g z₀)
    refine ⟨K, hK, fun w => ?_⟩
    obtain ⟨c, hc⟩ := hc w
    exact ⟨convCycle ι B b0 d hd c, fun z hz => hc (g z) hz⟩
  · intro t ht
    have ht' : IsRegularSection (At ι B b0 d hd H) I ℤ S' (fun z => t (f z)) := by
      intro z₀
      obtain ⟨K, hK, hc⟩ := ht (f z₀)
      refine ⟨K, hK, fun w => ?_⟩
      obtain ⟨c, hc⟩ := hc w
      exact ⟨convCycle ι B b0 d hd c, fun z hz => hc (f z) hz⟩
    exact IsPulledBackSection.comap O (h2 _ ht') g hg

theorem unit_units : UnitsAt (At ι B b0 d hd Unit).lab ℤ := fun _ => by
  change IsUnit ((Fintype.card Unit : ℕ) : ℤ)
  simp

theorem exists_ori (G : Type) [Group G] [Fintype G] :
    ∃ O : OrientationSystem B ℤ, IsOrientation (At ι B b0 d hd G) ℤ O := by
  obtain ⟨O, e, hsh, _, hN⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      ι B d (At ι B b0 d hd Unit) ℤ (unit_units ι B b0 d hd) (lo_any ι B b0 d hd)
  obtain ⟨u, _, hind, _, hcomp, hid, square⟩ := hN
  have hind' : NormalComparisonIndependent (At ι B b0 d hd G) ℤ := fun u I J h y z p c c' =>
    hind (convLaws ι B b0 d hd u) I J h y z p (convModel ι B b0 d hd c) (convModel ι B b0 d hd c')
  refine ⟨O, fun I x y p => e I x y p, sheaf_conv ι B b0 d hd O e hsh,
    eq_transport ι B b0 d hd O _, convLaws ι B b0 d hd u,
    ImplicitAtlas.Full.GA.Impl.OrientationExistence.allNormalModels ι B d _, hind', ?_, ?_, ?_, ?_⟩
  · intro u I J h y z p c g p' c' f
    rw [homTr, homTr]
    exact LinearEquiv.congr_fun (hind' u I J h y z p c' c) f
  · intro u I J K hIJ hJK y z w pKJ pJI pKI cKJ cJI cKI
    exact hcomp (convLaws ι B b0 d hd u) hIJ hJK y z w pKJ pJI pKI
      (convModel ι B b0 d hd cKJ) (convModel ι B b0 d hd cJI) (convModel ι B b0 d hd cKI)
  · intro u I y p c
    exact hid (convLaws ι B b0 d hd u) I y p (convModel ι B b0 d hd c)
  · intro I J h y z x pI pJI c v
    exact square I J h y z x pI pJI (convModel ι B b0 d hd c) v

end Change

/-! ### The coherent orientations -/

def cO (t : FlowTriple P) (s : D.X.Strata t) : OrientationSystem (CornerSpace D t s) ℤ :=
  (exists_ori (Idx t s) (CornerSpace D t s) (cpt t s) (cornerDim D t s) (cdim t s) G2).choose

theorem cO_spec (t : FlowTriple P) (s : D.X.Strata t) :
    IsOrientation (cAtlas t s) ℤ (cO t s) :=
  (exists_ori (Idx t s) (CornerSpace D t s) (cpt t s) (cornerDim D t s) (cdim t s) G2).choose_spec

theorem noIncidence {t : FlowTriple P} {a b : D.X.Strata t}
    (h : CornerAtlas.FaceIncidence t a b) : False := by
  have h1 := h.2.2
  rw [codim0 a, codim0 b] at h1
  omega

theorem noOps {t : FlowTriple P} {s₀ s : D.X.Strata t} (c : cornerOps D s₀ s) : False := by
  obtain ⟨c, ⟨cc, hcl⟩, _⟩ := c
  have h := cc.codim_elementary hcl
  have h0 : s₀.1.codim = 0 := codim0 s₀
  have h1 : c.1.codim = 0 := codim0 c
  omega

theorem no_omit_supp (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h : D.X.Supp (t.omit k h0 hn)) : False :=
  not_omit t k h0 hn ((supp_iff _).mp h)

theorem no_prod_supp (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (X.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr)) : False :=
  not_both t k q hl hr ((supp_iff _).mp h₁) ((supp_iff _).mp h₂)

def coh : CornerAtlas.CoherentOrientation cA where
  O := cO
  isOrientation t s := (cO_spec t s).choose
  orientationCompatible t s := (cO_spec t s).choose_spec
  locallyOrientable t s :=
    lo_any (Idx t s) (CornerSpace D t s) (cpt t s) (cornerDim D t s) (cdim t s)
  d _ _ _ _ _ _ _ := 0
  boundaryIso _ _ _ h _ _ := (noIncidence h).elim
  boundaryReadout _ _ _ h _ _ _ := (noIncidence h).elim
  boundarySection _ _ _ h _ _ := (noIncidence h).elim
  normalData t s := by
    refine ⟨fun _ _ _ => (1 : ℤ), ?_, ?_, ?_, ?_⟩
    · intro s₀ n ord π
      cases n with
      | zero =>
        have : π = 1 := Subsingleton.elim _ _
        subst this
        simp
      | succ m => exact (noOps (ord 0)).elim
    · intro s₀ n ord
      exact ⟨LinearEquiv.refl ℤ ℤ, rfl⟩
    · intro s₀ n ord
      cases n with
      | zero => rfl
      | succ m => exact (noOps (ord 0)).elim
    · intro s₀ s₁ h hdim n ord
      exact (noOps (ord 0)).elim
  ω _ _ _ := 0
  ω_section t h x :=
    ⟨⊤, trivial, 0, fun y hy => (map_zero (ImplicitAtlas.Full.HA.openGerm _ _ _ hy).hom).symm⟩
  prodIso t k q hl hr h₁ h₂ _ _ := (no_prod_supp t k q hl hr h₁ h₂).elim
  faceIso t k h0 hn h' _ := (no_omit_supp t k h0 hn h').elim
  prod_law t _ k q hl hr h₁ h₂ _ _ := (no_prod_supp t k q hl hr h₁ h₂).elim
  face_law t _ k h0 hn h' _ := (no_omit_supp t k h0 hn h').elim
  doubleFace _ _ _ _ _ _ _ _ _ _ diamond _ _ := (noIncidence diamond.1).elim

def cOm : CornerAtlas.EquivariantCoherentOrientation EX EA where
  toCoherentOrientation := coh
  θ _ _ _ _ := LinearEquiv.refl ℤ _
  invariant _ _ _ _ := rfl

/-! ### The refutation -/

theorem card_of_label (l₁ l₂ : IndexLabel) (h : l₁ = l₂) :
    @Fintype.card l₁.Γ l₁.finiteGroup = @Fintype.card l₂.Γ l₂.finiteGroup := by
  subst h; rfl

/-- The locked statement of `verify_XT3_FLOER_RESOLUTION` is false. -/
theorem refutes : ¬ (∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      ∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
        ρ.toSemiMap.app n (topStdSimplex n) = σ) := by
  intro h
  obtain ⟨ρ, -⟩ := h X P PUnit EX EA cOm ℤ Γ₀ ⟨rfl, rfl⟩ ⟨PUnit.unit⟩ 0 PUnit.unit
  let t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P) :=
    ⟨0, ⟨id, strictMono_id⟩, (false : Bool), (true : Bool), Or.inr (by exact zero_lt_one)⟩
  have ht : Special (t.along ρ.toSemiMap.toHom) := ⟨rfl, rfl, rfl⟩
  have hne : ¬ IsInitialObj ((EX.toFlowCategoryDiagram.X.pullback ρ.toSemiMap.toHom).obj t) := by
    intro hi
    exact ((TopCat.isInitialObj_iff _).mp hi).false (spPoint (t.along ρ.toSemiMap.toHom) ht)
  have hx : Nonempty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj t) := by
    rw [ρ.pullback_fmodule]
    exact ⟨spPoint (t.along ρ.toSemiMap.toHom) ht⟩
  have hsupp : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t := by
    rw [ρ.pullback_fmodule]
    exact FModule.Supp.nonzero t hne
  obtain ⟨x0⟩ := hx
  let s := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hsupp
  let x : CornerSpace ρ.pullbackDiagram.toFlowCategoryDiagram t s :=
    ⟨x0, FModule.Strata.le_top _ _ _ _⟩
  obtain ⟨I, y, hy, -⟩ := (ρ.subAtlasB.atlas t s).atlas.covering x
  obtain ⟨-, hlab1, -, -, -, hreg1, -⟩ := ρ.subAtlasB_isRestriction t s
  obtain ⟨pid⟩ := ρ.pullback_pinned
  obtain ⟨-, hlab2, -, -, -, hreg2, -⟩ := pid.h_restriction t s
  have hI : I.Nonempty := by
    have h1 := (hreg1 I y).mp hy
    have h2 := (hreg2 _ _).mp h1
    exact Finset.image_nonempty.mp (Finset.image_nonempty.mp h2)
  obtain ⟨a, -⟩ := hI
  haveI := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hu := ρ.augData.units t s a
  have hc := card_of_label _ _ ((hlab2 _).trans (hlab1 a))
  have h2 : @Fintype.card ((ρ.subAtlasB.atlas t s).atlas.lab.Γ a)
      ((ρ.subAtlasB.atlas t s).atlas.lab.finiteGroup a) = 2 :=
    hc.symm.trans (show @Fintype.card (Equiv.Perm Bool) _ = 2 by decide)
  rw [h2] at hu
  rcases Int.isUnit_iff.mp hu with h3 | h3 <;> simp at h3

/-- Consequently the statement `FloerTheory` of the Specs is false as well. -/
theorem refutes_floer : ¬ FloerTheory :=
  fun h => refutes (fun X P H _ E A ω R _ Γ hΓ hne => (h X P H E A ω R Γ hΓ hne).1)

/-! ### With the premise of Convention 7.0.1 -/

/-- The counterexample data violates the added premise, so it refutes nothing any more. -/
theorem premise_fails :
    ¬ ∀ t s, ImplicitAtlas.Full.GA.UnitsAt (EA.atlas t s).atlas.lab ℤ := by
  intro h
  let t : FlowTriple P :=
    ⟨0, PUnit.unit, (false : Bool), (true : Bool), Or.inr (by exact zero_lt_one)⟩
  have ht : Special t := ⟨rfl, rfl, rfl⟩
  have hsupp : D.X.Supp t := (supp_iff t).mpr ht
  let s := FModule.Strata.top D.X t hsupp
  let x : CornerSpace D t s := ⟨spPoint t ht, FModule.Strata.le_top _ _ _ _⟩
  obtain ⟨I, y, hy, -⟩ := (EA.atlas t s).atlas.covering x
  obtain ⟨a, -⟩ : I.Nonempty := hy
  have hu := h t s a
  have h2 : @Fintype.card ((EA.atlas t s).atlas.lab.Γ a)
      ((EA.atlas t s).atlas.lab.finiteGroup a) = 2 :=
    show @Fintype.card (Equiv.Perm Bool) _ = 2 by decide
  rw [h2] at hu
  rcases Int.isUnit_iff.mp hu with h3 | h3 <;> simp at h3

/-- Over a `ℚ`-algebra the premise always holds, so the patched statement is not vacuous. -/
theorem premise_rat {ι : Type} [DecidableEq ι] (L : ImplicitAtlas.Full.GA.Labels.{0, 0} ι) :
    ImplicitAtlas.Full.GA.UnitsAt L ℚ := fun a => by
  letI := L.group a
  letI := L.finiteGroup a
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The data of the older (empty flow space) counterexample satisfies the premise, and has
resolution data (`FundamentalToOneRegression.nonempty_resolutionData`). -/
theorem older_premise_holds :
    ∀ t s, ImplicitAtlas.Full.GA.UnitsAt
      (ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.A₀.atlas t s).atlas.lab ℤ :=
  fun _ s => (ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.noStratum
    ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.isEmpty_W s).elim

#check @ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.nonempty_resolutionData

end CxRes
end
