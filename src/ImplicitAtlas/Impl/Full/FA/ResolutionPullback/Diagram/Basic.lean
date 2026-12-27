import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Transport

/-!
Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
Definition 7.2.1, last paragraph: the pullback `f*X / Y•` of an `H`-equivariant flow category
diagram `X / Z•` along `f : Y• → Z•`. Its spaces, strata and action are those of `X` at the
image triples; every datum is an explicit unfoldable definition.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

open CategoryTheory MonoidalCategory FlowFactors

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable (E : EquivariantFlowCategoryDiagram Z P H)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- The action of `H` on the pulled back generators. -/
def genAction : GeneratorAction Y (Generators.pullback f P) H where
  act y g p := E.gen.act (f.app y) g p
  act_one y p := E.gen.act_one (f.app y) p
  act_mul y g h p := E.gen.act_mul (f.app y) g h p
  free y g p h := E.gen.free (f.app y) g p h
  gr := E.gen.gr
  a := E.gen.a
  grade_act y g p := E.gen.grade_act (f.app y) g p
  action_act y g p := E.gen.action_act (f.app y) g p
  gr_hom := E.gen.gr_hom
  a_hom := E.gen.a_hom

/-- `(fσ, gp, gq)` is the image of `(σ, gp, gq)`. -/
theorem triple_along (g : H) (t : FlowTriple (Generators.pullback f P)) :
    ((genAction E f).triple g t).along f = E.gen.triple g (t.along f) := by
  apply FlowTriple.ext_total
  · rfl
  · exact (FlowTriple.along_p_total f ((genAction E f).triple g t)).trans
      (act_total E.gen g (FlowTriple.along_p_total f t)).symm
  · exact (FlowTriple.along_q_total f ((genAction E f).triple g t)).trans
      (act_total E.gen g (FlowTriple.along_q_total f t)).symm

/-- The identification of the strata posets `S_{f*X}(σ,p,q) ≃ S_X(fσ,p,q)`. -/
def kappa (t : FlowTriple (Generators.pullback f P)) :
    (E.X.pullback f).Strata t ≃o E.X.Strata (t.along f) :=
  strataIso f E.X t

/-- The stratification of `(f*X)(σ,p,q) = X(fσ,p,q)`. -/
def pullStratification (t : FlowTriple (Generators.pullback f P)) :
    VA.Stratification ↥((E.X.pullback f).obj t) ((E.X.pullback f).Strata t) where
  level x := (kappa E f t).symm ((E.stratification (t.along f)).level x)
  upper_open s := by
    have h : {x : ↥((E.X.pullback f).obj t) |
          s ≤ (kappa E f t).symm ((E.stratification (t.along f)).level x)} =
        {x : ↥(E.X.obj (t.along f)) |
          kappa E f t s ≤ (E.stratification (t.along f)).level x} :=
      Set.ext fun x => (kappa E f t).le_symm_apply
    rw [h]
    exact (E.stratification (t.along f)).upper_open _
  boundary := {s | 0 < s.codim}
  boundary_downward s s' h hs' := lt_of_lt_of_le hs' (FlowFactors.codim_antitone h)
  dim s := (E.stratification (t.along f)).dim (kappa E f t s)

/-- The action of `g` on the spaces. -/
def pullAct (g : H) (t : FlowTriple (Generators.pullback f P))
    (x : ↥((E.X.pullback f).obj t)) : ↥((E.X.pullback f).obj ((genAction E f).triple g t)) :=
  cast (congrArg (fun T : FlowTriple P => ↥(E.X.obj T)) (triple_along E f g t).symm)
    (E.act g (t.along f) x)

theorem pullAct_heq (g : H) (t : FlowTriple (Generators.pullback f P))
    (x : ↥((E.X.pullback f).obj t)) :
    HEq (pullAct E f g t x) (E.act g (t.along f) x) :=
  cast_heq _ _

/-- The action of `g` on the strata posets. -/
def pullStrataAct (g : H) {t : FlowTriple (Generators.pullback f P)}
    (s : (E.X.pullback f).Strata t) : (E.X.pullback f).Strata ((genAction E f).triple g t) :=
  (kappa E f ((genAction E f).triple g t)).symm
    (cast (congrArg (fun T : FlowTriple P => E.X.Strata T) (triple_along E f g t).symm)
      (E.strataAct g (kappa E f t s)))

theorem kappa_pullStrataAct (g : H) {t : FlowTriple (Generators.pullback f P)}
    (s : (E.X.pullback f).Strata t) :
    HEq (kappa E f _ (pullStrataAct E f g s)) (E.strataAct g (kappa E f t s)) := by
  unfold pullStrataAct
  rw [OrderIso.apply_symm_apply]
  exact cast_heq _ _

theorem kappa_heq {t t' : FlowTriple (Generators.pullback f P)} (h : t = t')
    (s : (E.X.pullback f).Strata t) (s' : (E.X.pullback f).Strata t')
    (hs : HEq (kappa E f t s) (kappa E f t' s')) : HEq s s' := by
  subst h
  exact heq_of_eq ((kappa E f t).injective (eq_of_heq hs))

theorem pullAct_level (g : H) (t : FlowTriple (Generators.pullback f P))
    (x : ↥((E.X.pullback f).obj t)) :
    (pullStratification E f ((genAction E f).triple g t)).level (pullAct E f g t x) =
      pullStrataAct E f g ((pullStratification E f t).level x) := by
  show (kappa E f _).symm _ = (kappa E f _).symm _
  refine congrArg _ (eq_of_heq ?_)
  refine (level_congr E (triple_along E f g t) (pullAct E f g t x) (E.act g (t.along f) x)
    (pullAct_heq E f g t x)).trans ?_
  refine HEq.trans ?_ (cast_heq _ _).symm
  rw [E.strataAct_level]
  exact strataAct_congr E g rfl _ _
    (heq_of_eq ((kappa E f t).apply_symm_apply _).symm)

theorem pull_level_face (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) (x : ↥((E.X.pullback f).obj (t.omit k h0 hn))) :
    (pullStratification E f t).level ((E.X.pullback f).face t k h0 hn x) =
      FModule.Strata.innerFace (E.X.pullback f) t k h0 hn
        ((pullStratification E f (t.omit k h0 hn)).level x) := by
  apply (kappa E f t).injective
  show kappa E f t ((kappa E f t).symm ((E.stratification (t.along f)).level
    (E.X.face (t.along f) k h0 hn
      (eqToHom (congrArg E.X.obj (FlowTriple.along_omit f t k h0 hn)) x)))) = _
  rw [OrderIso.apply_symm_apply, E.level_face]
  refine Subtype.ext ?_
  refine (along_insertVertex f t k h0 hn
    ((pullStratification E f (t.omit k h0 hn)).level x).1 _ ?_).symm
  have h := level_cast_val E (FlowTriple.along_omit f t k h0 hn) x
  have e : alongF f ((pullStratification E f (t.omit k h0 hn)).level x).1 =
      ((E.stratification ((t.omit k h0 hn).along f)).level x).1 :=
    congrArg Subtype.val ((kappa E f (t.omit k h0 hn)).apply_symm_apply _)
  rw [e]
  exact ⟨h.m.symm, h.ell.symm, fun i i' hi => (h.j i' i hi.symm).symm,
    fun i i' hi => (h.a i' i hi.symm).symm, fun i i' hi => (h.label i' i hi.symm).symm⟩

theorem pull_level_prod (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q)
    (x : ↥((E.X.pullback f).obj (t.left k q hl)))
    (y : ↥((E.X.pullback f).obj (t.right k q hr))) :
    (pullStratification E f t).level
        ((E.X.pullback f).prod t k q hl hr
          ((TopCat.tensorHomeo ((E.X.pullback f).obj (t.left k q hl))
            ((E.X.pullback f).obj (t.right k q hr))).symm (x, y))) =
      FModule.Strata.product (E.X.pullback f) t k q hl hr
        ((pullStratification E f (t.left k q hl)).level x)
        ((pullStratification E f (t.right k q hr)).level y) := by
  apply (kappa E f t).injective
  have e : (E.X.pullback f).prod t k q hl hr
        ((TopCat.tensorHomeo ((E.X.pullback f).obj (t.left k q hl))
          ((E.X.pullback f).obj (t.right k q hr))).symm (x, y)) =
      E.X.prod (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr)
        ((TopCat.tensorHomeo _ _).symm
          (eqToHom (congrArg E.X.obj (FlowTriple.along_left f t k q hl)) x,
            eqToHom (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) y)) :=
    congrArg (fun z => E.X.prod (t.along f) k (castVertexAt f t.σ k q)
      (left_cond_along f t k q hl) (right_cond_along f t k q hr) z)
      (tensorHom_eqToHom_apply (congrArg E.X.obj (FlowTriple.along_left f t k q hl))
        (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) x y)
  show kappa E f t ((kappa E f t).symm ((E.stratification (t.along f)).level
    ((E.X.pullback f).prod t k q hl hr _))) = _
  rw [OrderIso.apply_symm_apply, e]
  refine (E.level_prod (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
    (right_cond_along f t k q hr) _ _).trans (Subtype.ext ?_)
  refine (along_concat f t k q hl hr
    ((pullStratification E f (t.left k q hl)).level x).1
    ((pullStratification E f (t.right k q hr)).level y).1 _ _ ?_ ?_).symm
  · have h := level_cast_val E (FlowTriple.along_left f t k q hl) x
    have e1 : alongF f ((pullStratification E f (t.left k q hl)).level x).1 =
        ((E.stratification ((t.left k q hl).along f)).level x).1 :=
      congrArg Subtype.val ((kappa E f (t.left k q hl)).apply_symm_apply _)
    rw [e1]
    exact ⟨h.m.symm, h.ell.symm, fun i i' hi => (h.j i' i hi.symm).symm,
      fun i i' hi => (h.a i' i hi.symm).symm, fun i i' hi => (h.label i' i hi.symm).symm⟩
  · have h := level_cast_val E (FlowTriple.along_right f t k q hr) y
    have e1 : alongF f ((pullStratification E f (t.right k q hr)).level y).1 =
        ((E.stratification ((t.right k q hr).along f)).level y).1 :=
      congrArg Subtype.val ((kappa E f (t.right k q hr)).apply_symm_apply _)
    rw [e1]
    exact ⟨h.m.symm, h.ell.symm, fun i i' hi => (h.j i' i hi.symm).symm,
      fun i i' hi => (h.a i' i hi.symm).symm, fun i i' hi => (h.label i' i hi.symm).symm⟩

theorem pull_stratumHomeo (t : FlowTriple (Generators.pullback f P))
    (s : (E.X.pullback f).Strata t) :
    ∃ e : Homeomorph ↥((E.X.pullback f).tensorFactors s.1)
        ↥(VA.closedStratum (pullStratification E f t) s),
      ∀ x, (e x : ↥((E.X.pullback f).obj t)) = (E.X.pullback f).compose s.1 x := by
  obtain ⟨e, he⟩ := E.stratumHomeo (t.along f) (kappa E f t s)
  have hs : VA.closedStratum (E.stratification (t.along f)) (kappa E f t s) =
      (VA.closedStratum (pullStratification E f t) s : Set ↥(E.X.obj (t.along f))) :=
    Set.ext fun x => ((kappa E f t).symm_apply_le).symm
  refine ⟨(TopCat.homeoOfIso (eqToIso (wordEq f E.X s.1))).trans
    (e.trans (Homeomorph.setCongr hs)), fun x => ?_⟩
  refine (he _).trans ?_
  have h := congrArg (fun m => m x) (compose_along f E.X s.1)
  exact h.symm

theorem pull_finiteness (n : ℕ) (σ : Y.cell n) :
    flowFiniteness (P := (Generators.pullback f P).gen (Y.vertex σ))
      (Q := (Generators.pullback f P).gen (Y.lastVertex σ))
      (fun p => (Generators.pullback f P).action _ p)
      (fun q => (Generators.pullback f P).action _ q) ((E.X.pullback f).space σ) := by
  obtain ⟨hfin, L, hL⟩ := E.finiteness n (f.app σ)
  set cp : (Generators.pullback f P).gen (Y.vertex σ) → P.gen (Z.vertex (f.app σ)) :=
    fun p => castVertexAt f σ 0 p with hcp
  set cq : (Generators.pullback f P).gen (Y.lastVertex σ) → P.gen (Z.lastVertex (f.app σ)) :=
    fun q => castVertexAt f σ (Fin.last n) q with hcq
  have ap : ∀ p, P.action _ (cp p) = (Generators.pullback f P).action _ p :=
    fun p => action_castVertexAt f σ 0 p
  have aq : ∀ q, P.action _ (cq q) = (Generators.pullback f P).action _ q :=
    fun q => action_castVertexAt f σ (Fin.last n) q
  have cq_inj : Function.Injective cq := by
    intro q q' h
    have h' := congrArg (cast (congrArg P.gen (f.vertexAt_comm σ (Fin.last n)).symm)) h
    simpa [hcq, castVertexAt] using h'
  have key : ∀ p q, Nonempty ((E.X.pullback f).space σ p q) →
      Nonempty (E.X.space (f.app σ) (cp p) (cq q)) := by
    rintro p q ⟨x⟩
    unfold FModule.space at x ⊢
    split at x
    · rename_i h
      have h' : 0 < n ∨ P.action _ (cp p) < P.action _ (cq q) := by
        rw [ap, aq]
        exact h
      rw [dif_pos h']
      exact ⟨x⟩
    · exact x.elim
  refine ⟨fun p M => ?_, L, fun p q h => ?_⟩
  · refine ((hfin (cp p) M).preimage cq_inj.injOn).subset fun q hq => ?_
    refine ⟨key p q hq.1, ?_⟩
    show P.action _ (cq q) < P.action _ (cp p) + M
    rw [ap, aq]
    exact hq.2
  · have h1 := hL (cp p) (cq q) (key p q h)
    dsimp only at h1 ⊢
    rwa [ap, aq] at h1

end ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open CategoryTheory MonoidalCategory FlowFactors ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable (E : EquivariantFlowCategoryDiagram Z P H)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- Definition 7.2.1: the pullback `f*X / Y•` of an `H`-equivariant flow category diagram. -/
def diagram : EquivariantFlowCategoryDiagram Y (Generators.pullback f P) H where
  X := E.X.pullback f
  compactSpace t := E.compactSpace (t.along f)
  t2Space t := E.t2Space (t.along f)
  strataFinite t := by
    have := E.strataFinite (t.along f)
    exact Finite.of_equiv _ (kappa E f t).toEquiv.symm
  stratification := pullStratification E f
  stratification_boundary _ := rfl
  stratification_dim t s := by
    show (E.stratification (t.along f)).dim (kappa E f t s) = _
    rw [E.stratification_dim]
    have hp : P.grade (Z.vertex (t.along f).σ) (t.along f).p =
        (Generators.pullback f P).grade (Y.vertex t.σ) t.p :=
      congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_p_total f t)
    have hq : P.grade (Z.lastVertex (t.along f).σ) (t.along f).q =
        (Generators.pullback f P).grade (Y.lastVertex t.σ) t.q :=
      congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_q_total f t)
    rw [hp, hq]
    rfl
  stratumHomeo := pull_stratumHomeo E f
  level_face := pull_level_face E f
  level_prod := pull_level_prod E f
  finiteness := pull_finiteness E f
  gen := genAction E f
  act := pullAct E f
  act_one t x := by
    refine eq_of_heq ((pullAct_heq E f 1 t x).trans (HEq.trans ?_ (cast_heq _ _).symm))
    rw [E.act_one]
    exact cast_heq _ _
  act_mul g h t x := by
    refine eq_of_heq ((pullAct_heq E f (g * h) t x).trans (HEq.trans ?_ (cast_heq _ _).symm))
    rw [E.act_mul]
    refine (cast_heq _ _).trans (HEq.trans ?_ (pullAct_heq E f g _ _).symm)
    exact act_congr E g (triple_along E f h t).symm _ _ (pullAct_heq E f h t x).symm
  act_face g T X' d x := by
    obtain ⟨d'', hk, he⟩ := E.act_face g (T.along f) (X'.along f) (d.along f) x
    refine ⟨⟨d.k, d.h0, d.hn, (triple_omit (genAction E f) g T d.k d.h0 d.hn).trans
      (congrArg _ d.omit_eq)⟩, rfl, ?_⟩
    set d' : FaceDatum ((genAction E f).triple g T) ((genAction E f).triple g X') :=
      ⟨d.k, d.h0, d.hn, (triple_omit (genAction E f) g T d.k d.h0 d.hn).trans
        (congrArg _ d.omit_eq)⟩ with hd'
    have p1 : (E.X.pullback f).toFModuleData.faceMap d = E.X.toFModuleData.faceMap (d.along f) :=
      FModuleData.pullback_faceMap f E.X.toFModuleData d
    have p2 : (E.X.pullback f).toFModuleData.faceMap d' =
        E.X.toFModuleData.faceMap (d'.along f) :=
      FModuleData.pullback_faceMap f E.X.toFModuleData d'
    rw [p1, p2]
    refine eq_of_heq ((pullAct_heq E f g T _).trans ?_)
    refine (heq_of_eq he).trans ?_
    refine faceMap_heq E (triple_along E f g T).symm (triple_along E f g X').symm
      d'' (d'.along f) ?_ _ _ (pullAct_heq E f g X' x).symm
    exact congrArg Fin.val hk
  act_prod g T A B d x y := by
    obtain ⟨d'', hk, hq, he⟩ :=
      E.act_prod g (T.along f) (A.along f) (B.along f) (d.along f) x y
    set d' : ProdDatum ((genAction E f).triple g T) ((genAction E f).triple g A)
        ((genAction E f).triple g B) :=
      { k := d.k
        q := (genAction E f).act _ g d.q
        hl := act_left_cond (genAction E f) g T d.k d.q d.hl
        hr := act_right_cond (genAction E f) g T d.k d.q d.hr
        left_eq := (triple_left (genAction E f) g T d.k d.q d.hl).trans (congrArg _ d.left_eq)
        right_eq := (triple_right (genAction E f) g T d.k d.q d.hr).trans
          (congrArg _ d.right_eq) } with hd'
    refine ⟨d', rfl, HEq.rfl, ?_⟩
    have p1 : (E.X.pullback f).toFModuleData.prodMap d = E.X.toFModuleData.prodMap (d.along f) :=
      FModuleData.pullback_prodMap f E.X.toFModuleData d
    have p2 : (E.X.pullback f).toFModuleData.prodMap d' =
        E.X.toFModuleData.prodMap (d'.along f) :=
      FModuleData.pullback_prodMap f E.X.toFModuleData d'
    rw [p1, p2]
    refine eq_of_heq ((pullAct_heq E f g T _).trans ?_)
    refine (heq_of_eq he).trans ?_
    exact prodMap_heq E (triple_along E f g T).symm (triple_along E f g A).symm
      (triple_along E f g B).symm d'' (d'.along f) _ _ (pullAct_heq E f g A x).symm _ _
      (pullAct_heq E f g B y).symm
  strataAct g _ s := pullStrataAct E f g s
  strataAct_one {t} s := by
    refine eq_of_heq (HEq.trans ?_ (cast_heq _ _).symm)
    refine kappa_heq E f ((genAction E f).triple_one t) _ _ ?_
    refine (kappa_pullStrataAct E f 1 s).trans ?_
    rw [E.strataAct_one]
    exact cast_heq _ _
  strataAct_mul g h {t} s := by
    refine eq_of_heq (HEq.trans ?_ (cast_heq _ _).symm)
    refine kappa_heq E f ((genAction E f).triple_mul g h t) _ _ ?_
    refine (kappa_pullStrataAct E f (g * h) s).trans ?_
    rw [E.strataAct_mul]
    refine (cast_heq _ _).trans (HEq.trans ?_ (kappa_pullStrataAct E f g _).symm)
    exact strataAct_congr E g (triple_along E f h t).symm _ _ (kappa_pullStrataAct E f h s).symm
  strataAct_level := pullAct_level E f
  strataAct_mono g {t s s'} hss := by
    refine (kappa E f _).symm.monotone ?_
    exact strata_cast_le E.X (triple_along E f g t).symm _ _
      (E.strataAct_mono g ((kappa E f t).monotone hss))

end ImplicitAtlas.Full.FA.ResolutionPullback

end
