import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Step

/-!
# Equivariant chain induction with abstract transport of cone classes

This is the induction in Pardon, Proposition 7.5.5, for the chains in
Definition 7.5.3(iv). The local extension and action on normalized classes
are inputs. We use the orbit recursion of `AugLambdaInduct`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugLambdaInduct
open scoped Classical

namespace ImplicitAtlas.Full.EQ.MFChainInduct

/-- Choose equivariant relative chains and pointwise closed boundary lifts.
The given linear maps evaluate the signed classes directly. -/
theorem chain_induct
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl) {R : Type} [CommRing R]
    (relF bdF : FModule (SuperComplex R) P) (bdArrow : bdF ⟶ relF)
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t))
    (hsupp : ∀ t, relF.Supp t → F.X.Supp t)
    (hone : (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))))
    (hmul : (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))))
    (hfaceNat : (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d'))
    (hprodNat : (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      relF.toFModuleData.prodMap d ≫ relA g T =
        (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d'))
    (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R))
    (hact : ∀ (g : H) (r : FlowTriple P) (hr : F.X.Supp r) (h : F.X.Supp (F.gen.triple g r)),
      ∃ bdA : bdF.obj r ⟶ bdF.obj (F.gen.triple g r),
        bdA ≫ bdArrow.app (F.gen.triple g r) = bdArrow.app r ≫ relA g r ∧
        ∀ (x : (relF.obj r).X (FreeResolution.cochainDegree r))
          (μ : (bdF.obj r).X (FreeResolution.cochainDegree r + 1)),
          IsClass (bdArrow.app r) (FreeResolution.cochainDegree r) (val r hr)
            (GA.oneSection (ω.O r (FModule.Strata.top F.X r hr)) R (ω.ω r hr)
              (ω.ω_section r hr)) x μ →
          ∀ (x' : (relF.obj (F.gen.triple g r)).X
                (FreeResolution.cochainDegree (F.gen.triple g r)))
            (μ' : (bdF.obj (F.gen.triple g r)).X
                (FreeResolution.cochainDegree (F.gen.triple g r) + 1)),
            HEq x' (((relA g r).f (FreeResolution.cochainDegree r)).hom x) →
            HEq μ' ((bdA.f (FreeResolution.cochainDegree r + 1)).hom μ) →
            IsClass (bdArrow.app (F.gen.triple g r))
              (FreeResolution.cochainDegree (F.gen.triple g r)) (val (F.gen.triple g r) h)
              (GA.oneSection (ω.O (F.gen.triple g r)
                  (FModule.Strata.top F.X (F.gen.triple g r) h)) R (ω.ω (F.gen.triple g r) h)
                (ω.ω_section (F.gen.triple g r) h)) x' μ')
    (hstep : (∀ (t : FlowTriple P) (h : F.X.Supp t)
      (lam : ∀ s : FlowTriple P, (relF.obj s).X (FreeResolution.cochainDegree s)),
      (∀ s : FlowTriple P, Relation.TransGen
          (fun s u : FlowTriple P => F.X.Supp s ∧
            ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
             (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
             Nonempty (FaceDatum u s))) s t →
        ∀ hs : F.X.Supp s,
          SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) (lam s) =
            SystemLift.bdry relF lam s ∧
          ∃ μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
            SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0 ∧
            ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
              SystemLift.bdry relF lam s ∧
            (∃ z : (CochainComplex.mappingCone (bdArrow.app s)).cycles (FreeResolution.cochainDegree s),
              ((CochainComplex.mappingCone (bdArrow.app s)).iCycles (FreeResolution.cochainDegree s)).hom z =
                ((CochainComplex.mappingCone.inl (bdArrow.app s)).v (FreeResolution.cochainDegree s + 1)
                    (FreeResolution.cochainDegree s) (by omega)).hom (-(μ)) +
                  ((CochainComplex.mappingCone.inr (bdArrow.app s)).f (FreeResolution.cochainDegree s)).hom (lam s) ∧
              val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
                  (FreeResolution.cochainDegree s)).hom z) =
                (((s).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O s (FModule.Strata.top F.X s hs)) R (ω.ω s hs) (ω.ω_section s hs))) →
      ∃ (x : (relF.obj t).X (FreeResolution.cochainDegree t))
        (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
        SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0 ∧
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ = SystemLift.bdry relF lam t ∧
        SystemLift.dd1 (relF.obj t) (FreeResolution.cochainDegree t) x = SystemLift.bdry relF lam t ∧
        (∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
          ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z =
            ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
                (FreeResolution.cochainDegree t) (by omega)).hom (-(μ)) +
              ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FreeResolution.cochainDegree t)).hom x ∧
          val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
              (FreeResolution.cochainDegree t)).hom z) =
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h)))) :
    ∃ (c : Resolution.ChainSystemData relF FreeResolution.cochainDegree)
      (mu : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
      (∀ g t, HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
        (c.chain (F.gen.triple g t))) ∧
      (∀ t, ((bdF.obj t).d (FreeResolution.cochainDegree t + 1)
        (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0) ∧
      (∀ t, ((relF.obj t).d (FreeResolution.cochainDegree t)
          (FreeResolution.cochainDegree t + 1)).hom (c.chain t) =
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
        IsClass (bdArrow.app t) (FreeResolution.cochainDegree t) (val t h)
          (((t.vdim.negOnePow : ℤˣ) : ℤ) •
            GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h))
          (c.chain t) (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t), (∀ x, ω.ω t h x = 0) → c.chain t = 0) := by
  have hfin : ∀ t, Finite (FModule.Strata relF t) := fun t =>
    @Finite.of_injective (FModule.Strata relF t) (FModule.Strata F.X t) (F.strataFinite t)
      (fun s => ⟨s.1, fun i => hsupp _ (s.2 i)⟩)
      (fun a b h => Subtype.ext (congrArg (fun u : FModule.Strata F.X t => u.1) h))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ∀ t, (relF.obj t).X (deg t),
      Λ = fam F relF relA (Y ω bdArrow val) := ⟨_, rfl⟩
  have hΛequiv : ∀ (g : H) (t : FlowTriple P),
      Λ (F.gen.triple g t) = gpush F.gen relA g t (Λ t) := fun g t => by
    rw [hΛ]
    exact fam_equiv F relF relA (Y ω bdArrow val) hmul g t
  have hΛorep : ∀ r : FlowTriple P, orep F.gen r = r →
      Λ r = Y ω bdArrow val r (fun s => if muX F s < muX F r then Λ s else 0) := fun r hr => by
    rw [hΛ]
    exact fam_orep F relF relA (Y ω bdArrow val) hmul hone r hr
  -- Solve at the orbit representative against the already constructed lower chains.
  have main : ∀ t : FlowTriple P,
      Sol ω bdArrow val t Λ (Λ t) ∧ (Vanish ω t → Λ t = 0) := by
    intro t
    refine (InvImage.wf (muX F) Nat.lt_wfRel.wf).induction
      (C := fun t => Sol ω bdArrow val t Λ (Λ t) ∧ (Vanish ω t → Λ t = 0)) t (fun t IH => ?_)
    change ∀ s, muX F s < muX F t → Sol ω bdArrow val s Λ (Λ s) ∧ (Vanish ω s → Λ s = 0) at IH
    obtain ⟨r, hr, g, hg⟩ : ∃ r, orep F.gen r = r ∧ ∃ g : H, F.gen.triple g r = t :=
      ⟨orep F.gen t, orep_orep F.gen t, gel F.gen t, gel_spec F.gen t⟩
    subst hg
    have IHr : ∀ s, muX F s < muX F r →
        Sol ω bdArrow val s Λ (Λ s) ∧ (Vanish ω s → Λ s = 0) := fun s hs =>
      IH s (by rw [muX_triple]; exact hs)
    have Pr : Sol ω bdArrow val r Λ (Λ r) ∧ (Vanish ω r → Λ r = 0) := by
      obtain ⟨lam, hlamdef⟩ : ∃ lam : ∀ s, (relF.obj s).X (deg s),
          lam = fun s => if muX F s < muX F r then Λ s else 0 := ⟨_, rfl⟩
      have hΛr : Λ r = Y ω bdArrow val r lam := by rw [hlamdef]; exact hΛorep r hr
      have htr : ∀ u, muX F u ≤ muX F r → bdry relF lam u = bdry relF Λ u := fun u hu => by
        rw [hlamdef]
        exact bdry_trunc hsupp r u Λ hu
      have hlam : ∀ s, muX F s < muX F r → lam s = Λ s := fun s hs => by
        rw [hlamdef]
        exact if_pos hs
      by_cases hV : Vanish ω r
      · have h0 : Λ r = 0 := by rw [hΛr]; exact Y_vanish ω bdArrow val lam hV
        have hb : bdry relF Λ r = 0 := by
          rw [← htr r le_rfl]
          exact bdry_vanish ω hsupp r lam hV
            (fun s hs hVs => by rw [hlam s hs]; exact (IHr s hs).2 hVs)
        refine ⟨?_, fun _ => h0⟩
        rw [h0]
        exact sol_zero ω bdArrow val hV hb
      · have hrs : F.X.Supp r := supp_of_not_vanish ω hV
        have hex : ∃ x, Sol ω bdArrow val r lam x := by
          obtain ⟨x, μ, h1, h2, h3, h4⟩ := hstep r hrs lam (fun s hsr hs => by
            have hm := muX_trans F hsr
            obtain ⟨μ, k1, k2, k3⟩ := (IHr s hm).1.2 hs
            have hd := (IHr s hm).1.1
            rw [hlam s hm, htr s hm.le]
            exact ⟨hd, μ, k1, k2, k3⟩)
          exact ⟨x, h3, fun _ => ⟨μ, h1, h2, h4⟩⟩
        have hsp := Y_spec ω bdArrow val hV hex
        rw [← hΛr] at hsp
        exact ⟨sol_congr ω bdArrow val (htr r le_rfl) hsp, fun h => absurd h hV⟩
    -- In the odd case both boundaries vanish. Otherwise use naturality.
    have hbg : bdry relF Λ (F.gen.triple g r) = gpush1 F.gen relA g r (bdry relF Λ r) := by
      by_cases hodd : ∃ h : H, Odd (F.gen.gr h)
      · rw [bdry_odd ω hsupp hodd r Λ (fun s hs => (IHr s hs).2),
          bdry_odd ω hsupp hodd _ Λ (fun s hs => (IH s hs).2), map_zero]
      · have heven : Even (F.gen.gr g) := Int.not_odd_iff_even.1 (fun h => hodd ⟨g, h⟩)
        exact bdry_push (ρ := F.gen) (Q := relF) (actQ := relA) (hfin := hfin) (hprod := hprodNat)
          (hface := hfaceNat) (F := Λ) (hF := hΛequiv) g heven r
    refine ⟨?_, fun h => ?_⟩
    · rw [hΛequiv g r]
      exact sol_transport ω bdArrow val relA g r Λ (Λ r) hbg Pr.1 (hact g r)
    · rw [hΛequiv g r, Pr.2 (vanish_of_act ω g r h), map_zero]
  -- The product terms are supported on the finite set of breaks.
  have hfinsupp : ∀ (t : FlowTriple P) (k : ℕ),
      (Function.support fun m : MiddleIndexR t k => pTerm relF Λ t k ⟨_, m.2⟩).Finite := by
    intro t k
    have hinj : Function.Injective (fun m : MiddleIndexR t k => (⟨_, m.2⟩ : P.total)) := by
      rintro ⟨h, q⟩ ⟨h', q'⟩ e
      have := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      subst this
      rfl
    exact ((Br_finite relF hfin t).preimage hinj.injOn).subset fun m hm =>
      pTerm_ne_mem_Br relF Λ hm
  obtain ⟨prods', hprods'⟩ : ∃ prods' : ∀ (t : FlowTriple P) (k : ℕ),
      MiddleIndexR t k →₀ (relF.obj t).X (deg t + 1),
      ∀ t k m, prods' t k m = pTerm relF Λ t k ⟨_, m.2⟩ :=
    ⟨fun t k => Finsupp.ofSupportFinite _ (hfinsupp t k), fun _ _ _ => rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Resolution.ChainSystemData relF FreeResolution.cochainDegree,
      c'.chain = Λ := by
    refine ⟨{
      chain := Λ
      products := prods'
      products_mem := fun t k m hm => ?_
      faces := fun t j => fTerm relF Λ t j
      faces_mem := fun t j h => dif_neg h
      boundary := fun t => ?_
      products_eq := fun hd t k q hl hr => ?_
      faces_eq := fun hd t k h0 hn => ?_ }, rfl⟩
    · have hne : pTerm relF Λ t k ⟨_, m.2⟩ ≠ 0 := by
        have := Finsupp.mem_support_iff.1 hm
        rwa [hprods' t k m] at this
      have hv := (pTerm_ne relF Λ hne).1
      exact ⟨hv.left, hv.right⟩
    · refine (main t).1.1.trans (sys_eq_bdry relF Λ t (prods' t) _ (fun k _ m => ?_)
        (fun j _ => rfl)).symm
      exact hprods' t k m
    · have e' := pTerm_datum relF Λ (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t _ _)
        (hd.prod t k q hl hr)
      refine (hprods' t k _).trans (Eq.trans ?_ (e'.trans ?_))
      · rfl
      · rw [P2_apply]
        simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    · have e' := fTerm_datum relF Λ (⟨k, h0, hn, rfl⟩ : FaceDatum t _) (hd.face t k h0 hn)
      refine e'.trans ?_
      simp only [F1, FModuleData.faceMap, eqToHom_refl, Category.id_comp]
      rfl
  -- Boundary witnesses need only be chosen pointwise.
  have mu_ex : ∀ t : FlowTriple P, ∃ μ : (bdF.obj t).X (deg t + 1),
      dd1 (bdF.obj t) (deg t + 1) μ = 0 ∧
      dd1 (relF.obj t) (deg t) (Λ t) = ((bdArrow.app t).f (deg t + 1)).hom μ ∧
      ∀ h : F.X.Supp t, IsClass (bdArrow.app t) (deg t) (val t h) (sgn t • one ω t h) (Λ t) μ := by
    intro t
    by_cases h : F.X.Supp t
    · obtain ⟨μ, k1, k2, k3⟩ := (main t).1.2 h
      exact ⟨μ, k1, (main t).1.1.trans k2.symm, fun _ => k3⟩
    · refine ⟨0, by rw [map_zero], ?_, fun h' => absurd h' h⟩
      exact (zero_obj hsupp h _).trans (zero_obj hsupp h _).symm
  choose mu hmu using mu_ex
  refine ⟨c', mu, ?_⟩
  rw [hc']
  refine ⟨fun g t => ?_, fun t => (hmu t).1, fun t => (hmu t).2.1, fun t h => (hmu t).2.2 h,
    fun t h h0 => (main t).2 (fun _ y => h0 y)⟩
  show HEq (((relA g t).f (deg t)).hom (Λ t)) (Λ (F.gen.triple g t))
  rw [hΛequiv g t, gpush_apply]
  exact (cst_heq _ _).symm

end ImplicitAtlas.Full.EQ.MFChainInduct
