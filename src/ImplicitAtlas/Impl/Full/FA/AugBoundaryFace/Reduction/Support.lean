import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Closed

/-! Pardon (7.3.7) and (7.5.1): support and closure of the face term. -/
open CategoryTheory
open scoped DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugBoundaryProd

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000

/-- The face map transports support along the inclusion of face strata. -/
theorem faceMap_supp (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (U : c.F.X.Strata X → Prop) (n : ℤ) {x : (augRel (c.coh X)).X n}
    (hx : (x : flagSum (relDiag (c.coh X)) n) ∈ Supp (relDiag (c.coh X)) U n) :
    (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f n).hom x :
      flagSum (bdDiag (c.coh T)) (n - -1)) ∈
      Supp (bdDiag (c.coh T)) (fun y => ∃ a, U a ∧ y = faceStratum c.F.X d a) (n - -1) := by
  have h3 := flagSumMap_supp (faceHom (c.faces d).face (c.coh X) (c.coh T)) U n hx
  have h4 := reindexSum_supp (R := c.R) (faceStratum c.F.X d)
    (faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d)
    (shiftDiagram (-1) (bdDiag (c.coh T))) U
    (fun y => ∃ a, U a ∧ y = faceStratum c.F.X d a)
    (fun a ha => ⟨a, ha, rfl⟩) n h3
  have h5 := flagShift_supp (R := c.R) (F := shiftDiagram (-1) (bdDiag (c.coh T)))
    (G := bdDiag (c.coh T)) (- -1)
    (fun a b h m m' _ => castX ((bdDiag (c.coh T)).obj a b h) (show m - -1 = m' by omega))
    n (n - -1) (by omega) _ h4
  unfold faceMap
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact h5

/-- Closure modulo the frontier on the face, with the original boundary witness ν. -/
theorem faceClosed :
  ∀ (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X) (hT : c.F.X.Supp T)
    (hX : c.F.X.Supp X)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μX : (augBd (c.coh X)).X 1) (xX : (augRel (c.coh X)).X 0),
    c.IsBasicClass X hX μX xX →
    ∀ (ν : flagSum (c.below X hX) (0 + 1)), c.incl X hX (0 + 1) ν = μX →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f = ((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom xX →
    ∀ hs : faceStratum c.F.X d (c.top X hX) ≠ c.top T hT,
      let s : {a : c.F.X.Strata T // a ≠ c.top T hT} :=
        ⟨faceStratum c.F.X d (c.top X hX), hs⟩
      ∃ e, resInr (c.below T hT) (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1 + 1)
        (flagD (c.below T hT) (0 + 1) (κ₀ + SystemLift.eps T d.k.val • f)) =
        inclSum (restrictDiagram (c.below T hT) (inP (fun x => x ≤ s)))
          (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) e := by
  intro c T X d hT hX μ₀ x₀ _ μX xX h₁ ν hν κ₀ hκ w _ f hf hs
  dsimp only
  let V := {a : c.F.X.Strata T // a ≠ c.top T hT}
  let s : V := ⟨faceStratum c.F.X d (c.top X hX), hs⟩
  let P : V → Prop := fun x => x ≤ s
  have hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a := fun _ _ h h' => h.trans h'
  have hdx : ((((augRel (c.coh X)).d 0 1).hom xX) : flagSum (relDiag (c.coh X)) 1) ∈
      Supp (relDiag (c.coh X)) (fun a : c.F.X.Strata X => a ≠ c.top X hX) 1 := by
    rw [h₁.2.1, ← hν]
    exact augArrow_incl_mem_supp c hX ν
  let W : c.F.X.Strata T → Prop := fun x => ∃ a, a ≠ c.top X hX ∧ x = faceStratum c.F.X d a
  have hWmem : (((augBd (c.coh T)).d (0 - -1) (1 - -1)).hom
      (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom xX)) ∈
      Supp (bdDiag (c.coh T)) W (1 - -1) := by
    rw [shift_comm (-1) (faceMap (c.faces d).face (c.coh X) (c.coh T)) 0 1 xX]
    exact faceMap_supp c d _ 1 hdx
  -- The support of `flagD f`.
  have hzbig : c.incl T hT 2 (flagD (c.below T hT) 1 f) ∈
      Supp (bdDiag (c.coh T)) W 2 := by
    have heq : c.incl T hT 2 (flagD (c.below T hT) 1 f) =
        flagD (bdDiag (c.coh T)) 1 (c.incl T hT 1 f) := by
      rw [inclSum_flagD (bdDiag (c.coh T)) (belowTop (c.top T hT)) 1 f]
      rfl
    have hf1 : c.incl T hT 1 f =
        ((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom xX := by
      simpa using hf
    rw [heq, hf1]
    simpa [totalDiagram_d] using hWmem
  have hWP : ∀ a : c.F.X.Strata T, W a → a ≠ c.top T hT := by
    rintro x ⟨a, -, rfl⟩ hx
    have hc := AugmentedFlow.codim_faceStratum (D := c.F.toFlowCategoryDiagram) d a
    rw [hx, c.codim_top T hT] at hc
    omega
  have hP0 : ∀ ⦃a b : c.F.X.Strata T⦄, a ≤ b → b ≠ c.top T hT → a ≠ c.top T hT := by
    intro a b hab hb ha
    exact hb (le_antisymm (FModule.Strata.le_top c.F.X T hT b) (ha.symm ▸ hab))
  -- Reflecting the support below the top stratum.
  have hz : flagD (c.below T hT) 1 f ∈
      Supp (c.below T hT) (fun a : V => W a.1) 2 := by
    have h := resInr_mem_supp_of_mem_supp (R := c.R) (F := bdDiag (c.coh T))
      (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 W hWP 2 hzbig
    have hrew : resInr (bdDiag (c.coh T)) (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 2
        (c.incl T hT 2 (flagD (c.below T hT) 1 f)) = flagD (c.below T hT) 1 f := by
      simpa [GeomContext.incl, GeomContext.below, inP, belowTop] using
        resInr_inclSum (R := c.R) (F := bdDiag (c.coh T))
          (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 2 (flagD (c.below T hT) 1 f)
    rw [hrew] at h
    exact h
  -- Each stratum in `W` is a frontier stratum for `P`.
  have hWfront : ∀ x : V, W x.1 → Frontier P x := by
    rintro x ⟨a, ha, hface⟩
    have hle : P x := by
      show x.1 ≤ s.1
      rw [hface]
      exact faceStratum_mono c.F.X d (FModule.Strata.le_top c.F.X X hX a)
    have hxs : x ≠ s := by
      intro hx
      have h1 : faceStratum c.F.X d a = faceStratum c.F.X d (c.top X hX) :=
        hface.symm.trans (congrArg Subtype.val hx)
      exact (faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d
        (lt_of_le_of_ne (FModule.Strata.le_top c.F.X X hX a) ha)).ne h1
    obtain ⟨v, hv, hlt⟩ := frontier_of_ne (h := hT) s x hle hxs
    exact ⟨hle, v, hv, hlt⟩
  have hWP' : ∀ x : V, W x.1 → P x := fun x hx => (hWfront x hx).1
  -- Residue on the closed stratum below `s`.
  have hy : resInr (c.below T hT) P hP 2 (flagD (c.below T hT) 1 f) ∈
      Supp (restrictDiagram (c.below T hT) (inP P))
        (fun a : {a : V // P a} => W a.1.1) 2 :=
    resInr_mem_supp_of_mem_supp (R := c.R) (F := c.below T hT) P hP
      (fun a : V => W a.1) hWP' 2 hz
  have hUfront : ∀ a : {a : V // P a}, (fun a : {a : V // P a} => W a.1.1) a →
      ∃ t : {a : V // Frontier P a}, frontierInP P t = a := by
    intro a ha
    have hfr : Frontier P a.1 := hWfront a.1 ha
    exact ⟨⟨a.1, hfr⟩, rfl⟩
  obtain ⟨e', he'⟩ := mem_range_inclSum_of_supp (R := c.R)
    (F := restrictDiagram (c.below T hT) (inP P)) (frontierInP P)
    (fun a : {a : V // P a} => W a.1.1) hUfront 2 hy
  refine ⟨SystemLift.eps T d.k.val • e', ?_⟩
  have hκ1 : flagD (c.below T hT) 1 κ₀ = 0 := by simpa using hκ
  change resInr (c.below T hT) P hP 2 (flagD (c.below T hT) 1
      (κ₀ + SystemLift.eps T d.k.val • f)) =
    inclSum (restrictDiagram (c.below T hT) (inP P)) (frontierInP P) 2
      (SystemLift.eps T d.k.val • e')
  rw [map_add, map_zsmul, hκ1, zero_add, map_zsmul, map_zsmul, he']

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

