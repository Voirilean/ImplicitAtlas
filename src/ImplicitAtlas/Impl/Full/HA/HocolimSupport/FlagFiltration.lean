import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

noncomputable section
open CategoryTheory
open scoped Classical DirectSum
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration
namespace ImplicitAtlas.Impl.Full.HA.HocolimSupport
variable {R X S : Type} [CommRing R] [TopologicalSpace X] [PartialOrder S] [Fintype S]

abbrev AllFlag (S : Type) [PartialOrder S] [Fintype S] := Σ p : Fin (Fintype.card S), BarFlag S p.val

def flagKey (x : AllFlag S) : ℕ := x.1.val * Fintype.card (AllFlag S) + (Fintype.equivFin (AllFlag S) x).val

theorem flagKey_injective : Function.Injective (flagKey (S:=S)) := by
  intro x y h
  let N := Fintype.card (AllFlag S)
  have hdiv (z : AllFlag S) : flagKey z / N = z.1.val := by
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · change z.1.val * N + (Fintype.equivFin (AllFlag S) z).val < (z.1.val+1)*N
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (Fintype.equivFin (AllFlag S) z).isLt _
  have he : x.1.val = y.1.val := by rw [← hdiv x, ← hdiv y, h]
  apply (Fintype.equivFin (AllFlag S)).injective
  apply Fin.ext
  unfold flagKey at h
  rw [he] at h
  omega

local instance flagOrder : LinearOrder (AllFlag S) := LinearOrder.lift' flagKey flagKey_injective

def orderedFlags : Fin (Fintype.card (AllFlag S)) ≃o AllFlag S :=
  Fintype.orderIsoFinOfCardEq _ rfl

def flagArg (p : ℕ) (σ : BarFlag S p) : AllFlag S :=
  ⟨⟨p, by
    have := Fintype.card_le_of_injective σ σ.injective
    rw [Fintype.card_fin] at this
    omega⟩, σ⟩

def rankFlag (p : ℕ) (σ : BarFlag S p) : Fin (Fintype.card (AllFlag S)) :=
  orderedFlags.symm (flagArg p σ)

theorem rankFlag_lt_of_length (p r : ℕ) (σ : BarFlag S p) (ρ : BarFlag S r) (h : p < r) :
    rankFlag p σ < rankFlag r ρ := by
  apply orderedFlags.symm.strictMono
  change flagKey (flagArg p σ) < flagKey (flagArg r ρ)
  let N := Fintype.card (AllFlag S)
  calc
    _ = p * N + (Fintype.equivFin (AllFlag S) (flagArg p σ)).val := rfl
    _ < (p+1) * N := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (Fintype.equivFin (AllFlag S) (flagArg p σ)).isLt _
    _ ≤ r * N := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem ordered_rank (p : ℕ) (σ : BarFlag S p) : orderedFlags (rankFlag p σ) = flagArg p σ :=
  orderedFlags.apply_symm_apply _

theorem rank_ordered (j : Fin (Fintype.card (AllFlag S))) :
    rankFlag (orderedFlags (S:=S) j).1.val (orderedFlags (S:=S) j).2 = j := by
  unfold rankFlag
  have he : flagArg (orderedFlags (S:=S) j).1.val (orderedFlags j).2 = orderedFlags j := by
    cases orderedFlags j
    rfl
  rw [he, orderedFlags.symm_apply_apply]

theorem rankFlag_injective (p : ℕ) : Function.Injective (rankFlag (S:=S) p) := by
  intro σ ρ h
  have he : flagArg p σ = flagArg p ρ := orderedFlags.symm.injective h
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

variable (F : KDiagram R X S)

def totalDVec (K : KSet X) (q : ℤ) (x : flagSum (diagramAt F K) q) : flagSum (diagramAt F K) (q+1) :=
  ((totalKDiagram F).obj K).d q (q+1) x

theorem totalDVec_eq (K : KSet X) (q : ℤ) (x : flagSum (diagramAt F K) q) :
    totalDVec F K q x = flagD (diagramAt F K) q x := by
  unfold totalDVec
  change (totalDiagram (diagramAt F K)).d q (q+1) x = _
  rw [totalDiagram_d]
  rfl

/-- Supported in precisely the first c flags of the actual ordered bar total. -/
def cutModule (c : ℕ) (K : KSet X) (q : ℤ) : Submodule R (flagSum (diagramAt F K) q) where
  carrier := {x | ∀ p (σ : BarFlag S p), c ≤ (rankFlag p σ).val → x p σ = 0}
  zero_mem' := by intro p σ h; rfl
  add_mem' := by
    intro x y hx hy p σ h
    change x p σ + y p σ = 0
    rw [hx p σ h,hy p σ h,add_zero]
  smul_mem' := by
    intro a x hx p σ h
    change a • x p σ = 0
    rw [hx p σ h,smul_zero]

theorem cut_d_mem (c : ℕ) (K : KSet X) (q : ℤ)
    (x : flagSum (diagramAt F K) q) (hx : x ∈ cutModule F c K q) :
    ((totalKDiagram F).obj K).d q (q+1) x ∈ cutModule F c K (q+1) := by
  intro p σ h
  change totalDVec F K q x p σ = 0
  rw [totalDVec_eq]
  rw [flagD_component,DirectSum.add_apply,DirectSum.smul_apply,flagInternal_apply,
    hx p σ h,map_zero,smul_zero,add_zero,flagHStep_component,flagHorizontal_apply]
  have hz : ∀ ρ : BarFlag S (p+1), x (p+1) ρ = 0 := fun ρ => hx (p+1) ρ
    (h.trans (Nat.le_of_lt (rankFlag_lt_of_length p (p+1) σ ρ (Nat.lt_succ_self p))))
  simp only [hz,map_zero,DirectSum.zero_apply,smul_zero,Finset.sum_const_zero,castX_zero]

theorem cut_res_mem (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) (q : ℤ)
    (x : flagSum (diagramAt F K) q) (hx : x ∈ cutModule F c K q) :
    ((totalKDiagram F).res K L h).f q x ∈ cutModule F c L q := by
  intro p σ hp
  change flagSumMap (diagramHomAt F h) q x p σ = 0
  rw [flagSumMap_component,flagColumnMap_apply,hx p σ hp,map_zero]

def cutDiff (c : ℕ) (K : KSet X) (q : ℤ) : cutModule F c K q →ₗ[R] cutModule F c K (q+1) where
  toFun x := ⟨((totalKDiagram F).obj K).d q (q+1) x.val, cut_d_mem F c K q x.val x.property⟩
  map_add' x y := Subtype.ext (map_add (((totalKDiagram F).obj K).d q (q+1)).hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (((totalKDiagram F).obj K).d q (q+1)).hom a x.val)

def cutAt (c : ℕ) (K : KSet X) : ComplexOf R :=
  CochainComplex.of (fun q => ModuleCat.of R (cutModule F c K q))
    (fun q => ModuleCat.ofHom (cutDiff F c K q)) (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ((totalKDiagram F).obj K).d (q+1) (q+1+1) (((totalKDiagram F).obj K).d q (q+1) x.val) = 0
      exact congrArg (fun u : ((totalKDiagram F).obj K).X q ⟶ ((totalKDiagram F).obj K).X (q+1+1) => u x.val)
        (((totalKDiagram F).obj K).d_comp_d q (q+1) (q+1+1)))

theorem cutAt_d (c : ℕ) (K : KSet X) (q : ℤ) :
    (cutAt F c K).d q (q+1) = ModuleCat.ofHom (cutDiff F c K q) := CochainComplex.of_d _ _ _ q

def cutResLin (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) (q : ℤ) :
    cutModule F c K q →ₗ[R] cutModule F c L q where
  toFun x := ⟨((totalKDiagram F).res K L h).f q x.val,cut_res_mem F c K L h q x.val x.property⟩
  map_add' x y := Subtype.ext (map_add (((totalKDiagram F).res K L h).f q).hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (((totalKDiagram F).res K L h).f q).hom a x.val)

def cutRes (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) : cutAt F c K ⟶ cutAt F c L where
  f q := ModuleCat.ofHom (cutResLin F c K L h q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst j
    rw [cutAt_d,cutAt_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : ((totalKDiagram F).obj K).X i ⟶ ((totalKDiagram F).obj L).X (i+1) => u x.val)
      (((totalKDiagram F).res K L h).comm i (i+1))

def cut (c : ℕ) : KComplex R X where
  obj K := cutAt F c K
  res K L h := cutRes F c K L h
  res_id K := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : (totalKDiagram F).obj K ⟶ (totalKDiagram F).obj K => u.f q x.val) ((totalKDiagram F).res_id K)
  res_comp K L M h g := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : (totalKDiagram F).obj K ⟶ (totalKDiagram F).obj M => u.f q x.val) ((totalKDiagram F).res_comp K L M h g)

def inclLin (c d : ℕ) (h : c ≤ d) (K : KSet X) (q : ℤ) :
    cutModule F c K q →ₗ[R] cutModule F d K q where
  toFun x := ⟨x.val, fun p σ hp => x.property p σ (h.trans hp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutIncl (c d : ℕ) (h : c ≤ d) : KArrow (cut F c) (cut F d) where
  app K := {
    f q := ModuleCat.ofHom (inclLin F c d h K q)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (cutAt F d K).d i (i+1) = (cutAt F c K).d i (i+1) ≫ _
      rw [cutAt_d,cutAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- Inclusion into the original total, rather than an isomorphic replacement. -/
def toTotal (c : ℕ) : KArrow (cut F c) (totalKDiagram F) where
  app K := {
    f q := ModuleCat.ofHom (cutModule F c K q).subtype
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ ((totalKDiagram F).obj K).d i (i+1) = (cutAt F c K).d i (i+1) ≫ _
      rw [cutAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl


private theorem pos_shiftSign (p : ℕ) : shiftSign R (p:ℤ) = (-1:R)^p := by
  induction p with
  | zero => simp [shiftSign,parityOf]
  | succ p ih =>
    rw [show ((p+1 : ℕ):ℤ) = (p:ℤ)+1 by omega,
      ← ImplicitAtlas.Full.GA.shiftSign_mul, ih, shiftSign_one, pow_succ]

def intervalFlag (p : ℕ) (σ : BarFlag S p) : KComplex R X :=
  F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

theorem cutTop_d (p : ℕ) (σ : BarFlag S p) (K : KSet X) (q : ℤ)
    (x : cutModule F ((rankFlag p σ).val+1) K q) :
    totalDVec F K q x.val p σ =
      ((-1:R)^p) • ((intervalFlag F p σ).obj K).d (q+(p:ℤ)) (q+1+(p:ℤ)) (x.val p σ) := by
  have hz : x.val (p+1) = 0 := by
    apply column_ext (diagramAt F K)
    intro ρ
    rw [DirectSum.zero_apply]
    exact x.property _ ρ (rankFlag_lt_of_length p (p+1) σ ρ (Nat.lt_succ_self p))
  rw [totalDVec_eq]
  rw [flagD_component,DirectSum.add_apply,DirectSum.smul_apply,flagInternal_apply,hz,map_zero,DirectSum.zero_apply,zero_add]
  rfl

def projLin (p : ℕ) (σ : BarFlag S p) (K : KSet X) (q : ℤ) :
    cutModule F ((rankFlag p σ).val+1) K q →ₗ[R] ↥(((objectwiseShift (intervalFlag F p σ) (p:ℤ)).obj K).X q) where
  toFun x := x.val p σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutProj (p : ℕ) (σ : BarFlag S p) :
    KArrow (cut F ((rankFlag p σ).val+1)) (objectwiseShift (intervalFlag F p σ) (p:ℤ)) where
  app K := {
    f q := ModuleCat.ofHom (projLin F p σ K q)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (shiftComplex ((intervalFlag F p σ).obj K) (p:ℤ)).d i (i+1) =
        (cutAt F ((rankFlag p σ).val+1) K).d i (i+1) ≫ _
      rw [shiftComplex_d,cutAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change shiftSign R (p:ℤ) • ((intervalFlag F p σ).obj K).d (i+(p:ℤ)) (i+1+(p:ℤ)) (x.val p σ) =
        totalDVec F K i x.val p σ
      rw [cutTop_d,pos_shiftSign] }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change flagSumMap (diagramHomAt F hKL) q x.val p σ =
      ((intervalFlag F p σ).res K L hKL).f (q+(p:ℤ)) (x.val p σ)
    rw [flagSumMap_component,flagColumnMap_apply]
    rfl

/-- A coordinate vector provides the actual surjectivity witness for each quotient. -/
def oneFlag (p : ℕ) (σ : BarFlag S p) (K : KSet X) (q : ℤ) (z : ((intervalFlag F p σ).obj K).X (q+(p:ℤ))) :
    flagSum (diagramAt F K) q := flagSumIn (diagramAt F K) p q (flagIn (diagramAt F K) p (q+(p:ℤ)) σ z)

theorem oneFlag_self (p : ℕ) (σ : BarFlag S p) (K : KSet X) (q : ℤ)
    (z : ((intervalFlag F p σ).obj K).X (q+(p:ℤ))) : oneFlag F p σ K q z p σ = z := by
  unfold oneFlag
  rw [total_component,flagIn_self]

theorem oneFlag_supported (p : ℕ) (σ : BarFlag S p) (K : KSet X) (q : ℤ)
    (z : ((intervalFlag F p σ).obj K).X (q+(p:ℤ))) :
    oneFlag F p σ K q z ∈ cutModule F ((rankFlag p σ).val+1) K q := by
  intro r ρ hr
  change oneFlag F p σ K q z r ρ = 0
  by_cases h : r = p
  · subst r
    have hn : σ ≠ ρ := by intro e; subst ρ; omega
    unfold oneFlag
    rw [total_component,flagIn_ne _ _ _ _ _ hn]
  · unfold oneFlag
    rw [total_component_ne _ _ _ _ (Ne.symm h),DirectSum.zero_apply]

theorem sameRank_length {p r : ℕ} (σ : BarFlag S p) (ρ : BarFlag S r)
    (h : rankFlag p σ = rankFlag r ρ) : p = r := by
  exact congrArg (fun x : AllFlag S => x.1.val) (orderedFlags.symm.injective h)

theorem exactCut (p : ℕ) (σ : BarFlag S p) :
    kShortExact (cutIncl F (rankFlag p σ).val ((rankFlag p σ).val+1) (Nat.le_succ _)) (cutProj F p σ) := by
  intro K q
  refine ⟨?_,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : cutModule F ((rankFlag p σ).val+1) K q => z.val) h
  · intro x
    change x.val p σ = 0 ↔ ∃ y : cutModule F (rankFlag p σ).val K q,
      inclLin F (rankFlag p σ).val ((rankFlag p σ).val+1) (Nat.le_succ _) K q y = x
    constructor
    · intro hx
      refine ⟨⟨x.val,?_⟩,rfl⟩
      intro r ρ hr
      rcases eq_or_lt_of_le hr with he | hl
      · have hre : rankFlag p σ = rankFlag r ρ := Fin.ext he
        have hpr := sameRank_length σ ρ hre
        subst r
        have hσρ := rankFlag_injective p hre
        subst ρ
        exact hx
      · exact x.property _ ρ hl
    · rintro ⟨y,rfl⟩
      exact y.property p σ le_rfl
  · intro z
    exact ⟨⟨oneFlag F p σ K q z,oneFlag_supported F p σ K q z⟩,oneFlag_self F p σ K q z⟩

/-- A cutoff beyond the final rank contains all actual flags. -/
def fullLiftLin (c : ℕ) (hc : Fintype.card (AllFlag S) ≤ c) (K : KSet X) (q : ℤ) :
    ↥(((totalKDiagram F).obj K).X q) →ₗ[R] cutModule F c K q where
  toFun x := ⟨x,fun p σ hp => False.elim (Nat.not_lt_of_ge (hc.trans hp) (rankFlag p σ).isLt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fromTotal (c : ℕ) (hc : Fintype.card (AllFlag S) ≤ c) : KArrow (totalKDiagram F) (cut F c) where
  app K := {
    f q := ModuleCat.ofHom (fullLiftLin F c hc K q)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (cutAt F c K).d i (i+1) = ((totalKDiagram F).obj K).d i (i+1) ≫ _
      rw [cutAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

def lastProj (p : ℕ) (σ : BarFlag S p) (h : Fintype.card (AllFlag S) ≤ (rankFlag p σ).val+1) :
    KArrow (totalKDiagram F) (objectwiseShift (intervalFlag F p σ) (p:ℤ)) :=
  KArrow.comp (fromTotal F _ h) (cutProj F p σ)

theorem exactLast (p : ℕ) (σ : BarFlag S p) (h : Fintype.card (AllFlag S) ≤ (rankFlag p σ).val+1) :
    kShortExact (toTotal F (rankFlag p σ).val) (lastProj F p σ h) := by
  intro K q
  have he := exactCut F p σ K q
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    exact Subtype.ext hxy
  · intro x
    change (fullLiftLin F _ h K q x).val p σ = 0 ↔ ∃ y : cutModule F (rankFlag p σ).val K q, y.val = x
    constructor
    · intro hx
      have hx' : ((cutProj F p σ).app K).f q (fullLiftLin F _ h K q x) = 0 := hx
      obtain ⟨y,hy⟩ := (he.2.1 (fullLiftLin F _ h K q x)).mp hx'
      exact ⟨y,congrArg (fun z : cutModule F ((rankFlag p σ).val+1) K q => z.val) hy⟩
    · rintro ⟨y,rfl⟩
      exact y.property p σ le_rfl
  · intro z
    obtain ⟨x,hx⟩ := he.2.2 z
    exact ⟨x.val,hx⟩

abbrev countFlags (S : Type) [PartialOrder S] [Fintype S] := Fintype.card (AllFlag S)

def stage (k : Fin (countFlags S+1)) : KComplex R X :=
  if k.val = countFlags S then totalKDiagram F else cut F k.val

def graded (j : Fin (countFlags S)) : KComplex R X :=
  objectwiseShift (intervalFlag F (orderedFlags (S:=S) j).1.val (orderedFlags j).2) ((orderedFlags (S:=S) j).1.val:ℤ)

private theorem step_of_eq {A B C A' B' C' : KComplex R X}
    (hA : A = A') (hB : B = B') (hC : C = C')
    (h : ∃ u : KArrow A' B', ∃ v : KArrow B' C', kShortExact u v) :
    ∃ u : KArrow A B, ∃ v : KArrow B C, kShortExact u v := by
  cases hA; cases hB; cases hC; exact h

theorem stage_step (j : Fin (countFlags S)) :
    ∃ u : KArrow (stage F j.castSucc) (stage F j.succ),
      ∃ v : KArrow (stage F j.succ) (graded F j), kShortExact u v := by
  let p := (orderedFlags (S:=S) j).1.val
  let σ : BarFlag S p := (orderedFlags (S:=S) j).2
  have hj : (rankFlag p σ).val = j.val := congrArg Fin.val (rank_ordered j)
  have h0 : j.castSucc.val ≠ countFlags S := j.isLt.ne
  have e0 : stage F j.castSucc = cut F (rankFlag p σ).val := by rw [stage,if_neg h0,hj]; rfl
  have eg : graded F j = objectwiseShift (intervalFlag F p σ) (p:ℤ) := rfl
  by_cases h1 : j.succ.val = countFlags S
  · have e1 : stage F j.succ = totalKDiagram F := by rw [stage,if_pos h1]
    have hlast : countFlags S ≤ (rankFlag p σ).val+1 := by rw [hj]; exact h1.symm.le
    exact step_of_eq e0 e1 eg ⟨toTotal F _,lastProj F p σ hlast,exactLast F p σ hlast⟩
  · have e1 : stage F j.succ = cut F ((rankFlag p σ).val+1) := by rw [stage,if_neg h1,hj]; rfl
    exact step_of_eq e0 e1 eg ⟨cutIncl F _ _ (Nat.le_succ _),cutProj F p σ,exactCut F p σ⟩

theorem stage_zero (K : KSet X) (q : ℤ) : Subsingleton ↥(((stage F 0).obj K).X q) := by
  by_cases h : countFlags S = 0
  · have h0 : (0 : Fin (countFlags S+1)).val = countFlags S := h.symm
    rw [stage,if_pos h0]
    change Subsingleton (flagSum (diagramAt F K) q)
    refine ⟨fun x y => total_ext _ _ (fun p => column_ext _ _ _ (fun σ => ?_))⟩
    have hlt := (rankFlag p σ).isLt
    change countFlags S = 0 at h
    change (rankFlag p σ).val < countFlags S at hlt
    rw [h] at hlt
    omega
  · have h0 : (0 : Fin (countFlags S+1)).val ≠ countFlags S := Ne.symm h
    rw [stage,if_neg h0]
    change Subsingleton (cutModule F 0 K q)
    refine ⟨fun x y => Subtype.ext (total_ext _ _ (fun p => column_ext _ _ _ (fun σ => ?_)))⟩
    exact (x.property p σ (Nat.zero_le _)).trans (y.property p σ (Nat.zero_le _)).symm

def actualFlagFiltration : KFiltration (totalKDiagram F) (countFlags S) where
  stage := stage F
  start := stage_zero F
  finish := by simp [stage]
  graded := graded F
  inc j := (stage_step F j).choose
  proj j := (stage_step F j).choose_spec.choose
  exactStep j := (stage_step F j).choose_spec.choose_spec

theorem bar_flag_filtration :
    ∀ (R X S : Type) [CommRing R] [TopologicalSpace X] [PartialOrder S] [Fintype S], ∀ (F : KDiagram R X S),
      ∃ (n : ℕ) (P : KFiltration (totalKDiagram F) n), ∀ j : Fin n, ∃ (p : ℕ) (σ : BarFlag S p),
        P.graded j = objectwiseShift (F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))) (p : ℤ) := by
  intro R X S _ _ _ _ F
  exact ⟨countFlags S,actualFlagFiltration F,fun j => ⟨_,(orderedFlags (S:=S) j).2,rfl⟩⟩

end ImplicitAtlas.Impl.Full.HA.HocolimSupport
