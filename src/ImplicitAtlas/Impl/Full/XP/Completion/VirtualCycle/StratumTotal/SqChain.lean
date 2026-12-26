import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.LowProjChain

/-!
# The image of a slice family in the virtual cochains of a closed stratum

For a stratum `s₀` the cochain map `C_vir(K, S) → C_vir(K ∩ X_{≤ s₀})` sends the total cycle of
a slice family to the diagonal vertex: the component of `s₀` in the relative part and the
components of its codimension one faces in the boundary part.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct DirectSum Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

theorem sum_dite_subtype {α M : Type} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    {_h : DecidablePred P} (f : ∀ a, P a → M) :
    (∑ a, if h : P a then f a h else 0) = ∑ a : {a // P a}, f a.1 a.2 := by
  have e : ∑ a ∈ Finset.univ.filter P, (if h : P a then f a h else 0) =
      ∑ a : {a // P a}, f a.1 a.2 :=
    (Finset.sum_subtype _ (by simp) (fun a => if h : P a then f a h else 0)).trans
      (Finset.sum_congr rfl fun a _ => dif_pos a.2)
  rw [← e, Finset.sum_filter_of_ne]
  intro a _ ha
  by_contra h
  exact ha (dif_neg h)

theorem vertexInclAux_injective {R T : Type} [CommRing R] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R T) (s : T) (q : ℤ) : Function.Injective (HA.vertexInclAux F s q) := by
  intro a b hab
  have h1 := DFinsupp.single_injective hab
  have h2 := DFinsupp.single_injective h1
  have key : ∀ (m : ℤ) (e : q = m) (a b : (HA.flagValue F (HA.vertexFlag s)).X q),
      HA.castX (HA.flagValue F (HA.vertexFlag s)) e a =
        HA.castX (HA.flagValue F (HA.vertexFlag s)) e b → a = b := by
    intro m e a b h
    subst e
    exact h
  exact key _ _ a b h2

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-! ## Charts below a stratum -/

/-- Below `s₀` there is a stratum of one dimension more above every stratum which is not a face
of codimension one. -/
theorem chart_above_closed (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {t s₀ : S} (hs : SA.chartLevel J p = t)
    (ht : t < s₀) (hd' : SA.baseStrata.dim t < SA.baseStrata.dim s₀ - 1) :
    ∃ u : S, u < s₀ ∧ t < u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1 := by
  obtain ⟨M, _, τ, q, hτ, hb, hd, hq⟩ := chart_model_bd SA J p hp
  have hqt : τ.level q = t := hq.trans hs
  have hq0 : τ.level q ≤ s₀ := hqt ▸ ht.le
  let σ := τ.restrictClosed s₀
  have hσ : IsCellLike σ (τ.dim s₀) := cellLike_restrictClosed τ _ s₀ hτ
  let q1 : closedStratum τ s₀ := ⟨q, hq0⟩
  let t1 : {u : S // u ≤ s₀} := ⟨t, ht.le⟩
  have hq1l : σ.level q1 = t1 := Subtype.ext hqt
  have ht1 : t1 ∈ σ.boundary := show t < s₀ from ht
  have hq1b : q1 ∈ boundarySet σ := show σ.level q1 ∈ σ.boundary by rw [hq1l]; exact ht1
  let σ2 := σ.restrictBoundary
  have hσ2 : IsCellLike σ2 (τ.dim s₀ - 1) := cellLike_restrictBoundary σ _ hσ
  let q2 : boundarySet σ := ⟨q1, hq1b⟩
  let t2 : σ.boundary := ⟨t1, ht1⟩
  have hq2 : σ2.level q2 = t2 := Subtype.ext hq1l
  have hn : τ.dim s₀ - 1 = σ2.dim t2 +
      ((SA.baseStrata.dim s₀ - 1 - SA.baseStrata.dim t - 1).toNat : ℕ) + 1 := by
    show τ.dim s₀ - 1 = τ.dim t + _ + 1
    rw [hd, hd]
    omega
  obtain ⟨u, hu, hud⟩ := exists_above _ _ _ σ2 (τ.dim s₀ - 1) hσ2 t2 q2 hq2 hn
  refine ⟨u.val.val, u.property, hu, ?_⟩
  have e : τ.dim u.val.val = τ.dim t + 1 := hud
  rw [hd, hd] at e
  omega

variable (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)
  (h : GA.UnitsAt SA.atlas.lab R) (s₀ : S)

/-! ## The slice of a face inside the boundary of the slice of `s₀` -/

/-- The slice of a lower stratum in the boundary of the slice of `s₀`. -/
def sliceBdyS {t : S} (hts : t < s₀) :
    C(slS SA hv I t, BoundarySliceSpace (closedAtlas SA hv s₀) I) where
  toFun p := (⟨(sliceIncl SA hv I hts.le p).1,
    show SA.chartLevel I p.1.val.val < s₀ from lt_of_le_of_lt p.1.val.property hts⟩,
    (sliceIncl SA hv I hts.le p).2)
  continuous_toFun := Continuous.prod_mk
    (Continuous.subtype_mk (continuous_fst.comp (sliceIncl SA hv I hts.le).continuous) _)
    (continuous_snd.comp (sliceIncl SA hv I hts.le).continuous)

def rawSliceBdyS {t : S} (hts : t < s₀) :
    HA.singularPair R (sliceSupport (closedAtlas SA hv t) I (closedK SA K t))ᶜ ⟶
      HA.singularPair R
        (boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K s₀))ᶜ :=
  HA.pairMap R _ _ (sliceBdyS SA hv I s₀ hts)
    (fun p hp hq => hp ((mem_sliceSupport_incl SA hv I K hts.le p).1 hq))

theorem rawSliceBdyS_equivariant {t : S} (hts : t < s₀)
    (g : GA.Gamma SA.atlas.lab Finset.univ) :
    sliceChainAct (closedAtlas SA hv t) R I (closedK SA K t) g ≫
        rawSliceBdyS SA hv I R K s₀ hts =
      rawSliceBdyS SA hv I R K s₀ hts ≫
        boundarySliceChainAct (closedAtlas SA hv s₀) R I (closedK SA K s₀) g := by
  unfold rawSliceBdyS sliceChainAct boundarySliceChainAct
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => rfl

def slBdyS {t : S} (hts : t < s₀) :
    sliceChains (closedAtlas SA hv t) R I (closedK SA K t) ⟶
      boundarySliceChains (closedAtlas SA hv s₀) R I (closedK SA K s₀) :=
  fixedMap R SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t) R I (closedK SA K t))
    _ (boundarySliceChainAct (closedAtlas SA hv s₀) R I (closedK SA K s₀))
    (rawSliceBdyS SA hv I R K s₀ hts) (rawSliceBdyS_equivariant SA hv I R K s₀ hts)

theorem slBdyS_slice {t : S} (hts : t < s₀) :
    slBdyS SA hv I R K s₀ hts ≫
        boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K s₀) =
      sliceChainMap (closedAtlas SA hv t) R I (closedK SA K t) ≫
        fixStratumBdy SA hv hts I I R K := by
  unfold slBdyS boundarySliceChainMap sliceChainMap fixStratumBdy
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawSliceBdyS boundarySliceRawMap sliceRawMap rawStratumBdy
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => rfl

/-! ## The diagonal vertex -/

/-- The regraded boundary slice cochains of `s₀`. -/
abbrev bdyCS : ComplexOf R :=
  (HA.regradeFunctor R (sdeg SA s₀)).obj
    (boundarySliceChains (closedAtlas SA hv s₀) R I (closedK SA K s₀))

def bdyToVertexS : bdyCS SA hv I R K s₀ ⟶
    (boundaryK (closedAtlas SA hv s₀) R I I).obj (closedK SA K s₀) :=
  (HA.regradeFunctor R (sdeg SA s₀)).map
    (boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K s₀))

/-- The pushforward of a face into the boundary of `s₀` on slice cochains. -/
def bdyS {t : S} (hts : t < s₀) (hd : SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1) :
    (sliceC SA hv I R K t).X 0 →ₗ[R] (bdyCS SA hv I R K s₀).X (0+1) :=
  regradeShift (fun i => ((slBdyS SA hv I R K s₀ hts).f i).hom) (sdeg SA t) (sdeg SA s₀) 0 (0+1)
    (by unfold sdeg; omega)

def absPairS : (((boundaryK (closedAtlas SA hv s₀) R I I).obj (closedK SA K s₀)).X (0+1) ×
      ((partialRel (closedAtlas SA hv s₀) R I I).obj (closedK SA K s₀)).X 0) →ₗ[R]
    ((absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)).obj I I le_rfl).X 0 where
  toFun p := p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lowBdyOp_vertex {t : S} (hts : t < s₀)
    (hd : SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1) (g : (sliceC SA hv I R K t).X 0) :
    lowBdyOp SA hv R h K hts hd 0
      (HA.vertexInclAux (stratumDiagram SA hv R h K t) I 0
        ((sliceToVertex SA hv I R K t).f 0 g)) =
    HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I 0
      (absPairS SA hv I R K h s₀
        ((bdyToVertexS SA hv I R K s₀).f (0+1) (bdyS SA hv I R K s₀ hts hd g), 0)) := by
  unfold lowBdyOp
  erw [flagShift_vertex]
  refine congrArg _ ?_
  have n := regradeShift_natural (fun i => ((slBdyS SA hv I R K s₀ hts).f i).hom)
    (fun i => ((fixStratumBdy SA hv hts I I R K).f i).hom)
    (sliceChainMap (closedAtlas SA hv t) R I (closedK SA K t))
    (boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K s₀))
    (fun i x => ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.f i) (slBdyS_slice SA hv I R K s₀ hts)) x)
    (sdeg SA t) (sdeg SA s₀) 0 (0+1) (by unfold sdeg; omega) g
  have e0 : HA.shiftSign R 0 = 1 := by
    simp [HA.shiftSign, HA.parityOf]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [e0, one_smul]
  exact congrArg (LinearMap.inl R _ _) n.symm

/-! ## The image of the family -/

/-- The boundary component of the image of a family. -/
def projAS (w : ∀ s, (sliceC SA hv I R K s).X 0) : (bdyCS SA hv I R K s₀).X (0+1) :=
  ∑ t : {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1},
    ((cc SA t.1 s₀ : ℤ) : R) • bdyS SA hv I R K s₀
      (lt_of_le_of_ne t.2.1 (by
        intro e
        have h2 := t.2.2
        rw [e] at h2
        omega)) t.2.2 (w t.1)

/-- The image of the family in the diagonal vertex. -/
def pairS (w : ∀ s, (sliceC SA hv I R K s).X 0) :
    ((absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)).obj I I le_rfl).X 0 :=
  absPairS SA hv I R K h s₀
    ((bdyToVertexS SA hv I R K s₀).f (0+1) (projAS SA hv I R K s₀ w),
      (sliceToVertex SA hv I R K s₀).f 0 (w s₀))

/-- The coefficient of the image in the trivialization `lam` of `o_{s₀}`. -/
def lamUnit (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ) : R :=
  ((lam (lineGen SA s₀) : ℤ) : R)

theorem lamUnit_isUnit (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ) :
    IsUnit (lamUnit SA R s₀ lam) := by
  have key : lam (lineGen SA s₀) * lineTriv SA s₀ (lam.symm 1) = 1 := by
    have e : lam.symm 1 = (lineTriv SA s₀ (lam.symm 1)) • lineGen SA s₀ := by
      apply (lineTriv SA s₀).injective
      rw [map_zsmul, lineTriv_lineGen]
      simp
    have := congrArg lam e
    rw [lam.apply_symm_apply, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm] at this
    exact this.symm
  refine isUnit_of_mul_eq_one _ ((lineTriv SA s₀ (lam.symm 1) : ℤ) : R) ?_
  unfold lamUnit
  rw [← Int.cast_mul, key, Int.cast_one]

theorem lam_coboundary {t : S} (hts : t ≤ s₀)
    (hd : SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1)
    (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ) :
    ((lam (SA.orientData.coboundary hts hd (lineGen SA t)) : ℤ) : R) =
      lamUnit SA R s₀ lam * ((cc SA t s₀ : ℤ) : R) := by
  unfold lamUnit
  rw [coboundary_lineGen SA hts hd, map_zsmul, zsmul_eq_mul, Int.cast_id, Int.cast_mul,
    mul_comm]

theorem gMap_liftT (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (t : S) :
    gMap SA hv R h K s₀ lam 0 (liftT SA hv I R K h t 0 (w t)) =
      (if h' : t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1 then
        lamUnit SA R s₀ lam •
          HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I 0
            (absPairS SA hv I R K h s₀
              ((bdyToVertexS SA hv I R K s₀).f (0+1)
                (((cc SA t s₀ : ℤ) : R) • bdyS SA hv I R K s₀
                  (lt_of_le_of_ne h'.1 (by
                    intro e
                    have h2 := h'.2
                    rw [e] at h2
                    omega)) h'.2 (w t)), 0))
      else 0) +
      (if t = s₀ then
        lamUnit SA R s₀ lam •
          HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I 0
            (absPairS SA hv I R K h s₀ (0, (sliceToVertex SA hv I R K s₀).f 0 (w s₀)))
      else 0) := by
  by_cases ht : t = s₀
  · subst ht
    have hn : ¬ (t ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim t + 1) := fun h' => by
      have := h'.2
      omega
    rw [dif_neg hn, if_pos rfl, zero_add, liftT_apply]
    refine (gMap_self SA hv R h K t lam 0 _ (lineGen SA t)).trans ?_
    refine congrArg (lamUnit SA R t lam • ·) ?_
    have nat := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f 0)
      (HA.vertexIncl_naturality (inclDiagramHom (closedAtlas SA hv t) R h (closedK SA K t)) I))
      ((sliceToVertex SA hv I R K t).f 0 (w t))
    exact nat.symm
  · rw [if_neg ht, add_zero, liftT_apply]
    split_ifs with h'
    · have hlt : t < s₀ := lt_of_le_of_ne h'.1 ht
      refine (gMap_cover SA hv R h K s₀ lam t h'.1 h'.2 hlt 0 _ (lineGen SA t)).trans ?_
      rw [lam_coboundary SA R s₀ h'.1 h'.2 lam, lowBdyOp_vertex SA hv I R K h s₀ hlt h'.2,
        mul_smul, map_smul]
      refine congrArg (lamUnit SA R s₀ lam • ·) ?_
      rw [← map_smul, ← map_smul]
      refine congrArg _ (congrArg _ (Prod.ext rfl ?_))
      simp only [Prod.smul_snd, smul_zero]
    · exact gMap_other SA hv R h K s₀ lam t ht h' 0 _

/-- The image of the total cycle of a family. -/
theorem gMap_sum (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) :
    gMap SA hv R h K s₀ lam 0 (∑ t, liftT SA hv I R K h t 0 (w t)) =
      lamUnit SA R s₀ lam •
        HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I 0
          (pairS SA hv I R K h s₀ w) := by
  rw [map_sum, Finset.sum_congr rfl (fun t _ => gMap_liftT SA hv I R K h s₀ lam w t),
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s₀, if_pos (Finset.mem_univ _),
    sum_dite_subtype (fun t => t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1),
    ← Finset.smul_sum, ← smul_add]
  refine congrArg (lamUnit SA R s₀ lam • ·) ?_
  let V : (bdyCS SA hv I R K s₀).X (0+1) →ₗ[R]
      HA.flagSum (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) 0 :=
    (HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I 0).comp
      ((absPairS SA hv I R K h s₀).comp ((LinearMap.inl R _ _).comp
        ((bdyToVertexS SA hv I R K s₀).f (0+1)).hom))
  have e1 : ∑ t : {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1},
      V (((cc SA t.1 s₀ : ℤ) : R) • bdyS SA hv I R K s₀
        (lt_of_le_of_ne t.2.1 (by
          intro e
          have h2 := t.2.2
          rw [e] at h2
          omega)) t.2.2 (w t.1)) = V (projAS SA hv I R K s₀ w) := by
    unfold projAS
    rw [map_sum]
  refine (congrArg₂ (· + ·) e1 rfl).trans ?_
  show HA.vertexInclAux _ I 0 (absPairS SA hv I R K h s₀
      ((bdyToVertexS SA hv I R K s₀).f (0+1) (projAS SA hv I R K s₀ w), 0)) +
    HA.vertexInclAux _ I 0 (absPairS SA hv I R K h s₀
      (0, (sliceToVertex SA hv I R K s₀).f 0 (w s₀))) = _
  rw [← map_add, ← map_add]
  refine congrArg _ (congrArg _ (Prod.ext ?_ ?_))
  · exact add_zero _
  · exact zero_add _

/-! ## The boundary chain -/

/-- The chain representing the boundary component. -/
def bdyChainS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ) :
    singularChain R (BoundarySliceSpace (closedAtlas SA hv s₀) I) N :=
  ∑ t : {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1},
    ((cc SA t.1 s₀ : ℤ) : R) • push R N (sliceBdyS SA hv I s₀
      (lt_of_le_of_ne t.2.1 (by
        intro e
        have h2 := t.2.2
        rw [e] at h2
        omega))) (zetaS SA hv I R K ω w t.1 N)

theorem pr_bdyChainS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ) (hN : sdeg SA s₀ - (N:ℤ) = 0+1) :
    pr R (boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K s₀))ᶜ N
        (bdyChainS SA hv I R K s₀ ω w N) =
      ((evalChains SA.atlas.lab Finset.univ _
        (boundarySliceChainAct (closedAtlas SA hv s₀) R I (closedK SA K s₀)) ω).f N).hom
        (((boundarySliceChains (closedAtlas SA hv s₀) R I (closedK SA K s₀)).extendXIso
          (ImplicitAtlas.chainIndex (sdeg SA s₀)) (i := N) (i' := 0+1) hN).hom.hom
          (projAS SA hv I R K s₀ w)) := by
  unfold bdyChainS projAS
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul, map_smul]
  refine congrArg (((cc SA t.1 s₀ : ℤ) : R) • ·) ?_
  have hlt : t.1 < s₀ := lt_of_le_of_ne t.2.1 (by
    intro e
    have h2 := t.2.2
    rw [e] at h2
    omega)
  have hi : sdeg SA t.1 - (N:ℤ) = 0 := by
    have := t.2.2
    unfold sdeg at hN ⊢
    omega
  have eb : ((boundarySliceChains (closedAtlas SA hv s₀) R I (closedK SA K s₀)).extendXIso
        (ImplicitAtlas.chainIndex (sdeg SA s₀)) (i := N) (i' := 0+1) hN).hom.hom
        (bdyS SA hv I R K s₀ hlt t.2.2 (w t.1)) =
      ((slBdyS SA hv I R K s₀ hlt).f N).hom (liftS SA hv I R K t.1 N hi (w t.1)) := by
    unfold bdyS liftS
    rw [regradeShift_eq _ _ _ _ _ _ N hi]
    exact extendXIso_inv_hom R _ _ _ _ _ _
  rw [eb]
  have e := ConcreteCategory.congr_hom (congrArg (fun g => g.f N)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
      SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t.1) R I (closedK SA K t.1))
      _ (boundarySliceChainAct (closedAtlas SA hv s₀) R I (closedK SA K s₀))
      (rawSliceBdyS SA hv I R K s₀ hlt) (rawSliceBdyS_equivariant SA hv I R K s₀ hlt) ω))
    (liftS SA hv I R K t.1 N hi (w t.1))
  refine Eq.trans ?_ e.symm
  change _ = ((rawSliceBdyS SA hv I R K s₀ hlt).f N).hom
    (etaS SA hv I R K ω t.1 N hi (w t.1))
  rw [← pr_zetaS SA hv I R K ω w t.1 N hi]
  unfold rawSliceBdyS
  exact (pairMap_pr R _ _ _ _ _ _).symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
