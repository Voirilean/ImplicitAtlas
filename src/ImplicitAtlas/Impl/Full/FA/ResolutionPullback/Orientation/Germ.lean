import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.CoreData.Main

/-!
Transport of the geometric comparison predicates `GermPush`, `GermBoundary`, `GermProd` of
Pardon, arXiv:1309.2370v6, Definition 7.2.6, along homeomorphisms of regular loci which carry
boundaries to boundaries and values of the orientation lines to their pushforwards.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (mapsTo_homeo chi beta chartEq
  chartEq_heq_bd chartEq_heq_int relief_push R_bd regDim_img obsEq)
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom pointMap_congr)

/-! ### Degrees -/

theorem regDim_int {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) (y : A.Regular I) :
    (GA.regDim A I : ℤ) = d + GA.dimE A.lab I := by
  have p := (A.compatible.1 I y.val y.val).2 rfl
  rcases (A.lifts I I (Finset.Subset.refl I) y.val y.val p y.property).2.1 with
    ⟨m, hm, _⟩ | ⟨m, hm, _⟩ <;> (unfold GA.regDim; omega)

/-! ### Point homology along homeomorphisms -/

theorem pointMap_homeo_inj {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (y : Y) (z : Z) (h : e y = z) (n : ℕ) :
    Function.Injective (HA.pointMap ℤ y z n ⟨e, e.continuous⟩ (mapsTo_homeo e y z h)) := by
  intro a b hab
  have h' : e.symm z = y := by rw [← h, e.symm_apply_apply]
  have ha := TransportOrient.pointMap_inv_heq (R := ℤ) e y z h h' n n rfl a _ HEq.rfl
  have hb := TransportOrient.pointMap_inv_heq (R := ℤ) e y z h h' n n rfl b _ HEq.rfl
  rw [hab] at ha
  exact eq_of_heq (ha.trans hb.symm)

/-- `PushesTo` is invariant under homeomorphisms of source and target. -/
theorem pushesTo_transport {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace U'] [TopologicalSpace V'] (e1 : U ≃ₜ U') (e2 : V ≃ₜ V') (f : C(U, V))
    (f' : C(U', V')) (sq : ∀ u, f' (e1 u) = e2 (f u)) (u : U) {n m n' m' : ℕ} (hn : n' = n)
    (hm : m' = m) (hnm : n = m) (a : HA.pointH ℤ u n) (b : HA.pointH ℤ (f u) m)
    (a' : HA.pointH ℤ (e1 u) n') (b' : HA.pointH ℤ (f' (e1 u)) m')
    (ha : HEq a' (HA.pointMap ℤ u (e1 u) n ⟨e1, e1.continuous⟩ (mapsTo_homeo e1 u _ rfl) a))
    (hb : HEq b' (HA.pointMap ℤ (f u) (f' (e1 u)) m ⟨e2, e2.continuous⟩
      (mapsTo_homeo e2 (f u) _ (sq u).symm) b))
    (H : PushesTo f' (e1 u) (f' (e1 u)) a' b') : PushesTo f u (f u) a b := by
  intro h
  subst hn hm hnm
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  have h' : Set.MapsTo f' {e1 u}ᶜ {f' (e1 u)}ᶜ := by
    intro x hx hfx
    obtain ⟨z, rfl⟩ := e1.surjective x
    have hz : z ≠ u := fun e => hx (congrArg e1 e)
    have hfz : f z ≠ f u := h hz
    rw [Set.mem_singleton_iff, sq, sq] at hfx
    exact hfz (e2.injective hfx)
  have H1 := H h'
  apply heq_of_eq
  apply pointMap_homeo_inj e2 (f u) (f' (e1 u)) (sq u).symm
  refine eq_of_heq (HEq.trans ?_ H1)
  rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
  exact heq_of_eq (pointMap_congr _ _ _ (ContinuousMap.ext fun x => (sq x).symm) _ _ _)

/-- The cross product of point classes is natural, degrees compared by `HEq`. -/
theorem cross_transport (l : HA.RelativeShuffleLeibniz ℤ) {U V U' V' : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace U'] [TopologicalSpace V'] (e1 : U ≃ₜ U')
    (e2 : V ≃ₜ V') (x : U) (y : V) {p q p' q' : ℕ} (hp : p' = p) (hq : q' = q)
    (a : HA.pointH ℤ x p) (b : HA.pointH ℤ y q) (a' : HA.pointH ℤ (e1 x) p')
    (b' : HA.pointH ℤ (e2 y) q')
    (ha : HEq a' (HA.pointMap ℤ x (e1 x) p ⟨e1, e1.continuous⟩ (mapsTo_homeo e1 x _ rfl) a))
    (hb : HEq b' (HA.pointMap ℤ y (e2 y) q ⟨e2, e2.continuous⟩ (mapsTo_homeo e2 y _ rfl) b)) :
    HEq (HA.pointCrossBilinear ℤ l (e1 x) (e2 y) p' q' a' b')
      (HA.pointMap ℤ (x, y) (e1.prodCongr e2 (x, y)) (p + q)
        ⟨e1.prodCongr e2, (e1.prodCongr e2).continuous⟩
        (mapsTo_homeo (e1.prodCongr e2) (x, y) _ rfl)
        (HA.pointCrossBilinear ℤ l x y p q a b)) := by
  subst hp hq
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact heq_of_eq (HA.Impl.LocalCross.pointCross_natural ℤ l x y (e1 x) (e2 y)
    ⟨e1, e1.continuous⟩ ⟨e2, e2.continuous⟩ (mapsTo_homeo e1 x _ rfl) (mapsTo_homeo e2 y _ rfl)
    (mapsTo_homeo (e1.prodCongr e2) (x, y) (e1 x, e2 y) rfl) _ _ a b).symm

theorem smul_pointMap_heq {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (y : Y) (z : Z)
    {n n' : ℕ} (hn : n' = n) (g : C(Y, Z)) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) (s : ℤ)
    (a : HA.pointH ℤ y n) (a' : HA.pointH ℤ z n') (ha : HEq a' (HA.pointMap ℤ y z n g hg a)) :
    HEq (s • a') (HA.pointMap ℤ y z n g hg (s • a)) := by
  subst hn
  obtain rfl := eq_of_heq ha
  exact heq_of_eq (map_zsmul _ _ _).symm

/-! ### Comparisons of the regular loci with their orientation lines -/

/-- A homeomorphism of regular loci preserving boundaries together with maps of the values of the
orientation lines which are the pushforwards. -/
structure LineIso {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
    (A : GA.Atlas X κ d) (I : Finset κ) (A' : GA.Atlas X' ι d') (J : Finset ι) where
  chi : A.Regular I ≃ₜ A'.Regular J
  beta : GA.BoundaryRegular A I ≃ₜ GA.BoundaryRegular A' J
  beta_val : ∀ y, (beta y).val = chi y.val
  bd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (chi y).val ∈ A'.charts.bd J
  dim : GA.regDim A I = GA.regDim A' J
  line : ∀ y : A.Regular I, GA.chartLine A I y ℤ → GA.chartLine A' J (chi y) ℤ
  line_bd : ∀ (y : A.Regular I) (hb : y.val ∈ A.charts.bd I)
    (hb' : (chi y).val ∈ A'.charts.bd J) (v : GA.chartLine A I y ℤ),
    HEq (bdPart (chi y) hb' (line y v))
      (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular A I)
        (⟨chi y, hb'⟩ : GA.BoundaryRegular A' J) (GA.regDim A I - 1) ⟨beta, beta.continuous⟩
        (mapsTo_homeo beta _ _ (Subtype.ext (beta_val ⟨y, hb⟩))) (bdPart y hb v))
  line_int : ∀ (y : A.Regular I) (hb : y.val ∉ A.charts.bd I)
    (hb' : (chi y).val ∉ A'.charts.bd J) (v : GA.chartLine A I y ℤ),
    HEq (intPart (chi y) hb' (line y v))
      (HA.pointMap ℤ y (chi y) (GA.regDim A I) ⟨chi, chi.continuous⟩ (mapsTo_homeo chi _ _ rfl)
        (intPart y hb v))

theorem represents_congr {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} {A : GA.Atlas X ι d} {I : Finset ι} {K : KSet (A.Regular I)}
    {c : GA.ReliefCycle A I ℤ K} {z w : A.Regular I} (h : z = w) (hz : z ∈ K.1) (hw : w ∈ K.1)
    (a : GA.chartLine A I z ℤ) (b : GA.chartLine A I w ℤ) (hab : HEq a b)
    (H : c.Represents z hz a) : c.Represents w hw b := by
  subst h
  obtain rfl := eq_of_heq hab
  exact H

section Push

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {I : Finset κ} {A' : GA.Atlas X' ι d'} {J : Finset ι}
  (L : LineIso A I A' J)

def LineIso.img (K : KSet (A.Regular I)) : KSet (A'.Regular J) :=
  ⟨L.chi '' K.1, K.2.image L.chi.continuous⟩

theorem LineIso.mem_img (K : KSet (A.Regular I)) (y : A.Regular I) :
    L.chi y ∈ (L.img K).1 ↔ y ∈ K.1 := L.chi.injective.mem_set_image

theorem LineIso.interior_img (K : KSet (A.Regular I)) (y : A.Regular I) (hy : y ∈ interior K.1) :
    L.chi y ∈ interior (L.img K).1 := by
  change L.chi y ∈ interior (L.chi '' K.1)
  rw [← L.chi.image_interior]
  exact ⟨y, hy, rfl⟩

theorem LineIso.push (K : KSet (A.Regular I)) (c : GA.ReliefCycle A I ℤ K) :
    ∃ c' : GA.ReliefCycle A' J ℤ (L.img K), ∀ (z : A.Regular I) (hz : z ∈ K.1)
      (v : GA.chartLine A I z ℤ), c.Represents z hz v →
      c'.Represents (L.chi z) ((L.mem_img K z).2 hz) (L.line z v) := by
  obtain ⟨c', hc'⟩ := relief_push L.chi L.beta L.beta_val L.bd L.dim K (L.img K)
    (fun y => (L.mem_img K y).symm) c
  refine ⟨c', fun z hz v h => hc' z hz (L.chi z) rfl _ v (L.line z v) (fun hb hb' => ?_)
    (fun hb hb' => ?_) h⟩
  · exact L.line_bd z hb hb' v
  · exact L.line_int z hb hb' v

/-- `push` at a point of `A'` equal to the image point. -/
theorem LineIso.push' (K : KSet (A.Regular I)) (c : GA.ReliefCycle A I ℤ K) :
    ∃ c' : GA.ReliefCycle A' J ℤ (L.img K), ∀ (z : A.Regular I) (hz : z ∈ K.1)
      (v : GA.chartLine A I z ℤ), c.Represents z hz v →
      ∀ (w : A'.Regular J) (_ : L.chi z = w) (hw : w ∈ (L.img K).1)
        (v' : GA.chartLine A' J w ℤ), HEq v' (L.line z v) → c'.Represents w hw v' := by
  obtain ⟨c', hc'⟩ := L.push K c
  refine ⟨c', fun z hz v h w e hw v' hv => ?_⟩
  exact represents_congr e _ hw _ _ hv.symm (hc' z hz v h)

end Push

section Transport

variable {X₁ X₁' ι₁ κ₁ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₁'] [CompactSpace X₁'] [T2Space X₁'] [DecidableEq ι₁] [DecidableEq κ₁]
  {d₁ d₁' : ℤ} {A₁ : GA.Atlas X₁ κ₁ d₁} {I₁ : Finset κ₁} {A₁' : GA.Atlas X₁' ι₁ d₁'}
  {J₁ : Finset ι₁}
  {X₂ X₂' ι₂ κ₂ : Type} [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
  [TopologicalSpace X₂'] [CompactSpace X₂'] [T2Space X₂'] [DecidableEq ι₂] [DecidableEq κ₂]
  {d₂ d₂' : ℤ} {A₂ : GA.Atlas X₂ κ₂ d₂} {I₂ : Finset κ₂} {A₂' : GA.Atlas X₂' ι₂ d₂'}
  {J₂ : Finset ι₂}
  {X₃ X₃' ι₃ κ₃ : Type} [TopologicalSpace X₃] [CompactSpace X₃] [T2Space X₃]
  [TopologicalSpace X₃'] [CompactSpace X₃'] [T2Space X₃'] [DecidableEq ι₃] [DecidableEq κ₃]
  {d₃ d₃' : ℤ} {A₃ : GA.Atlas X₃ κ₃ d₃} {I₃ : Finset κ₃} {A₃' : GA.Atlas X₃' ι₃ d₃'}
  {J₃ : Finset ι₃}

theorem germPush_transport (L1 : LineIso A₁ I₁ A₁' J₁) (L2 : LineIso A₂ I₂ A₂' J₂)
    (f : C(A₁.Regular I₁, A₂.Regular I₂)) (f' : C(A₁'.Regular J₁, A₂'.Regular J₂))
    (sq : ∀ z, f' (L1.chi z) = L2.chi (f z)) (hdeg : GA.regDim A₁ I₁ = GA.regDim A₂ I₂)
    (y : A₁.Regular I₁) (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ (f y) ℤ)
    (v₂' : GA.chartLine A₂' J₂ (f' (L1.chi y)) ℤ) (hv₂ : HEq v₂' (L2.line (f y) v₂))
    (H : GermPush f' (L1.chi y) (L1.line y v₁) v₂') : GermPush f y v₁ v₂ := by
  intro K₁ h₁ c₁ hc₁ K₂ h₂ c₂ hc₂
  obtain ⟨c₁', H1⟩ := L1.push' K₁ c₁
  obtain ⟨c₂', H2⟩ := L2.push' K₂ c₂
  have h1' : L1.chi y ∈ interior (L1.img K₁).1 := L1.interior_img K₁ y h₁
  have h2' : f' (L1.chi y) ∈ interior (L2.img K₂).1 := by
    rw [sq]
    exact L2.interior_img K₂ _ h₂
  have H' := H (L1.img K₁) h1' c₁' (H1 y _ v₁ hc₁ _ rfl _ _ HEq.rfl) (L2.img K₂) h2' c₂'
    (H2 (f y) _ v₂ hc₂ _ (sq y).symm _ _ hv₂)
  have H'' := (L1.chi.continuous.tendsto y).eventually H'
  filter_upwards [H''] with z hz
  intro m₁ m₂ b₁ b₂ a₁ a₂ ha₁ ha₂
  have m₂' : f' (L1.chi z) ∈ (L2.img K₂).1 := by
    rw [sq]
    exact (L2.mem_img K₂ _).2 m₂
  have b₁' : (L1.chi z).val ∉ A₁'.charts.bd J₁ := mt (L1.bd z).2 b₁
  have b₂' : (f' (L1.chi z)).val ∉ A₂'.charts.bd J₂ := by
    rw [sq]
    exact mt (L2.bd (f z)).2 b₂
  obtain ⟨a₂', ha'⟩ : ∃ a₂' : GA.chartLine A₂' J₂ (f' (L1.chi z)) ℤ,
      HEq a₂' (L2.line (f z) a₂) :=
    ⟨TransportOrient.lineCast (sq z).symm (L2.line (f z) a₂),
      TransportOrient.lineCast_heq _ _⟩
  have P := hz ((L1.mem_img K₁ z).2 m₁) m₂' b₁' b₂' (L1.line z a₁) a₂'
    (H1 z m₁ a₁ ha₁ _ rfl _ _ HEq.rfl) (H2 (f z) m₂ a₂ ha₂ _ (sq z).symm _ _ ha')
  have e2 : HEq (intPart (f' (L1.chi z)) b₂' a₂')
      (HA.pointMap ℤ (f z) (f' (L1.chi z)) (GA.regDim A₂ I₂) ⟨L2.chi, L2.chi.continuous⟩
        (mapsTo_homeo L2.chi (f z) _ (sq z).symm) (intPart (f z) b₂ a₂)) := by
    have key : ∀ (w : A₂'.Regular J₂) (e : L2.chi (f z) = w) (hw : w.val ∉ A₂'.charts.bd J₂)
        (u : GA.chartLine A₂' J₂ w ℤ), HEq u (L2.line (f z) a₂) →
        HEq (intPart w hw u)
          (HA.pointMap ℤ (f z) w (GA.regDim A₂ I₂) ⟨L2.chi, L2.chi.continuous⟩
            (mapsTo_homeo L2.chi (f z) _ e) (intPart (f z) b₂ a₂)) := by
      intro w e hw u hu
      subst e
      obtain rfl := eq_of_heq hu
      exact L2.line_int (f z) b₂ hw a₂
    exact key _ (sq z).symm b₂' a₂' ha'
  exact pushesTo_transport L1.chi L2.chi f f' sq z L1.dim.symm L2.dim.symm hdeg _ _ _ _
    (L1.line_int z b₁ b₁' a₁) e2 P

theorem germBoundary_transport (L1 : LineIso A₁ I₁ A₁' J₁) (L2 : LineIso A₂ I₂ A₂' J₂)
    (j : C(A₁.Regular I₁, GA.BoundaryRegular A₂ I₂))
    (j' : C(A₁'.Regular J₁, GA.BoundaryRegular A₂' J₂))
    (sq : ∀ z, j' (L1.chi z) = L2.beta (j z)) (hdeg : GA.regDim A₁ I₁ = GA.regDim A₂ I₂ - 1)
    (y : A₁.Regular I₁) (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ (j y).val ℤ)
    (v₂' : GA.chartLine A₂' J₂ (j' (L1.chi y)).val ℤ) (hv₂ : HEq v₂' (L2.line (j y).val v₂))
    (H : GermBoundary j' (L1.chi y) (L1.line y v₁) v₂') : GermBoundary j y v₁ v₂ := by
  intro K₁ h₁ c₁ hc₁ K₂ h₂ c₂ hc₂
  have sqv : ∀ z, L2.chi (j z).val = (j' (L1.chi z)).val := fun z => by
    rw [sq, L2.beta_val]
  obtain ⟨c₁', H1⟩ := L1.push' K₁ c₁
  obtain ⟨c₂', H2⟩ := L2.push' K₂ c₂
  have h1' : L1.chi y ∈ interior (L1.img K₁).1 := L1.interior_img K₁ y h₁
  have h2' : (j' (L1.chi y)).val ∈ interior (L2.img K₂).1 := by
    rw [← sqv]
    exact L2.interior_img K₂ _ h₂
  have H' := H (L1.img K₁) h1' c₁' (H1 y _ v₁ hc₁ _ rfl _ _ HEq.rfl) (L2.img K₂) h2' c₂'
    (H2 (j y).val _ v₂ hc₂ _ (sqv y) _ _ hv₂)
  have H'' := (L1.chi.continuous.tendsto y).eventually H'
  filter_upwards [H''] with z hz
  intro m₁ m₂ b₁ a₁ a₂ ha₁ ha₂
  have m₂' : (j' (L1.chi z)).val ∈ (L2.img K₂).1 := by
    rw [← sqv]
    exact (L2.mem_img K₂ _).2 m₂
  have b₁' : (L1.chi z).val ∉ A₁'.charts.bd J₁ := mt (L1.bd z).2 b₁
  obtain ⟨a₂', ha'⟩ : ∃ a₂' : GA.chartLine A₂' J₂ (j' (L1.chi z)).val ℤ,
      HEq a₂' (L2.line (j z).val a₂) :=
    ⟨TransportOrient.lineCast (sqv z) (L2.line (j z).val a₂), TransportOrient.lineCast_heq _ _⟩
  have P := hz ((L1.mem_img K₁ z).2 m₁) m₂' b₁' (L1.line z a₁) a₂'
    (H1 z m₁ a₁ ha₁ _ rfl _ _ HEq.rfl) (H2 (j z).val m₂ a₂ ha₂ _ (sqv z) _ _ ha')
  have e2 : HEq (bdPart (j' (L1.chi z)).val (j' (L1.chi z)).property a₂')
      (HA.pointMap ℤ (j z) (j' (L1.chi z)) (GA.regDim A₂ I₂ - 1) ⟨L2.beta, L2.beta.continuous⟩
        (mapsTo_homeo L2.beta (j z) _ (sq z).symm) (bdPart (j z).val (j z).property a₂)) := by
    have key : ∀ (w : GA.BoundaryRegular A₂' J₂) (e : L2.beta (j z) = w)
        (u : GA.chartLine A₂' J₂ w.val ℤ), HEq u (L2.line (j z).val a₂) →
        HEq (bdPart w.val w.property u)
          (HA.pointMap ℤ (j z) w (GA.regDim A₂ I₂ - 1) ⟨L2.beta, L2.beta.continuous⟩
            (mapsTo_homeo L2.beta (j z) _ e) (bdPart (j z).val (j z).property a₂)) := by
      intro w e u hu
      subst e
      have hb' : (L2.chi (j z).val).val ∈ A₂'.charts.bd J₂ :=
        (L2.bd (j z).val).1 (j z).property
      have hz1 : L2.beta (j z) = ⟨L2.chi (j z).val, hb'⟩ := Subtype.ext (L2.beta_val (j z))
      have key2 : ∀ (w : GA.BoundaryRegular A₂' J₂) (e : L2.beta (j z) = w)
          (e' : w = ⟨L2.chi (j z).val, hb'⟩) (u : GA.chartLine A₂' J₂ w.val ℤ),
          HEq u (L2.line (j z).val a₂) →
          HEq (bdPart w.val w.property u)
            (HA.pointMap ℤ (j z) w (GA.regDim A₂ I₂ - 1) ⟨L2.beta, L2.beta.continuous⟩
              (mapsTo_homeo L2.beta (j z) _ e) (bdPart (j z).val (j z).property a₂)) := by
        intro w e e' u hu
        subst e'
        obtain rfl := eq_of_heq hu
        exact L2.line_bd (j z).val (j z).property hb' a₂
      exact key2 _ rfl hz1 u hu
    exact key _ (sq z).symm a₂' ha'
  have hm : GA.regDim A₂' J₂ - 1 = GA.regDim A₂ I₂ - 1 := by rw [L2.dim]
  exact pushesTo_transport L1.chi L2.beta j j' sq z L1.dim.symm hm hdeg _ _ _ _
    (L1.line_int z b₁ b₁' a₁) e2 P

theorem germProd_transport (L1 : LineIso A₁ I₁ A₁' J₁) (L2 : LineIso A₂ I₂ A₂' J₂)
    (L3 : LineIso A₃ I₃ A₃' J₃) (l : HA.RelativeShuffleLeibniz ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃))
    (f' : C(A₁'.Regular J₁ × A₂'.Regular J₂, A₃'.Regular J₃))
    (sq : ∀ p : A₁.Regular I₁ × A₂.Regular I₂, f' (L1.chi p.1, L2.chi p.2) = L3.chi (f p))
    (hdeg : GA.regDim A₁ I₁ + GA.regDim A₂ I₂ = GA.regDim A₃ I₃)
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (sgn sgn' : ℤ) (hsgn : sgn' = sgn)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ y' ℤ)
    (v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ)
    (v₃' : GA.chartLine A₃' J₃ (f' (L1.chi y, L2.chi y')) ℤ)
    (hv₃ : HEq v₃' (L3.line (f (y, y')) v₃))
    (H : GermProd l f' (L1.chi y) (L2.chi y') sgn' (L1.line y v₁) (L2.line y' v₂) v₃') :
    GermProd l f y y' sgn v₁ v₂ v₃ := by
  subst hsgn
  intro K₁ h₁ c₁ hc₁ K₂ h₂ c₂ hc₂ K₃ h₃ c₃ hc₃
  obtain ⟨c₁', H1⟩ := L1.push' K₁ c₁
  obtain ⟨c₂', H2⟩ := L2.push' K₂ c₂
  obtain ⟨c₃', H3⟩ := L3.push' K₃ c₃
  have h1' : L1.chi y ∈ interior (L1.img K₁).1 := L1.interior_img K₁ y h₁
  have h2' : L2.chi y' ∈ interior (L2.img K₂).1 := L2.interior_img K₂ y' h₂
  have h3' : f' (L1.chi y, L2.chi y') ∈ interior (L3.img K₃).1 := by
    rw [sq (y, y')]
    exact L3.interior_img K₃ _ h₃
  have H' := H (L1.img K₁) h1' c₁' (H1 y _ v₁ hc₁ _ rfl _ _ HEq.rfl) (L2.img K₂) h2' c₂'
    (H2 y' _ v₂ hc₂ _ rfl _ _ HEq.rfl) (L3.img K₃) h3' c₃'
    (H3 (f (y, y')) _ v₃ hc₃ _ (sq (y, y')).symm _ _ hv₃)
  have H'' := ((L1.chi.continuous.prodMap L2.chi.continuous).tendsto (y, y')).eventually H'
  filter_upwards [H''] with p hp
  intro m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
  have m₃' : f' (L1.chi p.1, L2.chi p.2) ∈ (L3.img K₃).1 := by
    rw [sq p]
    exact (L3.mem_img K₃ _).2 m₃
  have b₁' : (L1.chi p.1).val ∉ A₁'.charts.bd J₁ := mt (L1.bd p.1).2 b₁
  have b₂' : (L2.chi p.2).val ∉ A₂'.charts.bd J₂ := mt (L2.bd p.2).2 b₂
  have b₃' : (f' (L1.chi p.1, L2.chi p.2)).val ∉ A₃'.charts.bd J₃ := by
    rw [sq p]
    exact mt (L3.bd (f p)).2 b₃
  obtain ⟨a₃', ha'⟩ : ∃ a₃' : GA.chartLine A₃' J₃ (f' (L1.chi p.1, L2.chi p.2)) ℤ,
      HEq a₃' (L3.line (f p) a₃) :=
    ⟨TransportOrient.lineCast (sq p).symm (L3.line (f p) a₃), TransportOrient.lineCast_heq _ _⟩
  have P := hp ((L1.mem_img K₁ p.1).2 m₁) ((L2.mem_img K₂ p.2).2 m₂) m₃' b₁' b₂' b₃'
    (L1.line p.1 a₁) (L2.line p.2 a₂) a₃' (H1 p.1 m₁ a₁ ha₁ _ rfl _ _ HEq.rfl)
    (H2 p.2 m₂ a₂ ha₂ _ rfl _ _ HEq.rfl) (H3 (f p) m₃ a₃ ha₃ _ (sq p).symm _ _ ha')
  have e3 : HEq (intPart (f' (L1.chi p.1, L2.chi p.2)) b₃' a₃')
      (HA.pointMap ℤ (f p) (f' (L1.chi p.1, L2.chi p.2)) (GA.regDim A₃ I₃)
        ⟨L3.chi, L3.chi.continuous⟩ (mapsTo_homeo L3.chi (f p) _ (sq p).symm)
        (intPart (f p) b₃ a₃)) := by
    have key : ∀ (w : A₃'.Regular J₃) (e : L3.chi (f p) = w) (hw : w.val ∉ A₃'.charts.bd J₃)
        (u : GA.chartLine A₃' J₃ w ℤ), HEq u (L3.line (f p) a₃) →
        HEq (intPart w hw u)
          (HA.pointMap ℤ (f p) w (GA.regDim A₃ I₃) ⟨L3.chi, L3.chi.continuous⟩
            (mapsTo_homeo L3.chi (f p) _ e) (intPart (f p) b₃ a₃)) := by
      intro w e hw u hu
      subst e
      obtain rfl := eq_of_heq hu
      exact L3.line_int (f p) b₃ hw a₃
    exact key _ (sq p).symm b₃' a₃' ha'
  have hn : GA.regDim A₁' J₁ + GA.regDim A₂' J₂ = GA.regDim A₁ I₁ + GA.regDim A₂ I₂ := by
    rw [L1.dim, L2.dim]
  have hm : GA.regDim A₃' J₃ = GA.regDim A₃ I₃ := L3.dim.symm
  exact pushesTo_transport (L1.chi.prodCongr L2.chi) L3.chi f f' sq p hn hm hdeg _ _ _ _
    (cross_transport l L1.chi L2.chi p.1 p.2 L1.dim.symm L2.dim.symm _ _ _ _
      (L1.line_int p.1 b₁ b₁' a₁) (L2.line_int p.2 b₂ b₂' a₂))
    (smul_pointMap_heq (f p) (f' (L1.chi p.1, L2.chi p.2)) hm
      ⟨L3.chi, L3.chi.continuous⟩ (mapsTo_homeo L3.chi (f p) _ (sq p).symm) _ _ _ e3) P

end Transport

/-! ### The comparison given by a restriction of atlases -/

section Restriction

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}

theorem ofRestriction_bd (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) (y : A.Regular S) (hb : y.val ∈ A.charts.bd S)
    (hb' : (chi hr S y).val ∈ A'.charts.bd (S.image r)) (v : GA.chartLine A S y ℤ) :
    HEq (bdPart (chi hr S y) hb' (chartEq (R := ℤ) hr hd S y v))
      (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular A S)
        (⟨chi hr S y, hb'⟩ : GA.BoundaryRegular A' (S.image r)) (GA.regDim A S - 1)
        ⟨beta hr S, (beta hr S).continuous⟩ (mapsTo_homeo (beta hr S) _ _ rfl)
        ((eqToHom (GA.chartLine_of_bd A S y hb ℤ)).hom v)) := by
  unfold bdPart
  exact HEq.trans (heq_eqToHom (R := ℤ) _ _) (chartEq_heq_bd hr hd S y hb v)

theorem ofRestriction_int (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) (y : A.Regular S) (hb : y.val ∉ A.charts.bd S)
    (hb' : (chi hr S y).val ∉ A'.charts.bd (S.image r)) (v : GA.chartLine A S y ℤ) :
    HEq (intPart (chi hr S y) hb' (chartEq (R := ℤ) hr hd S y v))
      (HA.pointMap ℤ y (chi hr S y) (GA.regDim A S) ⟨chi hr S, (chi hr S).continuous⟩
        (mapsTo_homeo (chi hr S) _ _ rfl)
        ((eqToHom (GA.chartLine_of_not_bd A S y hb ℤ)).hom v)) := by
  unfold intPart
  exact HEq.trans (heq_eqToHom (R := ℤ) _ _) (chartEq_heq_int hr hd S y hb v)

def lineIsoImage (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) : LineIso A S A' (S.image r) where
  chi := chi hr S
  beta := beta hr S
  beta_val _ := rfl
  bd y := R_bd hr S y.val
  dim := regDim_img hr hd S
  line y v := chartEq (R := ℤ) hr hd S y v
  line_bd y hb hb' v := ofRestriction_bd hr hd S y hb hb' v
  line_int y hb hb' v := ofRestriction_int hr hd S y hb hb' v

def LineIso.ofRestriction (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) (T : Finset ι) (hT : T = S.image r) : LineIso A S A' T :=
  hT ▸ lineIsoImage hr hd S

theorem LineIso.ofRestriction_chi (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) (T : Finset ι) (hT : T = S.image r) (y : A.Regular S) :
    HEq ((LineIso.ofRestriction hr hd S T hT).chi y).val (h S y.val) := by
  subst hT
  rfl

/-- The values of the pulled back identification are carried to those of the original one. -/
theorem LineIso.ofRestriction_ident (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)
    (hd : d = d') (S : Finset κ) (T : Finset ι) (hT : T = S.image r)
    (hST : ∀ a, a ∈ S ↔ r a ∈ T) (O : GA.OrientationSystem X' ℤ)
    (e : GA.OrientationIdentification A' ℤ O) (x : X) (y : A.Regular S)
    (hf : GA.Foot A.transitions ∅ S y.val (A.base x))
    (v : (TransportOrient.pullbackOrientation g O).fiber x) (ℓ : GA.ObsLine A.lab S ℤ) :
    ∃ hf' : GA.Foot A'.transitions ∅ T ((LineIso.ofRestriction hr hd S T hT).chi y).val
        (A'.base (g x)),
      (LineIso.ofRestriction hr hd S T hT).line y
          (TransportOrient.pullbackIdentification hr hd O e S x y hf v ℓ) =
        e T (g x) ((LineIso.ofRestriction hr hd S T hT).chi y) hf'
          (TransportOrient.pullbackFiber g O x v) (obsEq (R := ℤ) hr hST ℓ) := by
  subst hT
  exact ⟨TransportOrient.footPush hr S x y hf,
    TransportOrient.chartEq_pullbackIdentification hr hd O e S x y hf v ℓ⟩

end Restriction

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
