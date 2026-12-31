import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.HalfTrees

/-!
# Median Component and Canonical 3-Mark Map on Genus-0 Curves

Defines the unique median component `medianComp` of three vertices in the dual tree,
the smooth lift `smoothLift` of non-node points, `specialPointOn`, the normalized sphere
chart `medianChart`, and the canonical 3-mark stabilization map `threeMarkMap` with its
holomorphicity and continuity.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

variable {Γ : NodalCurve}

/-- Predicate saying a set `S` contains at least two of the three vertices `x, y, z`. -/
def AtLeastTwo {α : Type*} (S : Set α) (x y z : α) : Prop :=
  (x ∈ S ∧ y ∈ S) ∨ (y ∈ S ∧ z ∈ S) ∨ (x ∈ S ∧ z ∈ S)

lemma atLeastTwo_or_compl {α : Type*} (S : Set α) (x y z : α) :
    AtLeastTwo S x y z ∨ AtLeastTwo Sᶜ x y z := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨hx, hz⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hy, hz⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hy, hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hz⟩))
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inl ⟨hx, hy⟩)

lemma not_atLeastTwo_both {α : Type*} {S : Set α} {x y z : α}
    (h1 : AtLeastTwo S x y z) (h2 : AtLeastTwo Sᶜ x y z) : False := by
  rcases h1 with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hx, hz⟩ <;>
    rcases h2 with ⟨hx', hy'⟩ | ⟨hy', hz'⟩ | ⟨hx', hz'⟩ <;>
    first | exact hx' hx | exact hy' hy | exact hz' hz

lemma atLeastTwo_mono {α : Type*} {S T : Set α} (hST : S ⊆ T) {x y z : α}
    (h : AtLeastTwo S x y z) : AtLeastTwo T x y z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hST h1, hST h2⟩
  · exact Or.inr (Or.inl ⟨hST h1, hST h2⟩)
  · exact Or.inr (Or.inr ⟨hST h1, hST h2⟩)

lemma existsUnique_median (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) :
    ∃! K₀ : ConnectedComponents Γ.N,
      ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
        ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  let A : Set Γ.N := {a | ∃ ha : a ∈ Γ.branchPoints, AtLeastTwo (side hgen ha) K₁ K₂ K₃}
  have hex : ∃ K₀ : ConnectedComponents Γ.N,
      ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
        ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ := by
    by_cases hA : A.Nonempty
    · have hAfin : A.Finite := Γ.branchPoints_finite.subset (fun a ha => ha.1)
      let f : Γ.N → ℕ := fun a => if ha : a ∈ Γ.branchPoints then (side hgen ha).ncard else 0
      obtain ⟨a, haA_fin, hmin⟩ := hAfin.toFinset.exists_min_image f (hAfin.toFinset_nonempty.2 hA)
      obtain ⟨ha_br, ha2⟩ := hAfin.mem_toFinset.1 haA_fin
      refine ⟨ConnectedComponents.mk (Γ.partner a), fun b hb_br hbK hb2 => ?_⟩
      by_cases hba : b = Γ.partner a
      · have hside : side hgen hb_br = (side hgen ha_br)ᶜ := by
          have := side_partner hgen ha_br; convert this using 2
        rw [hside] at hb2
        exact not_atLeastTwo_both ha2 hb2
      · have hss := side_ssubset_of_adjacent hgen ha_br hb_br hbK hba
        have hlt : (side hgen hb_br).ncard < (side hgen ha_br).ncard :=
          Set.ncard_lt_ncard hss (Set.toFinite _)
        have hle := hmin b (hAfin.mem_toFinset.2 ⟨hb_br, hb2⟩)
        simp only [f, dif_pos hb_br, dif_pos ha_br] at hle
        omega
    · refine ⟨K₁, fun a ha _ h2 => hA ⟨a, ha, h2⟩⟩
  obtain ⟨K₀, hK₀⟩ := hex
  refine ⟨K₀, hK₀, fun K₀' hK₀' => ?_⟩
  by_contra hne
  have hsub := compl_side_dir_subset hgen (Ne.symm hne)
  have hnot1 := hK₀ (dir hgen (Ne.symm hne)) (dir_mem_branchPoints hgen (Ne.symm hne))
    (dir_mk hgen (Ne.symm hne))
  have hcompl : AtLeastTwo (side hgen (dir_mem_branchPoints hgen (Ne.symm hne)))ᶜ K₁ K₂ K₃ :=
    (atLeastTwo_or_compl _ K₁ K₂ K₃).resolve_left hnot1
  exact hK₀' (dir hgen hne) (dir_mem_branchPoints hgen hne) (dir_mk hgen hne)
    (atLeastTwo_mono hsub hcompl)

/-- The unique median component of three components `K₁, K₂, K₃`. -/
def medianComp (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) : ConnectedComponents Γ.N :=
  Classical.choose (existsUnique_median hgen K₁ K₂ K₃)

lemma medianComp_spec (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) :
    ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = medianComp hgen K₁ K₂ K₃ →
      ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ :=
  (Classical.choose_spec (existsUnique_median hgen K₁ K₂ K₃)).1

lemma medianComp_unique (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ K₀ : ConnectedComponents Γ.N)
    (h : ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃) :
    K₀ = medianComp hgen K₁ K₂ K₃ :=
  (Classical.choose_spec (existsUnique_median hgen K₁ K₂ K₃)).2 K₀ h

/-- The unique lift in `Γ.N` of a non-node point `c ∈ Γ.C`. -/
def smoothLift {c : Γ.C} (_hc : c ∉ Γ.nodes) : Γ.N :=
  Classical.choose (Γ.ν_surjective c)

lemma smoothLift_ν {c : Γ.C} (hc : c ∉ Γ.nodes) : Γ.ν (smoothLift hc) = c :=
  Classical.choose_spec (Γ.ν_surjective c)

lemma smoothLift_unique {c : Γ.C} (hc : c ∉ Γ.nodes) {x : Γ.N} (hx : Γ.ν x = c) :
    x = smoothLift hc := by
  by_contra hne
  exact hc ⟨x, smoothLift hc, hne, hx, smoothLift_ν hc⟩

/-- The unique special point on component `K₀` in the direction of `p ∈ Γ.N`. -/
def specialPointOn (hgen : Γ.arithmeticGenus = 0)
    (K₀ : ConnectedComponents Γ.N) (p : Γ.N) : Γ.N := by
  classical
  exact if h : ConnectedComponents.mk p = K₀ then p else dir hgen (Ne.symm h)

lemma specialPointOn_of_eq (hgen : Γ.arithmeticGenus = 0)
    {K₀ : ConnectedComponents Γ.N} {p : Γ.N} (h : ConnectedComponents.mk p = K₀) :
    specialPointOn hgen K₀ p = p := by
  classical
  unfold specialPointOn; exact dif_pos h

lemma specialPointOn_of_ne (hgen : Γ.arithmeticGenus = 0)
    {K₀ : ConnectedComponents Γ.N} {p : Γ.N} (h : ConnectedComponents.mk p ≠ K₀) :
    specialPointOn hgen K₀ p = dir hgen (Ne.symm h) := by
  classical
  unfold specialPointOn; exact dif_neg h

lemma specialPointOn_mk (hgen : Γ.arithmeticGenus = 0)
    (K₀ : ConnectedComponents Γ.N) (p : Γ.N) :
    ConnectedComponents.mk (specialPointOn hgen K₀ p) = K₀ := by
  by_cases h : ConnectedComponents.mk p = K₀
  · rw [specialPointOn_of_eq hgen h]; exact h
  · rw [specialPointOn_of_ne hgen h]; exact dir_mk hgen (Ne.symm h)

lemma median_specialPoints_distinct {n : ℕ} (M : MarkedCurve 0 n)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    let pi := smoothLift (M.mark_not_mem_nodes i)
    let pj := smoothLift (M.mark_not_mem_nodes j)
    let pk := smoothLift (M.mark_not_mem_nodes k)
    let K₀ := medianComp hgen (ConnectedComponents.mk pi)
      (ConnectedComponents.mk pj) (ConnectedComponents.mk pk)
    specialPointOn hgen K₀ pi ≠ specialPointOn hgen K₀ pj ∧
    specialPointOn hgen K₀ pj ≠ specialPointOn hgen K₀ pk ∧
    specialPointOn hgen K₀ pi ≠ specialPointOn hgen K₀ pk := by
  intro hgen pi pj pk K₀
  have hnot_br : ∀ m : Fin n, smoothLift (M.mark_not_mem_nodes m) ∉ M.curve.branchPoints := by
    intro m ⟨b, hne, hab⟩
    exact M.mark_not_mem_nodes m
      ⟨smoothLift (M.mark_not_mem_nodes m), b, hne, smoothLift_ν _, hab.symm.trans (smoothLift_ν _)⟩
  have hpair : ∀ (a b : Fin n), a ≠ b →
      (∀ d (hd : d ∈ M.curve.branchPoints), ConnectedComponents.mk d = K₀ →
        ¬ (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes a)) ∈ side hgen hd ∧
           ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) ∈ side hgen hd)) →
      specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes a)) ≠
        specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes b)) := by
    intro a b hab hno heq
    by_cases haK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes a)) = K₀
    · rw [specialPointOn_of_eq hgen haK] at heq
      by_cases hbK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) = K₀
      · rw [specialPointOn_of_eq hgen hbK] at heq
        exact hab (M.legal.1 ((smoothLift_ν _).symm.trans
          ((congrArg M.curve.ν heq).trans (smoothLift_ν _))))
      · rw [specialPointOn_of_ne hgen hbK] at heq
        exact hnot_br a (heq ▸ dir_mem_branchPoints hgen (Ne.symm hbK))
    · rw [specialPointOn_of_ne hgen haK] at heq
      by_cases hbK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) = K₀
      · rw [specialPointOn_of_eq hgen hbK] at heq
        exact hnot_br b (heq.symm ▸ dir_mem_branchPoints hgen (Ne.symm haK))
      · rw [specialPointOn_of_ne hgen hbK] at heq
        have h1 := mem_side_dir hgen (Ne.symm haK)
        have h2 : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) ∈
            side hgen (dir_mem_branchPoints hgen (Ne.symm haK)) := by
          have := mem_side_dir hgen (Ne.symm hbK); convert this using 2
        exact hno _ (dir_mem_branchPoints hgen (Ne.symm haK)) (dir_mk hgen (Ne.symm haK)) ⟨h1, h2⟩
  refine ⟨hpair i j hij fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inl h),
    hpair j k hjk fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inr (Or.inl h)),
    hpair i k hik fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inr (Or.inr h))⟩

def markMedian {n : ℕ} (M : MarkedCurve 0 n) (i j k : Fin n) : ConnectedComponents M.curve.N :=
  let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  medianComp hgen
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes i)))
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes j)))
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes k)))

lemma exists_medianChart {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    ∃ e : (⟨compSet M.curve (markMedian M i j k), (isClopen_compSet M.curve _).2⟩ :
        TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere,
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes i)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.some 0 ∧
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes j)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.some 1 ∧
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes k)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.infty := by
  intro hgen
  let K₀ := markMedian M i j k
  let U : TopologicalSpace.Opens M.curve.N := ⟨compSet M.curve K₀, (isClopen_compSet M.curve K₀).2⟩
  let φ : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
    Classical.choice (genus0_component_uniformization hgen K₀)
  let qi : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes i)), specialPointOn_mk hgen K₀ _⟩
  let qj : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes j)), specialPointOn_mk hgen K₀ _⟩
  let qk : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes k)), specialPointOn_mk hgen K₀ _⟩
  have hdist := median_specialPoints_distinct M hij hjk hik
  have hpq : φ qi ≠ φ qj := fun h => hdist.1 (congrArg Subtype.val (φ.toEquiv.injective h))
  have hqr : φ qj ≠ φ qk := fun h => hdist.2.1 (congrArg Subtype.val (φ.toEquiv.injective h))
  have hpr : φ qi ≠ φ qk := fun h => hdist.2.2 (congrArg Subtype.val (φ.toEquiv.injective h))
  obtain ⟨ψ, ⟨h0, h1, hinf⟩, _⟩ := existsUnique_sphere_normalize_three (φ qi) (φ qj) (φ qk) hpq hqr hpr
  exact ⟨φ.trans ψ, h0, h1, hinf⟩

def medianChart {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (⟨compSet M.curve (markMedian M i j k), (isClopen_compSet M.curve _).2⟩ :
      TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
  Classical.choose (exists_medianChart M hij hjk hik)

lemma medianChart_spec {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes i)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 0 ∧
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes j)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 1 ∧
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes k)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.infty :=
  Classical.choose_spec (exists_medianChart M hij hjk hik)

def threeMarkLift {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : M.curve.N) : AN.RiemannSphere :=
  medianChart M hij hjk hik
    ⟨specialPointOn (by simpa using M.genus_eq) (markMedian M i j k) z,
      specialPointOn_mk (by simpa using M.genus_eq) _ _⟩

lemma threeMarkLift_of_mem {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {z : M.curve.N} (hz : ConnectedComponents.mk z = markMedian M i j k) :
    threeMarkLift M hij hjk hik z = medianChart M hij hjk hik ⟨z, hz⟩ := by
  unfold threeMarkLift; congr 1
  exact Subtype.ext (specialPointOn_of_eq (by simpa using M.genus_eq) hz)

lemma threeMarkLift_of_ne {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {z : M.curve.N} (hz : ConnectedComponents.mk z ≠ markMedian M i j k) :
    threeMarkLift M hij hjk hik z =
      medianChart M hij hjk hik
        ⟨dir (by simpa using M.genus_eq) (Ne.symm hz),
          dir_mk (by simpa using M.genus_eq) (Ne.symm hz)⟩ := by
  unfold threeMarkLift; congr 1
  exact Subtype.ext (specialPointOn_of_ne (by simpa using M.genus_eq) hz)

lemma threeMarkLift_eq_of_ν_eq {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : M.curve.N} (hab : M.curve.ν a = M.curve.ν b) :
    threeMarkLift M hij hjk hik a = threeMarkLift M hij hjk hik b := by
  by_cases h : a = b
  · rw [h]
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  have hpair : M.curve.Paired a b := ⟨h, hab⟩
  have ha_br : a ∈ M.curve.branchPoints := ⟨b, hpair⟩
  have hb_br : b ∈ M.curve.branchPoints := ⟨a, hpair.symm⟩
  have hpa : M.curve.partner a = b := M.curve.partner_eq hpair
  have hpb : M.curve.partner b = a := M.curve.partner_eq hpair.symm
  have hcomp_ne : ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    rw [← hpa]; exact genus0_no_self_loop hgen ha_br
  set K₀ := markMedian M i j k
  by_cases haK : ConnectedComponents.mk a = K₀
  · have hbK : ConnectedComponents.mk b ≠ K₀ := fun hb => hcomp_ne (haK.trans hb.symm)
    rw [threeMarkLift_of_mem M hij hjk hik haK, threeMarkLift_of_ne M hij hjk hik hbK]
    congr 1
    exact Subtype.ext (dir_unique hgen (Ne.symm hbK) ha_br haK (hpa ▸ (side_spec hgen ha_br).2.1))
  · by_cases hbK : ConnectedComponents.mk b = K₀
    · rw [threeMarkLift_of_ne M hij hjk hik haK, threeMarkLift_of_mem M hij hjk hik hbK]
      congr 1
      exact Subtype.ext (dir_unique hgen (Ne.symm haK) hb_br hbK (hpb ▸ (side_spec hgen hb_br).2.1)).symm
    · rw [threeMarkLift_of_ne M hij hjk hik haK, threeMarkLift_of_ne M hij hjk hik hbK]
      congr 1; apply Subtype.ext
      have hpa_ne : ConnectedComponents.mk (M.curve.partner a) ≠ K₀ := by rw [hpa]; exact hbK
      have h1 := dir_eq_of_paired hgen ha_br haK hpa_ne
      have h2 : dir hgen (Ne.symm hpa_ne) = dir hgen (Ne.symm hbK) := by
        refine dir_unique hgen (Ne.symm hbK) (dir_mem_branchPoints hgen (Ne.symm hpa_ne))
          (dir_mk hgen (Ne.symm hpa_ne)) ?_
        have hmem := mem_side_dir hgen (Ne.symm hpa_ne)
        have hmk : ConnectedComponents.mk (M.curve.partner a) = ConnectedComponents.mk b :=
          congrArg ConnectedComponents.mk hpa
        exact hmk ▸ hmem
      exact h1.trans h2

def threeMarkMap {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c : M.curve.C) : AN.RiemannSphere :=
  threeMarkLift M hij hjk hik (Classical.choose (M.curve.ν_surjective c))

lemma threeMarkMap_comp_ν {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : M.curve.N) :
    threeMarkMap M hij hjk hik (M.curve.ν z) = threeMarkLift M hij hjk hik z :=
  threeMarkLift_eq_of_ν_eq M hij hjk hik (Classical.choose_spec (M.curve.ν_surjective (M.curve.ν z)))

lemma threeMarkMap_mark_i {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark i) = OnePoint.some 0 := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes i), threeMarkMap_comp_ν]
  exact (medianChart_spec M hij hjk hik).1

lemma threeMarkMap_mark_j {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark j) = OnePoint.some 1 := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes j), threeMarkMap_comp_ν]
  exact (medianChart_spec M hij hjk hik).2.1

lemma threeMarkMap_mark_k {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark k) = OnePoint.infty := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes k), threeMarkMap_comp_ν]
  exact (medianChart_spec M hij hjk hik).2.2

lemma threeMarkLift_holomorphic {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (threeMarkLift M hij hjk hik) := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  set K₀ := markMedian M i j k
  intro x
  by_cases hx : ConnectedComponents.mk x = K₀
  · have hopen : IsOpen (compSet M.curve K₀) := (isClopen_compSet M.curve K₀).2
    have hU : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y : (⟨compSet M.curve K₀, hopen⟩ : TopologicalSpace.Opens M.curve.N) =>
          medianChart M hij hjk hik y) ⟨x, hx⟩ :=
      (medianChart M hij hjk hik).contMDiff ⟨x, hx⟩
    have hval : (fun y : (⟨compSet M.curve K₀, hopen⟩ : TopologicalSpace.Opens M.curve.N) =>
        threeMarkLift M hij hjk hik y.1) = fun y => medianChart M hij hjk hik y :=
      funext fun y => threeMarkLift_of_mem M hij hjk hik y.2
    rw [← hval] at hU
    exact contMDiffAt_subtype_iff.1 hU
  · have hopen : IsOpen (compSet M.curve (ConnectedComponents.mk x)) :=
      (isClopen_compSet M.curve _).2
    have hev : threeMarkLift M hij hjk hik =ᶠ[𝓝 x]
        fun _ => threeMarkLift M hij hjk hik x := by
      filter_upwards [hopen.mem_nhds rfl] with y hy
      change ConnectedComponents.mk y = ConnectedComponents.mk x at hy
      have hy' : ConnectedComponents.mk y ≠ K₀ := hy ▸ hx
      rw [threeMarkLift_of_ne M hij hjk hik hy', threeMarkLift_of_ne M hij hjk hik hx]
      congr 1; apply Subtype.ext
      exact dir_unique hgen (Ne.symm hx) (dir_mem_branchPoints hgen (Ne.symm hy'))
        (dir_mk hgen (Ne.symm hy')) (hy ▸ mem_side_dir hgen (Ne.symm hy'))
    exact contMDiffAt_const.congr_of_eventuallyEq hev

lemma threeMarkMap_continuous {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Continuous (threeMarkMap M hij hjk hik) := by
  rw [M.curve.isQuotientMap.continuous_iff]
  have heq : threeMarkMap M hij hjk hik ∘ M.curve.ν = threeMarkLift M hij hjk hik :=
    funext (threeMarkMap_comp_ν M hij hjk hik)
  rw [heq]
  exact (threeMarkLift_holomorphic M hij hjk hik).continuous

lemma contMDiff_to_opens {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    {U : TopologicalSpace.Opens N} {f : M → U}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (f x : N))) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  have h := contMDiffAt_iff.1 (hf x)
  rw [contMDiffAt_iff]
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
