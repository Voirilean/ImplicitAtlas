import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.RegularValue
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Marking
import ImplicitAtlas.Impl.Full.GW.IsoLift.Basic
import ImplicitAtlas.Impl.Full.DM.CurveIsomorphismClasses.Basic
import ImplicitAtlas.Impl.Full.GW.DomainStabilization.Finite

/-!
# Domain stabilization (Pardon arXiv:1309.2370v6, §9.2)

Every stable map admits an incidence divisor meeting it transversely whose preimage, added as
marked points, stabilizes the domain.  If the domain is already Deligne–Mumford stable the empty
divisor works; otherwise we take small disks around regular points, three on every unstable
component of the domain.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

namespace ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main

open ImplicitAtlas.Impl.Full.GW.DomainStabilization

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X]
  {M : ClosedSymplectic V X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

private lemma fin_append_eq_sum_elim {α : Type*} {n r : ℕ} (f : Fin n → α) (g : Fin r → α) :
    Fin.append f g = Sum.elim f g ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private lemma exists_pairwise_disjoint_open_nhds [T2Space X] {k : ℕ} (x : Fin k → X)
    (hx : Function.Injective x) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, x i ∈ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  classical
  have hsep : ∀ i j : Fin k, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x i ∈ A ∧ x j ∈ B ∧
      (i ≠ j → Disjoint A B) := by
    intro i j
    by_cases h : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, trivial, fun hne => (hne h).elim⟩
    · obtain ⟨A, B, hA, hB, ha, hb, hd⟩ := t2_separation (hx.ne h)
      exact ⟨A, B, hA, hB, ha, hb, fun _ => hd⟩
  choose A B hA hB ha hb hd using hsep
  refine ⟨fun i => (⋂ j, A i j) ∩ ⋂ j, B j i, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · exact (isOpen_iInter_of_finite fun j => hA i j).inter
      (isOpen_iInter_of_finite fun j => hB j i)
  · exact ⟨mem_iInter.mpr fun j => ha i j, mem_iInter.mpr fun j => hb j i⟩
  · exact Disjoint.mono (inter_subset_left.trans (iInter_subset _ j))
      (inter_subset_right.trans (iInter_subset _ i)) (hd i j hij)

private lemma exists_nonconst_component_of_not_isStable (b : StableMap J β g n)
    (hns : ¬ DM.IsStable (markedRelation g n) b.domain) :
    ∃ K : ConnectedComponents b.domain.curve.N, ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y := by
  classical
  letI : T2Space X := M.hausdorff
  by_contra hall
  push_neg at hall
  have hconst_u : ∀ c₁ c₂ : b.domain.curve.C, b.u c₁ = b.u c₂ := by
    intro c₁ c₂
    let S : Set b.domain.curve.C := {c | b.u c = b.u c₁}
    have hu_cont : Continuous b.u :=
      b.domain.curve.isQuotientMap.continuous_iff.mpr b.hol.1.continuous
    have hS_closed : IsClosed S := isClosed_singleton.preimage hu_cont
    have hS_open : IsOpen S := by
      rw [b.domain.curve.isQuotientMap.isOpen_preimage.symm]
      rw [isOpen_iff_forall_mem_open]
      intro z hz
      refine ⟨E b.domain (ConnectedComponents.mk z), ?_, (isClopen_E b.domain _).isOpen, rfl⟩
      intro w hw
      change b.u (b.domain.curve.ν w) = b.u c₁
      have heq := hall (ConnectedComponents.mk z) w hw z rfl
      exact heq.trans hz
    haveI : ConnectedSpace b.domain.curve.C := b.domain.curve.connected
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hne : S.Nonempty := ⟨c₁, rfl⟩
    have huniv : S = Set.univ := hclopen.eq_univ hne
    have hmem : c₂ ∈ S := huniv ▸ Set.mem_univ c₂
    exact hmem.symm
  apply hns
  have hst_set : {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
      (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z}.Finite :=
    b.stable
  haveI : Finite {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
      (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z} :=
    hst_set.to_subtype
  let Φ : automorphismGroup (markedRelation g n) b.domain →
      {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
        (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z} :=
    fun τ =>
      ⟨τ.1,
        by
          obtain ⟨ψ, hψ⟩ := Set.mem_range.mp τ.2.1
          exact ⟨ψ.lift, fun z => by rw [← hψ]; exact ψ.hom_ν z⟩,
        τ.2.2,
        fun z => hconst_u (τ.1 z) z⟩
  exact Finite.of_injective Φ (fun τ₁ τ₂ h => Subtype.ext (congrArg (fun x => x.1) h))

private lemma exists_regular_tuple [T2Space X] (b : StableMap J β g n)
    (L : List (ConnectedComponents b.domain.curve.N))
    (hnc : ∀ K ∈ L, ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y) :
    ∃ z : Fin L.length → b.domain.curve.N,
      (∀ j, z j ∈ E b.domain (L.get j)) ∧
      Function.Injective (fun j => (b.u ∘ b.domain.curve.ν) (z j)) ∧
      (∀ j, (b.u ∘ b.domain.curve.ν) (z j) ∉ b.u '' specialPoints b.domain) ∧
      (∀ j w, (b.u ∘ b.domain.curve.ν) w = (b.u ∘ b.domain.curve.ν) (z j) → w ∉ crit b) := by
  classical
  induction L with
  | nil =>
    refine ⟨fun j => j.elim0, fun j => j.elim0, ?_, fun j => j.elim0, fun j => j.elim0⟩
    intro j
    exact j.elim0
  | cons K L ih =>
    obtain ⟨z, h1, h2, h3, h4⟩ := ih fun K' hK' => hnc K' (List.mem_cons_of_mem _ hK')
    have hsp_fin : (b.u '' specialPoints b.domain).Finite :=
      (b.domain.curve.nodes_finite.union (Set.finite_range b.domain.mark)).image b.u
    have hF_fin : ((b.u '' specialPoints b.domain) ∪
        Set.range fun j => (b.u ∘ b.domain.curve.ν) (z j)).Finite :=
      hsp_fin.union (Set.finite_range _)
    obtain ⟨z₀, hz₀E, hz₀_notF, hz₀crit⟩ :=
      exists_regular_point_avoiding b K (hnc K (List.mem_cons_self K L)) hF_fin
    have hz₀spec : (b.u ∘ b.domain.curve.ν) z₀ ∉ b.u '' specialPoints b.domain :=
      fun h => hz₀_notF (Or.inl h)
    have hz₀F : (b.u ∘ b.domain.curve.ν) z₀ ∉
        Set.range fun j => (b.u ∘ b.domain.curve.ν) (z j) := fun h => hz₀_notF (Or.inr h)
    refine ⟨Fin.cons z₀ z, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hz₀E
      · exact fun k => h1 k
    · intro j k hjk
      revert hjk
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
      · exact fun _ => rfl
      · intro hjk
        exact (hz₀F ⟨k, hjk.symm⟩).elim
      · intro hjk
        exact (hz₀F ⟨j, hjk⟩).elim
      · intro hjk
        exact congrArg Fin.succ (h2 hjk)
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hz₀spec
      · exact fun k => h3 k
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hz₀crit
      · exact fun k => h4 k

private lemma transverse_disjointUnionDivisor [T2Space X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : IsManifold 𝓘(ℝ, V) ∞ X) (hF : FiniteDimensional ℝ V) {A : MarkedCurve g n}
    {u : A.curve.C → X}
    (hsmooth : A.curve.IsSmooth 𝓘(ℝ, V) u) (D : ι → IncidenceDivisor V X)
    (hdisj : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (htr : ∀ i, TransverseToDivisor (D i) A u) :
    TransverseToDivisor (disjointUnionDivisor hM hF D hdisj) A u := by
  classical
  refine ⟨hsmooth, ?_, ?_⟩
  · ext z
    simp only [disjointUnionDivisor, Set.preimage_iUnion, mem_iUnion, mem_preimage,
      mem_empty_iff_false, iff_false, not_exists]
    intro i hi
    have : z ∈ u ⁻¹' (D i).bdry := hi
    rw [(htr i).2.1] at this
    exact this
  · intro z hz
    have hz' : ∃ i, u z ∈ (D i).carrier := by simpa [disjointUnionDivisor] using hz
    obtain ⟨i, hi⟩ := hz'
    obtain ⟨hzs, hsurj⟩ := (htr i).2.2 z hi
    refine ⟨hzs, ?_⟩
    have htan : (disjointUnionDivisor hM hF D hdisj).tangent (u z) = (D i).tangent (u z) := by
      have hx : ∃ j, u z ∈ (D j).carrier := ⟨i, hi⟩
      show (if h : ∃ j, u z ∈ (D j).carrier then (D h.choose).tangent (u z) else ⊤) = _
      rw [dif_pos hx]
      have hj : hx.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hx.choose_spec hi
      rw [hj]
    rw [normalDerivative_surjective_iff] at hsurj ⊢
    rw [htan]
    exact hsurj

private lemma markedCurve_ext (A B : MarkedCurve g n) (hc : A.curve = B.curve)
    (hm : HEq A.mark B.mark) : A = B := by
  cases A
  cases B
  cases hc
  cases hm
  rfl

/-- Every stable map admits a stabilizing incidence divisor. -/
theorem proved : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type}
    [TopologicalSpace X] [ChartedSpace V X] (W : ClosedSymplectic V X) (J : TameJ W) (β : H₂ X)
    (g n : ℕ) (a : StableMap J β g n), DomainStabilization a := by
  intro V _ _ X _ _ W J β g n a
  classical
  haveI := W.hausdorff
  haveI := W.symp.manifold
  by_cases hst0 : DM.IsStable (markedRelation g n) a.domain
  · let D₀ : IncidenceDivisor V X := emptyDivisor W.symp.manifold W.symp.finite
    have htr₀ : TransverseToDivisor D₀ a.domain a.u := ⟨a.hol.1, rfl, fun _ hz => hz.elim⟩
    haveI : IsEmpty ↥(a.u ⁻¹' D₀.carrier) := ⟨fun z => z.2.elim⟩
    refine ⟨D₀, 0, (meetsExactly_iff D₀ a.domain a.u 0).mpr
      ⟨htr₀, ⟨Equiv.equivOfIsEmpty _ _⟩⟩, fun e => ?_⟩
    have hm : (Fin.append a.domain.mark fun i : Fin 0 => (e.symm i).val) = a.domain.mark := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun j => j.elim0) i
      rw [Fin.append_left]
      rfl
    have h : legalMarks a.domain.curve.ν
        (Fin.append a.domain.mark fun i : Fin 0 => (e.symm i).val) := by
      rw [hm]
      exact a.domain.legal
    refine ⟨h, ?_⟩
    have hA : (MarkedCurve.mk (g := g) (n := n + 0) a.domain.curve
        (Fin.append a.domain.mark fun i : Fin 0 => (e.symm i).val) h a.domain.genus_eq)
        = a.domain := markedCurve_ext _ _ rfl (heq_of_eq hm)
    rw [hA]
    exact (ImplicitAtlas.Full.DM.isStable_iff g n a.domain @ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved).mp hst0
  · haveI : LocallyConnectedSpace a.domain.curve.N := locallyConnected a.domain
    haveI : Finite (ConnectedComponents a.domain.curve.N) :=
      finite_connectedComponents a.domain.curve.N
    letI := Fintype.ofFinite (ConnectedComponents a.domain.curve.N)
    obtain ⟨L, hLpos, hLnc, hL3⟩ : ∃ L : List (ConnectedComponents a.domain.curve.N),
        0 < L.length ∧
        (∀ K ∈ L, ∃ x ∈ E a.domain K, ∃ y ∈ E a.domain K,
          (a.u ∘ a.domain.curve.ν) x ≠ (a.u ∘ a.domain.curve.ν) y) ∧
        (∀ K, DM.unstableRational a.domain K → 3 ≤ L.count K) := by
      set S_un : Finset (ConnectedComponents a.domain.curve.N) :=
        Finset.univ.filter fun K => DM.unstableRational a.domain K with hS_un
      by_cases hne : S_un.Nonempty
      · refine ⟨S_un.toList.flatMap fun K => [K, K, K], ?_, ?_, ?_⟩
        · obtain ⟨K, hK⟩ := hne
          refine List.length_pos_of_mem (a := K) (List.mem_flatMap.mpr ⟨K, ?_, ?_⟩)
          · exact Finset.mem_toList.mpr hK
          · simp
        · intro K hK
          obtain ⟨K', hK', hmem⟩ := List.mem_flatMap.mp hK
          have hKK' : K = K' := by simpa using hmem
          subst hKK'
          have := Finset.mem_toList.mp hK'
          rw [hS_un, Finset.mem_filter] at this
          exact nonconst_on_E a K this.2
        · intro K hK
          have hmem : K ∈ S_un.toList := by
            rw [Finset.mem_toList, hS_un, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hK⟩
          have hsub : [K, K, K].Sublist (S_un.toList.flatMap fun K => [K, K, K]) := by
            rw [List.flatMap_def]
            exact List.sublist_flatten_of_mem (List.mem_map_of_mem _ hmem)
          have := hsub.count_le K
          simpa using this
      · obtain ⟨K₀, hK₀⟩ := exists_nonconst_component_of_not_isStable a hst0
        refine ⟨[K₀], by simp, ?_, ?_⟩
        · intro K hK
          have hKK : K = K₀ := by simpa using hK
          subst hKK
          exact hK₀
        · intro K hK
          exact (hne ⟨K, by rw [hS_un, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hK⟩⟩).elim
    obtain ⟨z, hzE, hzinj, hzspec, hzcrit⟩ := exists_regular_tuple a L hLnc
    let x : Fin L.length → X := fun j => (a.u ∘ a.domain.curve.ν) (z j)
    obtain ⟨U, hUo, hxU, hUdisj⟩ := exists_pairwise_disjoint_open_nhds x hzinj
    have hdisk : ∀ j, ∃ D : IncidenceDivisor V X, x j ∈ D.interior ∧ D.carrier ⊆ U j ∧
        TransverseToDivisor D a.domain a.u := fun j =>
      exists_isolated_disk_at_regular a ⟨z j, rfl⟩ (hzcrit j) (hzspec j) (hUo j) (hxU j)
    choose D_fam hxD hDU hDtr using hdisk
    have hDdisj : Pairwise fun i j => Disjoint (D_fam i).carrier (D_fam j).carrier :=
      fun i j hij => Disjoint.mono (hDU i) (hDU j) (hUdisj hij)
    let D : IncidenceDivisor V X :=
      disjointUnionDivisor W.symp.manifold W.symp.finite D_fam hDdisj
    have htr : TransverseToDivisor D a.domain a.u :=
      transverse_disjointUnionDivisor W.symp.manifold W.symp.finite a.hol.1 D_fam hDdisj hDtr
    have hfin : (a.u ⁻¹' D.carrier).Finite := finite_preimage_of_transverse D a.domain a.u htr
    haveI : Finite ↥(a.u ⁻¹' D.carrier) := hfin.to_subtype
    obtain ⟨r, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ↥(a.u ⁻¹' D.carrier)
    refine ⟨D, r, (meetsExactly_iff D a.domain a.u r).mpr ⟨htr, ⟨e₀⟩⟩, fun e => ?_⟩
    set y : Fin r → a.domain.curve.C := fun i => (e.symm i).val with hy_def
    have hyspec : ∀ i, y i ∉ specialPoints a.domain := fun i =>
      (htr.2.2 (y i) (e.symm i).2).1
    have hleg : legalMarks a.domain.curve.ν (Fin.append a.domain.mark y) := by
      refine ⟨?_, ?_⟩
      · intro i j
        refine Fin.addCases (fun k => ?_) (fun l => ?_) i <;>
          refine Fin.addCases (fun k' => ?_) (fun l' => ?_) j
        · simp only [Fin.append_left]
          intro h
          rw [a.domain.legal.1 h]
        · simp only [Fin.append_left, Fin.append_right]
          intro h
          exact (hyspec l' (Or.inr ⟨k, h⟩)).elim
        · simp only [Fin.append_left, Fin.append_right]
          intro h
          exact (hyspec l (Or.inr ⟨k', h.symm⟩)).elim
        · simp only [Fin.append_right]
          intro h
          rw [e.symm.injective (Subtype.ext h)]
      · intro i
        refine Fin.addCases (fun k => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact a.domain.legal.2 k
        · rw [Fin.append_right]
          rintro ⟨p, q, hpq, hp, hq⟩
          exact hyspec j (Or.inl ⟨p, q, hpq, hp, hq⟩)
    refine ⟨hleg, ?_⟩
    have hy_leg : legalMarks a.domain.curve.ν
        (Sum.elim a.domain.mark y ∘ finSumFinEquiv.symm) :=
      fin_append_eq_sum_elim a.domain.mark y ▸ hleg
    have hA : (MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
        (Fin.append a.domain.mark y) hleg a.domain.genus_eq)
        = addMarks a.domain r y hy_leg :=
      markedCurve_ext _ _ rfl (heq_of_eq (fin_append_eq_sum_elim a.domain.mark y))
    rw [hA]
    have hxD' : ∀ j, a.domain.curve.ν (z j) ∈ a.u ⁻¹' D.carrier := fun j => by
      show a.u (a.domain.curve.ν (z j)) ∈ ⋃ i, (D_fam i).carrier
      exact mem_iUnion.mpr ⟨j, (hxD j).1⟩
    have hr : 0 < r := by
      have := e₀ ⟨_, hxD' ⟨0, hLpos⟩⟩
      exact lt_of_le_of_lt (Nat.zero_le _) this.2
    have hno : ∀ K, ¬ DM.unstableRational (addMarks a.domain r y hy_leg) K := by
      intro K hK'
      by_cases hK : DM.unstableRational a.domain K
      · have hidx_card : (Finset.univ.filter fun j : Fin L.length => L.get j = K).card
            = L.count K := by
          have haux : ∀ l : List (ConnectedComponents a.domain.curve.N),
              (Finset.univ.filter fun j : Fin l.length => l.get j = K).card = l.count K := by
            intro l
            induction l with
            | nil => rfl
            | cons c l ih =>
              rw [List.count_cons, ← ih, Finset.card_filter, Finset.card_filter]
              show (∑ j : Fin (l.length + 1), if (c :: l).get j = K then 1 else 0) = _
              rw [Fin.sum_univ_succ, add_comm]
              simp
          exact haux L
        set P : Set a.domain.curve.N := z '' {j | L.get j = K} with hP
        have hzi : Function.Injective z := fun i j hij => hzinj (by
          show (a.u ∘ a.domain.curve.ν) (z i) = (a.u ∘ a.domain.curve.ν) (z j)
          rw [hij])
        have hPcard : 3 ≤ P.ncard := by
          rw [hP, Set.ncard_image_of_injective _ hzi]
          have : {j : Fin L.length | L.get j = K}.ncard = L.count K := by
            rw [← hidx_card, Set.ncard_eq_toFinset_card']
            congr 1
            ext j
            simp
          rw [this]
          exact hL3 K hK
        have hsub : P ⊆ DM.specialOn (addMarks a.domain r y hy_leg) K := by
          rintro _ ⟨j, hj, rfl⟩
          have hjK : L.get j = K := hj
          refine ⟨by rw [← hjK]; exact hzE j, Or.inr ?_⟩
          refine ⟨finSumFinEquiv (Sum.inr (e ⟨_, hxD' j⟩)), ?_⟩
          rw [addMarks_new]
          show (e.symm (e ⟨_, hxD' j⟩)).val = a.domain.curve.ν (z j)
          rw [e.symm_apply_apply]
        have h3 : 3 ≤ (DM.specialOn (addMarks a.domain r y hy_leg) K).ncard :=
          le_trans hPcard (Set.ncard_le_ncard hsub
            (specialOn_finite (addMarks a.domain r y hy_leg) K))
        have h2 := hK'.2.2
        omega
      · exact not_unstable_addMarks_of_not_unstable a.domain y hy_leg K hK hK'
    exact (ImplicitAtlas.Full.DM.isStable_iff g (n + r) _ @ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved).mp
      (stable_of_noUnstable _ (by omega) hno)

end ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main
