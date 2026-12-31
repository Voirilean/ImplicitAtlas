import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.DualTree

/-!
# Genus-0 Dual Tree Half-Trees and Directions

Constructs the canonical complementary half-trees `side hgen ha` associated to any branch point
`a ∈ Γ.branchPoints` of a genus-0 nodal curve `Γ`, establishes laminarity and disjointness, and
defines the unique direction `dir hgen hKL` from component `K` toward any distinct component `L`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

variable {Γ : NodalCurve}

/-- For a genus-0 nodal curve, removing any single node `Γ.ν a` disconnects the dual graph into
two complementary half-trees. -/
lemma genus0_exists_unique_cut (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ∃ S : Set (ConnectedComponents Γ.N),
      ConnectedComponents.mk a ∉ S ∧
      ConnectedComponents.mk (Γ.partner a) ∈ S ∧
      ∀ x : Γ.N, x ∈ Γ.branchPoints →
        ConnectedComponents.mk x ∈ S → ConnectedComponents.mk (Γ.partner x) ∉ S →
        x = Γ.partner a := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty Γ.N := ⟨a⟩
  haveI : Nonempty (ConnectedComponents Γ.N) := ⟨ConnectedComponents.mk a⟩
  let c : Γ.C := Γ.ν a
  have hc : c ∈ Γ.nodes := ⟨a, Γ.partner a, (Γ.paired_partner ha).1, rfl, (Γ.paired_partner ha).2.symm⟩
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  have hc_mem : c ∈ edges := (Set.Finite.mem_toFinset Γ.nodes_finite).2 hc
  let edges' : Finset Γ.C := edges.erase c
  let u : Γ.C → ConnectedComponents Γ.N := fun d =>
    if h : d ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose h) else Classical.arbitrary _
  let v : Γ.C → ConnectedComponents Γ.N := fun d =>
    if h : d ∈ Γ.nodes then ConnectedComponents.mk (Γ.partner (Classical.choose h))
    else Classical.arbitrary _
  have hnot_cut : ¬ ∀ S : Finset (ConnectedComponents Γ.N), S.Nonempty → Sᶜ.Nonempty →
      ∃ d ∈ edges', (u d ∈ S ∧ v d ∉ S) ∨ (v d ∈ S ∧ u d ∉ S) := by
    intro hcut'
    have hle := card_le_edges_add_one edges' u v hcut'
    have hcard_e' : edges'.card + 1 = edges.card := Finset.card_erase_add_one hc_mem
    have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
    have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
    have heq := genus0_numComponents_eq hgen
    omega
  push_neg at hnot_cut
  obtain ⟨S0, hS0ne, hS0cne, hS0nocross⟩ := hnot_cut
  have honly_c : ∀ x : Γ.N, x ∈ Γ.branchPoints →
      (ConnectedComponents.mk x ∈ S0 ∧ ConnectedComponents.mk (Γ.partner x) ∉ S0) →
      Γ.ν x = c := by
    intro x hx ⟨hxS, hpxS⟩
    by_contra hne
    have hxn : Γ.ν x ∈ Γ.nodes :=
      ⟨x, Γ.partner x, (Γ.paired_partner hx).1, rfl, (Γ.paired_partner hx).2.symm⟩
    have hx_mem : Γ.ν x ∈ edges' :=
      Finset.mem_erase.2 ⟨hne, (Set.Finite.mem_toFinset Γ.nodes_finite).2 hxn⟩
    have hno := hS0nocross (Γ.ν x) hx_mem
    set x0 : Γ.N := Classical.choose hxn
    obtain ⟨y0, hxy0, hx0ν, hy0ν⟩ := Classical.choose_spec hxn
    have hu : u (Γ.ν x) = ConnectedComponents.mk x0 := dif_pos hxn
    have hv : v (Γ.ν x) = ConnectedComponents.mk (Γ.partner x0) := dif_pos hxn
    have hx0_br : x0 ∈ Γ.branchPoints := ⟨y0, hxy0, hx0ν.trans hy0ν.symm⟩
    rw [hu, hv] at hno
    rcases Γ.fibre_le_two x0 (Γ.partner x0) x (Γ.paired_partner hx0_br).2 hx0ν with h1 | h2 | h3
    · exact absurd h1 (Γ.paired_partner hx0_br).1
    · rw [h2] at hno; exact hpxS (hno.1 hxS)
    · have hpx : Γ.partner x = x0 := by rw [← h3, Γ.partner_partner]
      rw [h3, ← hpx] at hno
      exact hpxS (hno.2 hxS)
  obtain ⟨x, hx_br, hxS, hpxS⟩ := exists_node_crossing_cut Γ (S0 : Set _)
    (Finset.coe_nonempty.2 hS0ne)
    (by obtain ⟨K, hK⟩ := hS0cne; exact ⟨K, Finset.mem_compl.1 hK⟩)
  have hxc : Γ.ν x = c := honly_c x hx_br ⟨hxS, hpxS⟩
  rcases Γ.fibre_le_two a (Γ.partner a) x (Γ.paired_partner ha).2 hxc.symm with h1 | h2 | h3
  · exact absurd h1 (Γ.paired_partner ha).1
  · subst h2
    refine ⟨(S0 : Set _)ᶜ, by simp only [Set.mem_compl_iff, not_not]; exact hxS, hpxS, ?_⟩
    intro y hy hyS hpyS
    have hpyS0 : ConnectedComponents.mk (Γ.partner y) ∈ S0 := by
      simpa only [Set.mem_compl_iff, not_not] using hpyS
    have hpy_br : Γ.partner y ∈ Γ.branchPoints := ⟨y, (Γ.paired_partner hy).symm⟩
    have hy_eq : Γ.ν (Γ.partner y) = c :=
      honly_c (Γ.partner y) hpy_br ⟨hpyS0, by rwa [Γ.partner_partner]⟩
    rw [Γ.ν_partner] at hy_eq
    rcases Γ.fibre_le_two a (Γ.partner a) y (Γ.paired_partner ha).2 hy_eq.symm with h4 | h5 | h6
    · exact absurd h4 (Γ.paired_partner ha).1
    · subst h5; exact absurd hxS hyS
    · exact h6.symm
  · have hpa : Γ.partner x = a := by rw [← h3, Γ.partner_partner]
    refine ⟨(S0 : Set _), hpa ▸ hpxS, h3 ▸ hxS, ?_⟩
    intro y hy hyS hpyS
    have hy_eq : Γ.ν y = c := honly_c y hy ⟨hyS, hpyS⟩
    rcases Γ.fibre_le_two a (Γ.partner a) y (Γ.paired_partner ha).2 hy_eq.symm with h4 | h5 | h6
    · exact absurd h4 (Γ.paired_partner ha).1
    · subst h5; exact absurd hyS (hpa ▸ hpxS)
    · exact h6.symm

lemma genus0_no_self_loop (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ConnectedComponents.mk a ≠ ConnectedComponents.mk (Γ.partner a) := by
  obtain ⟨S, haS, hpaS, _⟩ := genus0_exists_unique_cut hgen ha
  intro heq
  exact haS (heq ▸ hpaS)

lemma genus0_cut_unique (_hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (_ha : a ∈ Γ.branchPoints)
    {S₁ S₂ : Set (ConnectedComponents Γ.N)}
    (h1a : ConnectedComponents.mk a ∉ S₁) (h1p : ConnectedComponents.mk (Γ.partner a) ∈ S₁)
    (h1u : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ S₁ →
      ConnectedComponents.mk (Γ.partner x) ∉ S₁ → x = Γ.partner a)
    (h2a : ConnectedComponents.mk a ∉ S₂) (h2p : ConnectedComponents.mk (Γ.partner a) ∈ S₂)
    (h2u : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ S₂ →
      ConnectedComponents.mk (Γ.partner x) ∉ S₂ → x = Γ.partner a) :
    S₁ = S₂ := by
  have hsub : ∀ (A B : Set (ConnectedComponents Γ.N)),
      ConnectedComponents.mk a ∉ A → ConnectedComponents.mk (Γ.partner a) ∈ A →
      (∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ A →
        ConnectedComponents.mk (Γ.partner x) ∉ A → x = Γ.partner a) →
      ConnectedComponents.mk a ∉ B → ConnectedComponents.mk (Γ.partner a) ∈ B →
      (∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ B →
        ConnectedComponents.mk (Γ.partner x) ∉ B → x = Γ.partner a) →
      A ⊆ B := by
    intro A B hAa hAp hAu hBa hBp hBu
    by_contra hnot
    obtain ⟨K, hKA, hKB⟩ := Set.not_subset.1 hnot
    let D : Set (ConnectedComponents Γ.N) := A \ B
    have hDne : D.Nonempty := ⟨K, hKA, hKB⟩
    have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk (Γ.partner a), fun h => h.2 hBp⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut Γ D hDne hDcne
    by_cases hpxA : ConnectedComponents.mk (Γ.partner x) ∈ A
    · have hpxB : ConnectedComponents.mk (Γ.partner x) ∈ B := by
        by_contra hnotB; exact hpxD ⟨hpxA, hnotB⟩
      have hpx_br : Γ.partner x ∈ Γ.branchPoints := ⟨x, (Γ.paired_partner hx_br).symm⟩
      have hpx_eq : Γ.partner x = Γ.partner a :=
        hBu (Γ.partner x) hpx_br hpxB (by rw [Γ.partner_partner]; exact hxD.2)
      have hx_eq : x = a := by
        have := congrArg Γ.partner hpx_eq
        rwa [Γ.partner_partner, Γ.partner_partner] at this
      exact hAa (hx_eq ▸ hxD.1)
    · have hx_eq : x = Γ.partner a := hAu x hx_br hxD.1 hpxA
      exact hxD.2 (hx_eq ▸ hBp)
  exact Set.Subset.antisymm (hsub S₁ S₂ h1a h1p h1u h2a h2p h2u)
    (hsub S₂ S₁ h2a h2p h2u h1a h1p h1u)

/-- The canonical half-tree `side hgen ha` of components strictly beyond branch point `a`. -/
def side (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    Set (ConnectedComponents Γ.N) :=
  Classical.choose (genus0_exists_unique_cut hgen ha)

lemma side_spec (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ConnectedComponents.mk a ∉ side hgen ha ∧
    ConnectedComponents.mk (Γ.partner a) ∈ side hgen ha ∧
    ∀ x : Γ.N, x ∈ Γ.branchPoints →
      ConnectedComponents.mk x ∈ side hgen ha →
      ConnectedComponents.mk (Γ.partner x) ∉ side hgen ha →
      x = Γ.partner a :=
  Classical.choose_spec (genus0_exists_unique_cut hgen ha)

lemma partner_mem_branchPoints {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    Γ.partner a ∈ Γ.branchPoints := ⟨a, (Γ.paired_partner ha).symm⟩

lemma side_partner (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    side hgen (partner_mem_branchPoints ha) = (side hgen ha)ᶜ := by
  have hpa := partner_mem_branchPoints ha
  have hs := side_spec hgen ha
  have hsp := side_spec hgen hpa
  refine genus0_cut_unique hgen hpa hsp.1 hsp.2.1 hsp.2.2 ?_ ?_ ?_
  · simp only [Set.mem_compl_iff, not_not]; exact hs.2.1
  · rw [Γ.partner_partner]; exact hs.1
  · intro x hx hxS hpxS
    have hpx_mem : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
      simpa only [Set.mem_compl_iff, not_not] using hpxS
    have hpx_eq : Γ.partner x = Γ.partner a :=
      hs.2.2 (Γ.partner x) (partner_mem_branchPoints hx) hpx_mem (by rw [Γ.partner_partner]; exact hxS)
    have := congrArg Γ.partner hpx_eq
    rwa [Γ.partner_partner] at this

/-- Two distinct branch points on the same component have disjoint half-trees. -/
lemma side_disjoint_of_same_comp (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hcomp : ConnectedComponents.mk a = ConnectedComponents.mk b) (hne : a ≠ b) :
    Disjoint (side hgen ha) (side hgen hb) := by
  have hpa_ne_pb : Γ.partner a ≠ Γ.partner b := fun h => by
    have := congrArg Γ.partner h
    rw [Γ.partner_partner, Γ.partner_partner] at this
    exact hne this
  have hD_empty : (side hgen ha ∩ side hgen hb) = ∅ := by
    by_contra hneD
    have hDne : (side hgen ha ∩ side hgen hb).Nonempty := Set.nonempty_iff_ne_empty.2 hneD
    have hDcne : (side hgen ha ∩ side hgen hb)ᶜ.Nonempty :=
      ⟨ConnectedComponents.mk a, fun h => (side_spec hgen ha).1 h.1⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ :=
      exists_node_crossing_cut Γ (side hgen ha ∩ side hgen hb) hDne hDcne
    by_cases hpxa : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha
    · have hpxb : ConnectedComponents.mk (Γ.partner x) ∉ side hgen hb := fun h => hpxD ⟨hpxa, h⟩
      have hx_eq : x = Γ.partner b := (side_spec hgen hb).2.2 x hx_br hxD.2 hpxb
      have hpx_eq : Γ.partner x = b := by rw [hx_eq, Γ.partner_partner]
      rw [hpx_eq, ← hcomp] at hpxa
      exact (side_spec hgen ha).1 hpxa
    · have hx_eq : x = Γ.partner a := (side_spec hgen ha).2.2 x hx_br hxD.1 hpxa
      have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
      have hpxb : ConnectedComponents.mk (Γ.partner x) ∉ side hgen hb := by
        rw [hpx_eq, hcomp]; exact (side_spec hgen hb).1
      exact hpa_ne_pb (hx_eq.symm.trans ((side_spec hgen hb).2.2 x hx_br hxD.2 hpxb))
  exact Set.disjoint_iff_inter_eq_empty.2 hD_empty

lemma side_ssubset_of_adjacent (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hcomp : ConnectedComponents.mk b = ConnectedComponents.mk (Γ.partner a))
    (hne : b ≠ Γ.partner a) :
    side hgen hb ⊂ side hgen ha := by
  have hdisj := side_disjoint_of_same_comp hgen (partner_mem_branchPoints ha) hb hcomp.symm hne.symm
  rw [side_partner hgen ha] at hdisj
  have hsub : side hgen hb ⊆ side hgen ha := by
    intro K hK; by_contra hnot; exact Set.disjoint_left.1 hdisj hnot hK
  exact ⟨hsub, fun hge => (side_spec hgen hb).1 (hge (hcomp ▸ (side_spec hgen ha).2.1))⟩

lemma side_ssubset_of_mem_of_not_mem (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hb_in : ConnectedComponents.mk b ∈ side hgen ha)
    (ha_out : ConnectedComponents.mk a ∉ side hgen hb) :
    side hgen hb ⊂ side hgen ha := by
  have hsub : side hgen hb ⊆ side hgen ha := by
    by_contra hnot
    obtain ⟨K, hKb, hKa⟩ := Set.not_subset.1 hnot
    let D : Set (ConnectedComponents Γ.N) := side hgen hb \ side hgen ha
    have hDne : D.Nonempty := ⟨K, hKb, hKa⟩
    have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk b, fun h => (side_spec hgen hb).1 h.1⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut Γ D hDne hDcne
    by_cases hpxb : ConnectedComponents.mk (Γ.partner x) ∈ side hgen hb
    · have hpxa : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
        by_contra hnotA; exact hpxD ⟨hpxb, hnotA⟩
      have hpx_eq : Γ.partner x = Γ.partner a :=
        (side_spec hgen ha).2.2 (Γ.partner x) (partner_mem_branchPoints hx_br) hpxa
          (by rw [Γ.partner_partner]; exact hxD.2)
      have hx_eq : x = a := by
        have := congrArg Γ.partner hpx_eq
        rwa [Γ.partner_partner, Γ.partner_partner] at this
      exact ha_out (hx_eq ▸ hxD.1)
    · have hx_eq : x = Γ.partner b := (side_spec hgen hb).2.2 x hx_br hxD.1 hpxb
      have hpx_eq : Γ.partner x = b := by rw [hx_eq, Γ.partner_partner]
      have hpx_in_a : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := hpx_eq ▸ hb_in
      have hpx_eq' : Γ.partner x = Γ.partner a :=
        (side_spec hgen ha).2.2 (Γ.partner x) (partner_mem_branchPoints hx_br) hpx_in_a
          (by rw [Γ.partner_partner]; exact hxD.2)
      have hba : b = Γ.partner a := hpx_eq.symm.trans hpx_eq'
      have hpba : Γ.partner b = a := by rw [hba, Γ.partner_partner]
      exact ha_out (hpba ▸ (side_spec hgen hb).2.1)
  exact ⟨hsub, fun hge => (side_spec hgen hb).1 (hge hb_in)⟩

lemma existsUnique_dir (hgen : Γ.arithmeticGenus = 0)
    (K L : ConnectedComponents Γ.N) (hKL : K ≠ L) :
    ∃! a : Γ.N, ∃ ha : a ∈ Γ.branchPoints,
      ConnectedComponents.mk a = K ∧ L ∈ side hgen ha := by
  let S : Set (ConnectedComponents Γ.N) :=
    {M | M = K ∨ ∃ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = K ∧ M ∈ side hgen ha}
  have hL_mem : L ∈ S := by
    by_contra hLnot
    have hSne : S.Nonempty := ⟨K, Or.inl rfl⟩
    have hScne : Sᶜ.Nonempty := ⟨L, hLnot⟩
    obtain ⟨x, hx_br, hxS, hpxS⟩ := exists_node_crossing_cut Γ S hSne hScne
    rcases hxS with hxK | ⟨a, ha_br, haK, hxa⟩
    · exact hpxS (Or.inr ⟨x, hx_br, hxK, (side_spec hgen hx_br).2.1⟩)
    · have hpx_not_side : ConnectedComponents.mk (Γ.partner x) ∉ side hgen ha_br := fun h =>
        hpxS (Or.inr ⟨a, ha_br, haK, h⟩)
      have hx_eq : x = Γ.partner a := (side_spec hgen ha_br).2.2 x hx_br hxa hpx_not_side
      have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
      exact hpxS (Or.inl (hpx_eq ▸ haK))
  rcases hL_mem with hLK | ⟨a, ha_br, haK, hLa⟩
  · exact absurd hLK.symm hKL
  · refine ⟨a, ⟨ha_br, haK, hLa⟩, ?_⟩
    rintro b ⟨hb_br, hbK, hLb⟩
    by_contra hba
    exact Set.disjoint_left.1
      (side_disjoint_of_same_comp hgen hb_br ha_br (hbK.trans haK.symm) hba) hLb hLa

/-- The unique branch point in component `K` pointing toward `L` (when `K ≠ L`). -/
def dir (hgen : Γ.arithmeticGenus = 0) {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) : Γ.N :=
  Classical.choose (existsUnique_dir hgen K L hKL)

lemma dir_mem_branchPoints (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) : dir hgen hKL ∈ Γ.branchPoints :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.1

lemma dir_mk (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    ConnectedComponents.mk (dir hgen hKL) = K :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.2.1

lemma mem_side_dir (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    L ∈ side hgen (dir_mem_branchPoints hgen hKL) :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.2.2

lemma dir_unique (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) (haK : ConnectedComponents.mk a = K)
    (hLa : L ∈ side hgen ha) : a = dir hgen hKL :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).2 a ⟨ha, haK, hLa⟩

lemma compl_side_dir_subset (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    (side hgen (dir_mem_branchPoints hgen hKL))ᶜ ⊆
      side hgen (dir_mem_branchPoints hgen hKL.symm) := by
  let a := dir hgen hKL
  let b := dir hgen hKL.symm
  have ha := dir_mem_branchPoints hgen hKL
  have hb := dir_mem_branchPoints hgen hKL.symm
  have hK_in_b : ConnectedComponents.mk a ∈ side hgen hb := by
    rw [dir_mk hgen hKL]; exact mem_side_dir hgen hKL.symm
  have hL_in_a : ConnectedComponents.mk b ∈ side hgen ha := by
    rw [dir_mk hgen hKL.symm]; exact mem_side_dir hgen hKL
  by_cases hab : b = Γ.partner a
  · have hside_eq : side hgen hb = (side hgen ha)ᶜ := by
      have := side_partner hgen ha; convert this using 2
    rw [hside_eq]
  · rw [← side_partner hgen ha]
    have hpa_br := partner_mem_branchPoints ha
    have h_not : ConnectedComponents.mk b ∉ side hgen hpa_br := by
      rw [side_partner hgen ha]; simp only [Set.mem_compl_iff, not_not]; exact hL_in_a
    by_cases hpa_in_b : ConnectedComponents.mk (Γ.partner a) ∈ side hgen hb
    · exact (side_ssubset_of_mem_of_not_mem hgen hb hpa_br hpa_in_b h_not).1
    · have ha_eq : a = Γ.partner b := (side_spec hgen hb).2.2 a ha hK_in_b hpa_in_b
      have hb_eq : b = Γ.partner a := by rw [ha_eq, Γ.partner_partner]
      exact absurd hb_eq hab

lemma dir_eq_of_paired (hgen : Γ.arithmeticGenus = 0)
    {K : ConnectedComponents Γ.N} {x : Γ.N} (hx : x ∈ Γ.branchPoints)
    (hxK : ConnectedComponents.mk x ≠ K) (hpxK : ConnectedComponents.mk (Γ.partner x) ≠ K) :
    dir hgen hxK.symm = dir hgen hpxK.symm := by
  let a := dir hgen hxK.symm
  have ha := dir_mem_branchPoints hgen hxK.symm
  have hx_in : ConnectedComponents.mk x ∈ side hgen ha := mem_side_dir hgen hxK.symm
  have hpx_in : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
    by_contra hnot
    have hx_eq : x = Γ.partner a := (side_spec hgen ha).2.2 x hx hx_in hnot
    have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
    exact hpxK (hpx_eq ▸ dir_mk hgen hxK.symm)
  exact dir_unique hgen hpxK.symm ha (dir_mk hgen hxK.symm) hpx_in

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
