import ImplicitAtlas.Impl.Full.DM.RigidifiedNeighborhood.Basic

/-! Pardon, Def. 9.1.3 and footnote 30. The nearby-centre condition below
is essential: a filter at each point by itself does not imply locality. -/
noncomputable section
namespace ImplicitAtlas.Full.DM

universe u
variable {M : Type u}

/-- The interior test used in footnote 30. -/
def presentsBasis [TopologicalSpace M] (N : M → Set (Set M)) : Prop :=
  ∀ x U, x ∈ interior U ↔ ∃ V ∈ N x, V ⊆ U

def localOpen (N : M → Set (Set M)) (U : Set M) : Prop :=
  ∀ x ∈ U, ∃ V ∈ N x, V ⊆ U

theorem basisOpen_iff {X : Type} (N P : X → Set (Set X))
    (h : ∀ x, mutuallyCofinal (N x) (P x)) (U : Set X) :
    (∀ x ∈ U, ∃ V ∈ N x, V ⊆ U) ↔ (∀ x ∈ U, ∃ V ∈ P x, V ⊆ U) := by
  constructor
  · intro hn x hx
    obtain ⟨V, hv, hV⟩ := hn x hx
    obtain ⟨W, hw, hW⟩ := (h x).1 V hv
    exact ⟨W, hw, hW.trans hV⟩
  · intro hp x hx
    obtain ⟨V, hv, hV⟩ := hp x hx
    obtain ⟨W, hw, hW⟩ := (h x).2 V hv
    exact ⟨W, hw, hW.trans hV⟩

def nearRefines (N : M → Set (Set M)) : Prop :=
  ∀ x U, U ∈ N x → ∃ V ∈ N x, ∀ y ∈ V, ∃ W ∈ N y, W ⊆ U

structure BasisLaws (N : M → Set (Set M)) : Prop where
  nonempty : ∀ x, (N x).Nonempty
  centred : ∀ x U, U ∈ N x → x ∈ U
  directed : ∀ x U, U ∈ N x → ∀ V ∈ N x, ∃ W ∈ N x, W ⊆ U ∩ V
  nearby : nearRefines N

variable {N : M → Set (Set M)}

def basisTopology (N : M → Set (Set M)) (h : BasisLaws N) : TopologicalSpace M where
  IsOpen := localOpen N
  isOpen_univ x _ := (h.nonempty x).elim fun V hv => ⟨V,hv,Set.subset_univ _⟩
  isOpen_inter U V hu hv x hx := by
    obtain ⟨A,ha,hA⟩ := hu x hx.1
    obtain ⟨B,hb,hB⟩ := hv x hx.2
    obtain ⟨W,hw,hW⟩ := h.directed x A ha B hb
    exact ⟨W,hw,hW.trans (Set.inter_subset_inter hA hB)⟩
  isOpen_sUnion S hs x hx := by
    obtain ⟨V,hv,hx⟩ := hx
    obtain ⟨W,hw,hW⟩ := hs V hv x hx
    exact ⟨W,hw,hW.trans (Set.subset_sUnion_of_mem hv)⟩

theorem basisTopology_presents (h : BasisLaws N) : @presentsBasis M (basisTopology N h) N := by
  letI := basisTopology N h
  intro x U
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff]
  constructor
  · rintro ⟨V,hs,ho,hx⟩
    obtain ⟨W,hw,hW⟩ := (show localOpen N V from ho) x hx
    exact ⟨W,hw,hW.trans hs⟩
  · intro hx
    refine ⟨{y | ∃ V ∈ N y, V ⊆ U}, ?_, ?_, hx⟩
    · rintro y ⟨V,hv,hV⟩
      exact hV (h.centred y V hv)
    · change localOpen N _
      rintro y ⟨V,hv,hV⟩
      obtain ⟨W,hw,hW⟩ := h.nearby y V hv
      refine ⟨W,hw,fun z hz => ?_⟩
      obtain ⟨A,ha,hA⟩ := hW z hz
      exact ⟨A,ha,hA.trans hV⟩

theorem presentsBasis.laws [TopologicalSpace M] (h : presentsBasis N) : BasisLaws N := by
  have self : ∀ x U, U ∈ N x → x ∈ interior U :=
    fun x U hu => (h x U).mpr ⟨U,hu,Set.Subset.rfl⟩
  refine ⟨fun x => ?_, fun x U hu => interior_subset (self x U hu), ?_, ?_⟩
  · obtain ⟨V,hv,_⟩ := (h x Set.univ).mp (by simp)
    exact ⟨V,hv⟩
  · intro x U hu V hv
    apply (h x (U ∩ V)).mp
    rw [interior_inter]
    exact ⟨self x U hu, self x V hv⟩
  · intro x U hu
    obtain ⟨V,hv,hV⟩ := (h x (interior U)).mp (by rw [interior_interior]; exact self x U hu)
    exact ⟨V,hv,fun y hy => (h y U).mp (hV hy)⟩

theorem presentsBasis.open_iff [TopologicalSpace M] (h : presentsBasis N) (U : Set M) :
    IsOpen U ↔ localOpen N U := by
  simp only [isOpen_iff_mem_nhds, ← mem_interior_iff_mem_nhds, show ∀ x U, x ∈ interior U ↔ ∃ V ∈ N x, V ⊆ U from h, localOpen]

theorem basis_existsUnique : BasisLaws N ↔ ∃! t : TopologicalSpace M, @presentsBasis M t N := by
  constructor
  · intro h
    refine ⟨basisTopology N h, basisTopology_presents h, fun t ht => ?_⟩
    letI := t
    exact TopologicalSpace.ext (funext fun U => propext (ht.open_iff U))
  · rintro ⟨t,ht,_⟩
    exact @presentsBasis.laws M N t ht

theorem basisTopology_choice {X : Type} {P Q : X → Set (Set X)} (hp : BasisLaws P)
    (hq : BasisLaws Q) (h : ∀ x, mutuallyCofinal (P x) (Q x)) :
    basisTopology P hp = basisTopology Q hq :=
  TopologicalSpace.ext (funext fun U => propext (basisOpen_iff P Q h U))

def basisSeparated (N : M → Set (Set M)) : Prop :=
  ∀ x y : M, x ≠ y → ∃ U ∈ N x, ∃ V ∈ N y, Disjoint U V

/-- Finite subcover test using the interior criterion, valid also for nonopen basic sets. -/
def basisCompact (N : M → Set (Set M)) : Prop :=
  ∀ {ι : Type u} (U : ι → Set M), (∀ i, localOpen N (U i)) →
    Set.univ ⊆ ⋃ i, U i → ∃ t : Finset ι, Set.univ ⊆ ⋃ i ∈ t, U i

theorem presentsBasis.compact_iff [TopologicalSpace M] (h : presentsBasis N) :
    CompactSpace M ↔ basisCompact N := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  simp only [h.open_iff, basisCompact]

theorem presentsBasis.t2_iff [TopologicalSpace M] (h : presentsBasis N) :
    T2Space M ↔ basisSeparated N := by
  constructor
  · intro ht x y hxy
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation hxy
    obtain ⟨A,ha,hA⟩ := (h.open_iff U).mp hu x hx
    obtain ⟨B,hb,hB⟩ := (h.open_iff V).mp hv y hy
    exact ⟨A,ha,B,hb,hd.mono hA hB⟩
  · intro hs
    constructor
    intro x y hxy
    obtain ⟨U,hu,V,hv,hd⟩ := hs x y hxy
    exact ⟨interior U, interior V, isOpen_interior, isOpen_interior,
      (h x U).mpr ⟨U,hu,Set.Subset.rfl⟩, (h y V).mpr ⟨V,hv,Set.Subset.rfl⟩,
      hd.mono interior_subset interior_subset⟩

variable {X : Type} {rig : ∀ x : X, Set (RigidifiedFamily X x)}
def imageBases (rig : ∀ x : X, Set (RigidifiedFamily X x)) (x : X) :=
  ⋃ F ∈ rig x, F.neighborhoods

theorem imageTopology_of_refinement (hne : ∀ x, (rig x).Nonempty)
    (hc : ∀ x, ∀ F ∈ rig x, ∀ G ∈ rig x, mutuallyCofinal F.neighborhoods G.neighborhoods)
    (hl : nearRefines (imageBases rig)) : GromovTopologyStatement X rig := by
  have h := NeighborhoodSystem.gromov hne hc
  have hN : BasisLaws (imageBases rig) := ⟨h.nonempty,h.contains,h.filtered,hl⟩
  obtain ⟨t,ht,hu⟩ := basis_existsUnique.mp hN
  refine ⟨hne,hc,t,fun x => ⟨fun U => mem_interior_iff_mem_nhds.symm.trans (ht x U)⟩,?_⟩
  exact fun t' h' => hu t' (fun x U => mem_interior_iff_mem_nhds.trans ((h' x).mem_iff' U))

/-- The set-level fibre of the *coarse* universal projection is exactly
the orbit set for the automorphisms of a fixed representative (footnote 32). -/
theorem coarseFibre_orbits {A : Type u} {n : ℕ} (R : MarkedRelation A n)
    (a : stableCurves R) : UniversalCurve.coarseFibreStatement R a := by
  unfold UniversalCurve.coarseFibreStatement
  dsimp only
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨⟨b,z⟩,rfl⟩ := Quotient.exists_rep y
    obtain ⟨f,hf,hm⟩ := (DMcoarsePoint_eq R b a).mp hy
    refine ⟨f z, Subtype.ext ?_⟩
    exact (Quotient.sound (s := UniversalCurve.setoid R)
      (a := ⟨b,z⟩) (b := ⟨a,f z⟩) ⟨f,hf,hm,rfl⟩).symm
  · intro x y
    constructor
    · intro he
      obtain ⟨f,hf,hm,hxy⟩ := Quotient.exact (congrArg Subtype.val he)
      exact ⟨⟨f,hf,hm⟩,hxy⟩
    · rintro ⟨σ,hσ⟩
      exact Subtype.ext (Quotient.sound ⟨σ.val,σ.property.1,σ.property.2,hσ⟩)

end ImplicitAtlas.Full.DM
end
