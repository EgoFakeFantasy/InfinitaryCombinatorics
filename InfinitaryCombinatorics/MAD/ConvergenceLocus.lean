import InfinitaryCombinatorics.MAD.ClosedGDeltaChain
import InfinitaryCombinatorics.MAD.ColumnLimits
import InfinitaryCombinatorics.MAD.ModuloConvergence

/-!
# Loci of ultrafilter limits in the Stone–Čech remainder

The relation between a free ultrafilter and a limit of a fixed sequence is
closed. Its projection onto the remainder is dense and countably compact
when the target is countably compact. First countability makes every fiber
a Gδ. Countable ultrafilter approximation supplies a closed Gδ through each
point of a fiber, contained in that fiber.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Filter Topology TopologicalSpace MADTheory

variable {X : Type*} [TopologicalSpace X]

/-- Free ultrafilters along which the sequence tends to the specified point. -/
def limitLocus (u : ℕ → X) (x : X) : Set FreeUltra :=
  {p | Tendsto u (p.val : Filter ℕ) (𝓝 x)}

/-- The domain of convergence, allowing more than one limit. -/
def convergentLocus (u : ℕ → X) : Set FreeUltra := ⋃ x, limitLocus u x

variable {u : ℕ → X} {x : X} {p : FreeUltra} {s : Set ℕ}

theorem mem_limitLocus :
    p ∈ limitLocus u x ↔ Tendsto u (p.val : Filter ℕ) (𝓝 x) := Iff.rfl

theorem mem_convergentLocus :
    p ∈ convergentLocus u ↔ ∃ x, p ∈ limitLocus u x := mem_iUnion

/-- Closedness holds for the full relation without separation assumptions. -/
theorem isClosed_limitRelation (u : ℕ → X) :
    IsClosed {z : FreeUltra × X | z.1 ∈ limitLocus u z.2} := by
  apply isClosed_of_closure_subset
  intro z hz
  change z.1 ∈ limitLocus u z.2
  apply mem_limitLocus.mpr
  refine tendsto_nhds.mpr fun V op hx => ?_
  by_contra miss
  have out : z.1 ∈ (shadow (u ⁻¹' V))ᶜ := miss
  obtain ⟨w,⟨hw,hv⟩,lim⟩ := mem_closure_iff.mp hz _
    ((clopen (u ⁻¹' V)).1.isOpen_compl.prod op) ⟨out,hx⟩
  change w.1 ∈ limitLocus u w.2 at lim
  exact hw (tendsto_nhds.mp (mem_limitLocus.mp lim) V op hv)

theorem isClosed_limitLocus (u : ℕ → X) (x : X) : IsClosed (limitLocus u x) :=
  (isClosed_limitRelation u).preimage
    (show Continuous (fun p : FreeUltra => (p,x)) from continuous_id.prodMk continuous_const)

theorem pairwise_disjoint_limitLocus [T2Space X] (u : ℕ → X) :
    Pairwise (fun x y => Disjoint (limitLocus u x) (limitLocus u y)) := by
  intro x y ne
  exact disjoint_left.mpr fun _ hx hy =>
    ne (tendsto_nhds_unique (mem_limitLocus.mp hx) (mem_limitLocus.mp hy))

/-- Containment of a basic clopen is ordinary convergence on its indices. -/
theorem shadow_subset_limitLocus :
    shadow s ⊆ limitLocus u x ↔ ∀ V ∈ 𝓝 x, AlmostSubset s (u ⁻¹' V) := by
  constructor
  · intro sub V hv
    exact shadow_subset.mp fun _ hp => tendsto_def.mp (mem_limitLocus.mp (sub hp)) V hv
  · intro h q hq
    exact mem_limitLocus.mpr (tendsto_def.mpr fun V hv => shadow_subset.mpr (h V hv) hq)

/-- Meeting a basic clopen only requires clustering along those indices. -/
theorem shadow_inter_limitLocus_nonempty :
    (shadow s ∩ limitLocus u x).Nonempty ↔ ∀ V ∈ 𝓝 x, (s ∩ u ⁻¹' V).Infinite := by
  constructor
  · rintro ⟨q,hq,lim⟩ V hv
    exact infinite (p := q) (inter_mem (show s ∈ q.val from hq)
      (tendsto_def.mp (mem_limitLocus.mp lim) V hv))
  intro many
  have cluster : MapClusterPt x (cofinite ⊓ 𝓟 s) u := by
    refine mapClusterPt_iff_frequently.mpr fun V hv => ?_
    rw [frequently_inf_principal, frequently_cofinite_iff_infinite]
    exact many V hv
  obtain ⟨q,le,lim⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  exact ⟨⟨q,(le.trans inf_le_left).trans Nat.cofinite_eq_atTop.le⟩,
    le_principal_iff.mp (le.trans inf_le_right),lim⟩

private theorem chain_in_limitLocus {D : ℕ → Set ℕ}
    (cover : ∀ V ∈ 𝓝 x, ∃ n, D n ⊆ u ⁻¹' V) : chainLocus D ⊆ limitLocus u x := by
  intro q hq
  refine mem_limitLocus.mpr (tendsto_def.mpr fun V hv => ?_)
  obtain ⟨n,sub⟩ := cover V hv
  exact mem_of_superset (hq n) sub

theorem isGδ_limitLocus [FirstCountableTopology X] (u : ℕ → X) (x : X) :
    IsGδ (limitLocus u x) := by
  obtain ⟨D,basis⟩ := isCountablyGenerated_iff_exists_antitone_basis.mp
    (inferInstance : (𝓝 x).IsCountablyGenerated)
  have eq : limitLocus u x = chainLocus (fun n => u ⁻¹' D n) := by
    refine Subset.antisymm (fun _ hp n => tendsto_def.mp (mem_limitLocus.mp hp) _ (basis.mem n))
      (chain_in_limitLocus ?_)
    intro V hv
    obtain ⟨n,sub⟩ := basis.mem_iff.mp hv
    exact ⟨n,preimage_mono sub⟩
  rw [eq]
  exact isGδ_chainLocus _

theorem limitLocus_closed_gdelta_cover (h : CountableUltraApprox X)
    (hp : p ∈ limitLocus u x) :
    ∃ F, p ∈ F ∧ F ⊆ limitLocus u x ∧ IsClosed F ∧ IsGδ F := by
  obtain ⟨D,_,mem,cover⟩ := h u p.val (p.property.trans Nat.cofinite_eq_atTop.ge) x hp
  exact ⟨chainLocus D,mem,chain_in_limitLocus cover,isClosed_chainLocus D,isGδ_chainLocus D⟩

theorem convergentLocus_closed_gdelta_cover (h : CountableUltraApprox X) (u : ℕ → X) :
    ∀ q ∈ convergentLocus u, ∃ F, q ∈ F ∧ F ⊆ convergentLocus u ∧ IsClosed F ∧ IsGδ F := by
  intro q hq
  obtain ⟨y,hy⟩ := mem_convergentLocus.mp hq
  obtain ⟨F,mem,sub,closed,gδ⟩ := limitLocus_closed_gdelta_cover h hy
  exact ⟨F,mem,sub.trans (subset_iUnion (limitLocus u) y),closed,gδ⟩

variable [CountablyCompactSpace X]

theorem dense_convergentLocus (u : ℕ → X) : Dense (convergentLocus u) := by
  apply dense_iff_inter_open.mpr
  rintro W op ⟨q,hq⟩
  obtain ⟨A,ha,sub⟩ := local_basis op hq
  obtain ⟨y,many⟩ := infinite_visits_on u (infinite (p := q) ha)
  obtain ⟨r,hr,lim⟩ := shadow_inter_limitLocus_nonempty.mpr many
  exact ⟨r,sub hr,mem_convergentLocus.mpr ⟨y,lim⟩⟩

/-- Use one ultrafilter to take the limit of the chosen values and the
limit of their witnessing ultrafilters. The closed relation keeps the pair. -/
theorem isCountablyCompact_convergentLocus (u : ℕ → X) :
    IsCountablyCompact (convergentLocus u) := by
  let : CompactSpace FreeUltra := compactSpace
  let : Nonempty X := ⟨u 0⟩
  apply isCountablyCompact_iff_seq_clusterPt.mpr
  intro v hv
  choose! y hy using fun i (hi : v i ∈ convergentLocus u) => mem_convergentLocus.mp hi
  obtain ⟨a,_,cluster⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt y
    (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨q,le,lim⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  obtain ⟨r,_,hr⟩ := isCompact_univ.ultrafilter_le_nhds' (Ultrafilter.map v q) univ_mem
  have tv : Tendsto v (q : Filter ℕ) (𝓝 r) := hr
  refine ⟨r,mem_convergentLocus.mpr ⟨a,?_⟩,mapClusterPt_iff_ultrafilter.mpr ⟨q,le,tv⟩⟩
  exact (isClosed_limitRelation u).mem_of_tendsto (tv.prodMk_nhds lim)
    ((hv.filter_mono le).mono fun i hi => hy i hi)

theorem convergentLocus_shadow (h : CountableUltraApprox X) (u : ℕ → X) :
    ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ convergentLocus u :=
  dense_shadow (dense_convergentLocus u) (convergentLocus_closed_gdelta_cover h u)

/-- One free ultrafilter gives limits along all the escaping columns.
Its column images have a cluster point at which the original sequence converges. -/
theorem simultaneous_convergent_maps (h : CountableUltraApprox X) (u : ℕ → X)
    (f : ℕ → ℕ → ℕ) (esc : ∀ i, Tendsto (f i) atTop atTop) :
    ∃ (r : FreeUltra) (y : ℕ → X) (q : FreeUltra) (x : X),
      (∀ i, Tendsto (u ∘ f i) (r.val : Filter ℕ) (𝓝 (y i))) ∧
      Tendsto u (q.val : Filter ℕ) (𝓝 x) ∧
      ∀ V ∈ q.val, {i | f i ⁻¹' V ∈ r.val}.Infinite := by
  obtain ⟨r,v,inside,read⟩ := simultaneous_maps (convergentLocus_shadow h u) f esc
  choose y hy using fun i => mem_convergentLocus.mp (inside i)
  obtain ⟨q,hq,hits⟩ := sequence_cluster (isCountablyCompact_convergentLocus u) v inside
  obtain ⟨a,ha⟩ := mem_convergentLocus.mp hq
  refine ⟨r,y,q,a,?_,ha,?_⟩
  · intro i
    exact tendsto_def.mpr fun V hv =>
      (read i (u ⁻¹' V)).mp (tendsto_def.mp (mem_limitLocus.mp (hy i)) V hv)
  · intro V hv
    exact (hits V hv).mono fun i hi => (read i V).mp hi

end InfinitaryCombinatorics.FreeUltra
