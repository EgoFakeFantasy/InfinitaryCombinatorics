import InfinitaryCombinatorics.MAD.PsiNormal
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactification.StoneCech

/-!
# Partitions and connected remainders of Ψ-spaces

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Lemma 5.4. Work with the actual Stone–Čech compactification. A lifted
clopen meets the remainder precisely when its natural trace is positive.
Compact clopen neighbourhoods remove the compact gap in any separation.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set MADTheory

variable {A : Set (Set ℕ)}

abbrev PsiBeta (A : Set (Set ℕ)) := StoneCech (PsiSpace A)

def remainder (A : Set (Set ℕ)) : Set (PsiBeta A) :=
  (range (stoneCechUnit : PsiSpace A → _))ᶜ

/-- Extend the characteristic function, not an arbitrary choice of open lift. -/
theorem lift_clopen {K : Set (PsiSpace A)} (h : IsClopen K) :
    ∃ U : Set (PsiBeta A), IsClopen U ∧ stoneCechUnit ⁻¹' U = K := by
  classical
  let f : PsiSpace A → Bool := fun x => decide (x ∈ K)
  have eq : f ⁻¹' {true} = K := by ext x; simp [f]
  have hf : Continuous f := (continuous_bool_rng true).mpr (eq.symm ▸ h)
  refine ⟨stoneCechExtend hf ⁻¹' {true},
    (continuous_bool_rng true).mp (continuous_stoneCechExtend hf),?_⟩
  ext x
  simp [f,stoneCechExtend_stoneCechUnit]

/-- Every point in the old image has an ambient clopen neighbourhood
contained in that image whose trace on the old space is compact. -/
theorem compact_lift_at (ha : ADFamily A) {x : PsiBeta A} (h : x ∉ remainder A) :
    ∃ U : Set (PsiBeta A), IsClopen U ∧ x ∈ U ∧
      U ⊆ range stoneCechUnit ∧ IsCompact (stoneCechUnit ⁻¹' U) := by
  have m : x ∈ range stoneCechUnit := not_not.mp h
  obtain ⟨a,rfl⟩ := m
  have basis : ∃ K : Set (PsiSpace A), IsClopen K ∧ a ∈ K ∧ IsCompact K := by
    cases a with
    | nat n => exact ⟨_,⟨isClosed_singleton,isOpen_singleton_nat n⟩,rfl,isCompact_singleton⟩
    | point a => exact ⟨_,isClopen_basic (fun _ m _ t n => ha.2 _ m _ t n) a ∅,
        mem_basic _ _,isCompact_basic _ _⟩
  obtain ⟨K,c,k,p⟩ := basis
  obtain ⟨U,cu,e⟩ := lift_clopen c
  have cmp : IsCompact (stoneCechUnit ⁻¹' U) := e.symm ▸ p
  refine ⟨U,cu,show a ∈ stoneCechUnit ⁻¹' U from e.symm ▸ k,?_,cmp⟩
  have sub := denseRange_stoneCechUnit.subset_closure_image_preimage_of_isOpen cu.2
  rw [(cmp.image continuous_stoneCechUnit).isClosed.closure_eq] at sub
  exact sub.trans (image_subset_range _ _)

theorem remainder_closed (ha : ADFamily A) : IsClosed (remainder A) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro x h
  obtain ⟨U,c,m,s,_⟩ := compact_lift_at ha h
  exact ⟨U,fun _ t => fun e => e (s t),c.2,m⟩

/-- A compact gap entirely in the original space can be enlarged to
a clopen gap without touching the remainder. -/
theorem compact_lift_cover (ha : ADFamily A) {K : Set (PsiBeta A)} (hk : IsCompact K)
    (away : ∀ x ∈ K, x ∉ remainder A) :
    ∃ W : Set (PsiBeta A), IsClopen W ∧ K ⊆ W ∧
      W ⊆ range stoneCechUnit ∧ IsCompact (stoneCechUnit ⁻¹' W) := by
  classical
  choose U c p s k using fun x : K => compact_lift_at ha (away x x.property)
  obtain ⟨F,hF⟩ := hk.elim_finite_subcover U (fun i => (c i).2)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,p _⟩)
  refine ⟨_,F.finite_toSet.isClopen_biUnion (fun i _ => c i),hF,?_,?_⟩
  · exact iUnion₂_subset fun i _ => s i
  simp only [preimage_iUnion]
  exact F.finite_toSet.isCompact_biUnion fun i _ => k i

/-- Positivity is tested at the actual remainder, not at an abstract
quotient by finite sets. -/
theorem remainder_hit_iff (ha : ADFamily A) {U : Set (PsiBeta A)} (hu : IsClopen U) :
    (remainder A ∩ U).Nonempty ↔ ¬ InIdeal A (nat ⁻¹' (stoneCechUnit ⁻¹' U)) := by
  constructor
  · rintro ⟨x,m,h⟩ i
    obtain ⟨K,c,t⟩ := compact_hull i
    have d := denseRange_stoneCechUnit.comp (denseRange_nat ha.1) continuous_stoneCechUnit
    have l : (stoneCechUnit ∘ nat) '' ((stoneCechUnit ∘ nat) ⁻¹' U) ⊆ stoneCechUnit '' K := by
      rintro _ ⟨n,q,rfl⟩
      exact mem_image_of_mem _ (t (mem_image_of_mem _ q))
    have z := (d.subset_closure_image_preimage_of_isOpen hu.2).trans
      (closure_minimal l (c.image continuous_stoneCechUnit).isClosed)
    exact m (image_subset_range _ _ (z h))
  intro i
  by_contra h
  obtain ⟨W,_,sub,_,c⟩ := compact_lift_cover ha hu.1.isCompact
    (fun x m t => h ⟨x,t,m⟩)
  exact i ((compact_trace c).mono (preimage_mono (preimage_mono sub)))

theorem remainder_nonempty (ha : R0.AlmostDisjoint A) : (remainder A).Nonempty := by
  have t := (remainder_hit_iff ha.2 isClopen_univ).mpr (by
    simpa using ideal_proper_of_infinite_ad ha)
  exact t.mono inter_subset_left

/-- A closed split of the remainder lifts to one ambient clopen.
The compact gap can be filled without changing either side on the remainder. -/
theorem lift_closed_split (ha : ADFamily A) {s t : Set (PsiBeta A)}
    (hs : IsClosed s) (ht : IsClosed t) (p : remainder A ⊆ s ∪ t) (d : Disjoint s t) :
    ∃ W : Set (PsiBeta A), IsClopen W ∧ remainder A ∩ s ⊆ W ∧ remainder A ∩ t ⊆ Wᶜ := by
  classical
  obtain ⟨U,V,hu,hv,ls,lt,dis⟩ := normal_separation hs ht d
  have c : remainder A ⊆ U ∪ V := p.trans (union_subset_union ls lt)
  obtain ⟨W,cw,l,w,_⟩ := compact_lift_cover ha (hu.union hv).isClosed_compl.isCompact
    (fun _ f j => f (c j))
  have e : (U \ W)ᶜ = V ∪ W := by
    ext z
    constructor
    · intro a
      by_cases b : z ∈ W
      · exact Or.inr b
      exact Or.inl ((show z ∈ U ∪ V from not_not.mp fun g => b (l g)).resolve_left
        fun f => a ⟨f,b⟩)
    rintro (g|g) i
    · exact disjoint_left.mp dis i.1 g
    exact i.2 g
  exact ⟨U \ W,⟨isOpen_compl_iff.mp (e.symm ▸ hv.union cw.2),hu.sdiff cw.1⟩,
    fun _ z => ⟨ls z.2,fun g => z.1 (w g)⟩,fun _ z g => disjoint_left.mp dis g.1 (lt z.2)⟩

/-- The old image is open; finite unions of its compact neighbourhoods
allow a relatively clopen partition of the remainder to be extended. -/
theorem remainder_separation (ha : ADFamily A) (h : ¬ IsPreconnected (remainder A)) :
    ∃ U : Set (PsiBeta A), IsClopen U ∧ (remainder A ∩ U).Nonempty ∧
      (remainder A ∩ Uᶜ).Nonempty := by
  classical
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (remainder_closed ha)] at h
  push Not at h
  obtain ⟨s,t,hs,ht,p,d,u,v⟩ := h
  obtain ⟨x,m,n⟩ := not_subset.mp u
  obtain ⟨y,q,r⟩ := not_subset.mp v
  obtain ⟨W,c,i,j⟩ := lift_closed_split ha hs ht p d
  exact ⟨W,c,⟨y,q,i ⟨q,(p q).resolve_right r⟩⟩,x,m,j ⟨m,(p m).resolve_left n⟩⟩

/-- A common ambient clopen realizes the natural trace and the relative
clopen at the remainder. -/
def Realizes (D : Set ℕ) (S : Set (remainder A)) : Prop :=
  ∃ U : Set (PsiBeta A), IsClopen U ∧ nat ⁻¹' (stoneCechUnit ⁻¹' U) = D ∧
    Subtype.val ⁻¹' U = S

theorem realizes_iff_partitioner (D : Set ℕ) :
    (∃ S : Set (remainder A), Realizes D S) ↔ ∃ B : Set A, Partitions B D := by
  constructor
  · rintro ⟨_,U,c,rfl,_⟩
    let W := stoneCechUnit ⁻¹' U
    refine ⟨point ⁻¹' W,region_clopen_iff.mp ?_⟩
    have e : region (point ⁻¹' W) (nat ⁻¹' W) = W := by ext x; cases x <;> rfl
    change IsClopen (region (point ⁻¹' W) (nat ⁻¹' W))
    rw [e]
    exact c.preimage continuous_stoneCechUnit
  rintro ⟨B,h⟩
  obtain ⟨U,c,e⟩ := lift_clopen (region_clopen_iff.mpr h)
  refine ⟨_,U,c,?_,rfl⟩
  rw [e]
  rfl

theorem realizes_iff_clopen (ha : ADFamily A) (S : Set (remainder A)) :
    (∃ D, Realizes D S) ↔ IsClopen S := by
  constructor
  · rintro ⟨_,U,c,_,rfl⟩
    exact c.preimage continuous_subtype_val
  intro h
  have cm := (remainder_closed ha).isClosedMap_subtype_val
  have p : remainder A ⊆ Subtype.val '' S ∪ Subtype.val '' Sᶜ := by
    intro x m
    by_cases t : (⟨x,m⟩ : remainder A) ∈ S
    · exact Or.inl ⟨⟨x,m⟩,t,rfl⟩
    exact Or.inr ⟨⟨x,m⟩,t,rfl⟩
  have d : Disjoint (Subtype.val '' S) (Subtype.val '' Sᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,m,rfl⟩ ⟨y,n,e⟩
    exact n ((Subtype.val_injective e).symm ▸ m)
  obtain ⟨W,c,i,j⟩ := lift_closed_split ha (cm _ h.1) (cm _ h.2.isClosed_compl) p d
  refine ⟨_,W,c,rfl,?_⟩
  ext x
  exact ⟨fun m => not_not.mp fun n =>
    j ⟨x.property,mem_image_of_mem _ (show x ∈ Sᶜ from n)⟩ m,
    fun m => i ⟨x.property,mem_image_of_mem _ m⟩⟩

/-- Relative clopens are ordered exactly as partitioners modulo I(A).
In particular, taking both directions detects equality of the clopens. -/
theorem Realizes.subset_iff (ha : ADFamily A) {D E : Set ℕ} {S T : Set (remainder A)}
    (p : Realizes D S) (q : Realizes E T) : S ⊆ T ↔ InIdeal A (D \ E) := by
  obtain ⟨U,c,rfl,rfl⟩ := p
  obtain ⟨V,k,rfl,rfl⟩ := q
  have hit := remainder_hit_iff ha (c.diff k)
  rw [preimage_diff,preimage_diff] at hit
  constructor
  · intro h
    by_contra e
    obtain ⟨x,m,u,v⟩ := hit.mpr e
    exact v (@h ⟨x,m⟩ u)
  intro h x m
  by_contra e
  exact hit.mp ⟨x.val,x.property,m,e⟩ h

/-- The natural trace criterion in Lemma 5.4. -/
theorem no_partitioner_iff_connected (ha : MAD A) :
    IsConnected (remainder A) ↔
      ∀ (B : Set A) (D : Set ℕ), Partitions B D → InIdeal A D ∨ InIdeal A Dᶜ := by
  classical
  constructor
  · intro h B D p
    obtain ⟨U,c,e⟩ := lift_clopen (region_clopen_iff.mpr p)
    by_contra! neg
    have i := (remainder_hit_iff ha.1.2 c).mpr (by rw [e]; exact neg.1)
    have j := (remainder_hit_iff ha.1.2 c.compl).mpr (by
      rw [preimage_compl,e,preimage_compl]
      exact neg.2)
    obtain ⟨x,_,m,n⟩ := h.2 U Uᶜ c.2 c.1.isOpen_compl (by simp) i j
    exact n m
  intro g
  refine ⟨remainder_nonempty ha.1,?_⟩
  by_contra neg
  obtain ⟨U,c,i,j⟩ := remainder_separation ha.1.2 neg
  let W := stoneCechUnit ⁻¹' U
  let B : Set A := point ⁻¹' W
  let D : Set ℕ := nat ⁻¹' W
  have e : region B D = W := by ext x; cases x <;> rfl
  have p := region_clopen_iff.mp (show IsClopen (region B D) from
    e.symm ▸ c.preimage continuous_stoneCechUnit)
  rcases g B D p with k | k
  · exact (remainder_hit_iff ha.1.2 c).mp i k
  apply (remainder_hit_iff ha.1.2 c.compl).mp j
  rw [preimage_compl,preimage_compl]
  exact k

theorem Partitions.compl {B : Set A} {D : Set ℕ} (h : Partitions B D) :
    Partitions Bᶜ Dᶜ := by
  refine ⟨fun a ha => ?_,fun a ha => ?_⟩
  · exact (h.2 a ha).subset fun _ m => ⟨m.1,not_not.mp m.2⟩
  exact (h.1 a (not_not.mp ha)).subset fun _ m => ⟨m.1,m.2⟩

theorem Partitions.small_iff {B : Set A} {D : Set ℕ} (h : Partitions B D) (ha : MAD A) :
    InIdeal A D ↔ B.Finite := by
  constructor
  · intro d
    have t := ideal_traces_finite ha.1.2 d
    rw [h.traces ha.1.2] at t
    exact ((t.preimage Subtype.val_injective.injOn).subset fun _ q => mem_image_of_mem _ q)
  intro b
  refine ⟨Subtype.val '' B,b.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  apply not_infinite.mp
  intro i
  obtain ⟨a,m,k⟩ := ha.2 _ i
  by_cases q : (⟨a,m⟩ : A) ∈ B
  · obtain ⟨n,z,l⟩ := k.nonempty
    exact z.2 (mem_iUnion₂.mpr ⟨a,mem_image_of_mem _ q,l⟩)
  exact k ((h.2 _ q).subset fun _ e => ⟨e.2,e.1.1⟩)

/-- Lemma 5.4 in terms of the two sides on the family itself. -/
theorem connected_iff_no_split (ha : MAD A) :
    IsConnected (remainder A) ↔
      ∀ (B : Set A) (D : Set ℕ), Partitions B D → B.Finite ∨ (Bᶜ : Set A).Finite := by
  rw [no_partitioner_iff_connected ha]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    or_congr (h.small_iff ha) (h.compl.small_iff ha)

end InfinitaryCombinatorics.TBE.PsiSpace
