import InfinitaryCombinatorics.Invariants.Relational
import InfinitaryCombinatorics.Invariants.Ideal

/-! Membership and inclusion present the four characteristics of an ideal.
All witnesses are transported back to actual families of subsets. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants Invariants.Relational
universe u
variable {X : Type u} (J : SetIdeal X)

abbrev Members := {s : Set X // J.Small (· ∈ s)}
def membership (x : X) (a : Members J) := x ∈ a.val
def inclusion (a b : Members J) := a.val ⊆ b.val

theorem unbounded_membership : Relational.Unbounded (membership J) = Positive J := by
  funext s
  apply propext
  exact ⟨fun h hs => h ⟨⟨s,hs⟩,fun _ hx => hx⟩,fun h ⟨a,ha⟩ =>
    h (J.subset_small a.property ha)⟩

theorem bounding_membership : bounding (membership J) = uniformity J := by
  rw [bounding,unbounded_membership]; rfl

theorem dominates_membership (D : Set (Members J)) :
    Dominates (membership J) D ↔ Cover J (Subtype.val '' D) := by
  constructor
  · intro h
    refine ⟨forall_mem_image.mpr (fun a _ => a.property),eq_univ_of_forall fun x => ?_⟩
    obtain ⟨a,ha,hx⟩ := h x
    exact ⟨_,mem_image_of_mem _ ha,hx⟩
  · intro h x
    have hx : x ∈ ⋃₀ (Subtype.val '' D) := by rw [h.2]; trivial
    obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := hx
    exact ⟨a,ha,hm⟩

theorem dominates_inclusion (D : Set (Members J)) :
    Dominates (inclusion J) D ↔ Basis J (Subtype.val '' D) := by
  constructor
  · intro h
    refine ⟨forall_mem_image.mpr (fun a _ => a.property),fun s hs => ?_⟩
    obtain ⟨a,ha,hx⟩ := h ⟨s,hs⟩
    exact ⟨_,mem_image_of_mem _ ha,hx⟩
  · intro h x
    obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := h.2 _ x.property
    exact ⟨a,ha,hm⟩

theorem unbounded_inclusion (D : Set (Members J)) :
    Relational.Unbounded (inclusion J) D ↔ AddWitness J (Subtype.val '' D) := by
  constructor
  · intro h
    refine ⟨forall_mem_image.mpr (fun a _ => a.property),fun hs => h ⟨⟨⋃₀ (Subtype.val '' D),hs⟩,?_⟩⟩
    exact fun _ ha => subset_sUnion_of_mem (mem_image_of_mem _ ha)
  · rintro h ⟨a,ha⟩
    apply h.2
    apply J.subset_small a.property
    rintro _ ⟨_,⟨b,hb,rfl⟩,hm⟩
    exact ha b hb hm

private theorem transport_minimum {P : Set (Members J) → Prop} {Q : Set (Set X) → Prop}
    (h : ∀ D, P D ↔ Q (Subtype.val '' D))
    (hw : ∃ A, Q A ∧ SmallFamily J A ∧ #A = minimumSize Q) :
    minimumSize P = minimumSize Q := by
  obtain ⟨A,hA,hs,e⟩ := hw
  let f : A → Members J := fun x => ⟨x.val,hs _ x.property⟩
  have he : Subtype.val '' range f = A := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact y.property
    · intro hx
      exact ⟨_,mem_range_self (f := f) ⟨x,hx⟩,rfl⟩
  have hp := (h _).mpr (he.symm ▸ hA : Q (Subtype.val '' range f))
  obtain ⟨D,hd,ed⟩ := minimumSize_attained ⟨_,hp⟩
  exact le_antisymm ((minimumSize_le hp).trans (mk_range_le.trans_eq e))
    ((minimumSize_le ((h D).mp hd)).trans (mk_image_le.trans_eq ed))

theorem dominating_membership (hj : Admissible J) : dominating (membership J) = covering J := by
  obtain ⟨A,hA,e⟩ := minimum_cover hj
  exact transport_minimum J (dominates_membership J) ⟨A,hA,hA.1,e⟩

theorem dominating_inclusion : dominating (inclusion J) = cofinality J := by
  obtain ⟨A,hA,e⟩ := minimum_basis J
  exact transport_minimum J (dominates_inclusion J) ⟨A,hA,hA.1,e⟩

theorem bounding_inclusion (hj : Admissible J) : bounding (inclusion J) = additivity J := by
  obtain ⟨A,hA,e⟩ := minimum_add hj
  exact transport_minimum J (unbounded_inclusion J) ⟨A,hA,hA.1,e⟩

end InfinitaryCombinatorics.SetIdeal
