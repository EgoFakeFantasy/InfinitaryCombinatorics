import InfinitaryCombinatorics.Forcing.RandomPrefix
import InfinitaryCombinatorics.Filters.Blass

/-! # A finite-to-one presentation of recurrence in the random algebra

Brendle–Yatabe, Theorem 2.4.9. The domain of the map need not be the
whole tree: only nodes in the selected prefix tests receive a label.
-/

namespace InfinitaryCombinatorics.Forcing.Random.Prefix
open Set SetIdeal MeasureTheory Invariants.Cichon

def nodes (F : ℕ → Set Sacks.Space) (d : ℕ → ℕ) (i : ℕ) :=
  (fun x => PiNat.res x (d i)) '' F i

theorem length_of_node {F : ℕ → Set Sacks.Space} {d : ℕ → ℕ} {i : ℕ}
    {s} (h : s ∈ nodes F d i) : s.length = d i := by
  obtain ⟨x,_,rfl⟩ := h
  exact PiNat.res_length _ _

theorem coded (F : ℕ → Set Sacks.Space) {d : ℕ → ℕ} (hd : StrictMono d) :
    ∃ W : Set Word, ∃ f : W → ℕ, FiniteToOne f ∧ ∀ a : Set ℕ,
      Sacks.visits (Subtype.val '' (f ⁻¹' a)) =
        Hits.recur (fun i => puff (F i) (d i)) a := by
  classical
  let W := ⋃ i, nodes F d i
  choose f h using fun x : W => mem_iUnion.mp x.property
  have on (i) {s} (m : s ∈ nodes F d i) : s ∈ W := mem_iUnion.mpr ⟨i,m⟩
  refine ⟨W,f,?_,?_⟩
  · intro a ha
    have fin := ha.biUnion (t := fun i => {s : Word | s.length = d i})
      (fun i _ => finite_level _)
    refine (fin.preimage Subtype.val_injective.injOn).subset ?_
    intro x e
    exact mem_iUnion₂.mpr ⟨f x,e,length_of_node (h x)⟩
  intro a
  ext x
  constructor
  · intro v
    apply mem_iInter.mpr
    intro n
    obtain ⟨k,l,w,t,e⟩ := v (d n)
    have eq := length_of_node (h w)
    rw [e,PiNat.res_length] at eq
    refine mem_iUnion₂.mpr ⟨f w,⟨t,not_lt.mpr (hd.le_iff_le.mp (l.trans_eq eq))⟩,?_⟩
    obtain ⟨y,m,u⟩ := h w
    exact ⟨y,m,by rw [← eq] at u ⊢; exact e.symm.trans u.symm⟩
  intro r n
  obtain ⟨i,⟨ai,li⟩,y,m,e⟩ := mem_iUnion₂.mp (mem_iInter.mp r n)
  have w : PiNat.res x (d i) ∈ nodes F d i := ⟨y,m,e.symm⟩
  let b : W := ⟨_,on i w⟩
  have l : f b = i := hd.injective ((length_of_node (h b)).symm.trans (length_of_node w))
  refine ⟨d i,(le_of_not_gt li).trans (hd.id_le i),b,?_,rfl⟩
  exact show f b ∈ a from l.symm ▸ ai

theorem null_iff {E G : ℕ → Set Sacks.Space} {Z : Set Sacks.Space} (null : law Z = 0)
    (e : ∀ x ∉ Z, ∃ n : ℕ, ∀ i ≥ n, (x ∈ G i ↔ x ∈ E i)) (s : Set ℕ) :
    law (Hits.recur G s) = 0 ↔ law (Hits.recur E s) = 0 := by
  have up {B C : ℕ → Set Sacks.Space} (h : ∀ x ∉ Z, ∃ n : ℕ, ∀ i ≥ n, x ∈ B i → x ∈ C i)
      (l : law (Hits.recur C s) = 0) : law (Hits.recur B s) = 0 := by
    apply measure_mono_null _ (measure_union_null null l)
    intro x v
    by_cases hx : x ∈ Z
    · exact Or.inl hx
    obtain ⟨n,t⟩ := h x hx
    refine Or.inr (mem_iInter.mpr fun k => ?_)
    obtain ⟨i,⟨a,u⟩,m⟩ := mem_iUnion₂.mp (mem_iInter.mp v (max n k))
    have d := le_of_not_gt (show ¬ i < max n k from u)
    exact mem_iUnion₂.mpr ⟨i,⟨a,not_lt.mpr ((le_max_right _ _).trans d)⟩,
      t i ((le_max_left _ _).trans d) m⟩
  constructor
  · apply up
    intro x hx
    obtain ⟨n,h⟩ := e x hx
    exact ⟨n,fun i l => (h i l).mpr⟩
  apply up
  intro x hx
  obtain ⟨n,h⟩ := e x hx
  exact ⟨n,fun i l => (h i l).mp⟩

theorem presentation {E : ℕ → Set Sacks.Space} (m : ∀ i, MeasurableSet (E i)) :
    ∃ W : Set Word, ∃ f : W → ℕ, FiniteToOne f ∧ ∀ s : Set ℕ,
      (law (Sacks.visits (Subtype.val '' (f ⁻¹' s))) = 0 ↔ law (Hits.recur E s) = 0) := by
  obtain ⟨F,d,hd,Z,null,e⟩ := approximate m
  obtain ⟨W,f,fin,l⟩ := coded F hd
  refine ⟨W,f,fin,fun s => ?_⟩
  rw [l]
  exact null_iff null e s

end InfinitaryCombinatorics.Forcing.Random.Prefix
