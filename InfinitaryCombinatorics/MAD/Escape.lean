import InfinitaryCombinatorics.MAD.Ideal
import InfinitaryCombinatorics.Invariants.Classical

/-! Escape on a positive set. Only the old members with infinite trace
count against the almost disjointness number. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

def CompletelySeparable (A : Set (Set ℕ)) : Prop :=
  R0.AlmostDisjoint A ∧ ∀ s, ¬ InIdeal A s → ∃ a ∈ A, a ⊆ s

theorem ideal_grow (h : A ⊆ B) (hs : InIdeal A s) : InIdeal B s := by
  obtain ⟨F,hf,hF,he⟩ := hs
  exact ⟨F,hf,hF.trans h,he⟩

theorem CompletelySeparable.mad (h : CompletelySeparable A) : MAD A := by
  apply (mad_iff_tall h.1).mpr
  intro s hs
  by_cases hj : InIdeal A s
  · exact ⟨s,Subset.rfl,hs,hj⟩
  obtain ⟨a,ha,he⟩ := h.2 s hj
  exact ⟨a,he,h.1.2.1 _ ha,inIdeal_of_mem ha⟩

def traces (A : Set (Set ℕ)) (s : Set ℕ) := {a ∈ A | (s ∩ a).Infinite}

theorem escape_of_small_traces (ha : ADFamily A) (hs : ¬ InIdeal A s)
    (hc : #(traces A s) < almostDisjointnessNumber) :
    ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A := by
  classical
  by_contra hn
  have sat (b : Set ℕ) (hb : b ⊆ s) (hi : b.Infinite) : ∃ a ∈ A, (b ∩ a).Infinite := by
    by_contra h
    exact hn ⟨b,hb,hi,fun a hA => not_infinite.mp (fun e => h ⟨a,hA,e⟩)⟩
  have inf : (traces A s).Infinite := by
    intro hf
    apply hs
    refine ⟨traces A s,hf,fun _ h => h.1,?_⟩
    apply not_infinite.mp
    intro hi
    obtain ⟨a,ham,he⟩ := sat _ diff_subset hi
    have ht : a ∈ traces A s := ⟨ham,by apply he.mono; exact fun _ h => ⟨h.1.1,h.2⟩⟩
    obtain ⟨x,hx⟩ := he.nonempty
    exact hx.1.2 (mem_iUnion₂.mpr ⟨a,ht,hx.2⟩)
  let f (a : Set ℕ) : Set s := Subtype.val ⁻¹' a
  have fi (a) (h : a ∈ traces A s) : (f a).Infinite := by
    intro hf
    exact h.2 ((hf.image Subtype.val).subset (fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩))
  have ad (a) (h : a ∈ traces A s) (b) (k : b ∈ traces A s) (e : a ≠ b) :
      (f a ∩ f b).Finite :=
    show ((Subtype.val : s → ℕ) ⁻¹' (a ∩ b)).Finite from
      (ha.2 a h.1 b k.1 e).preimage Subtype.val_injective.injOn
  have inj : InjOn f (traces A s) := by
    intro a h b k eq
    by_contra ne
    exact fi b k (by simpa only [eq,inter_self] using ad a h b k ne)
  have hm : MAD (f '' traces A s) := by
    refine ⟨⟨inf.image inj,?_,?_⟩,?_⟩
    · rintro _ ⟨a,h,rfl⟩
      exact fi a h
    · rintro _ ⟨a,h,rfl⟩ _ ⟨b,k,rfl⟩ e
      exact ad a h b k (fun he => e (congrArg f he))
    · intro t ht
      obtain ⟨a,ham,he⟩ := sat (Subtype.val '' t) (fun _ ⟨x,_,e⟩ => e ▸ x.property)
        (ht.image Subtype.val_injective.injOn)
      have h : a ∈ traces A s := ⟨ham,he.mono (by
        rintro _ ⟨⟨x,_,rfl⟩,hx⟩
        exact ⟨x.property,hx⟩)⟩
      refine ⟨_,mem_image_of_mem f h,fun hf => he ((hf.image Subtype.val).subset ?_)⟩
      rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
      exact ⟨x,⟨hx,hx'⟩,rfl⟩
  haveI : Infinite s := (show s.Infinite from fun h => hs (inIdeal_of_finite _ h)).to_subtype
  exact hc.not_ge ((mad_card_lower hm).trans mk_image_le)

theorem small_escape (ha : ADFamily A) (hs : ¬ InIdeal A s)
    (hc : #A < almostDisjointnessNumber) :
    ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A :=
  escape_of_small_traces ha hs ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt hc)

end InfinitaryCombinatorics.MADTheory
