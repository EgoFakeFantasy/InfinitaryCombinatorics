import InfinitaryCombinatorics.Forcing.CohenBounds
import InfinitaryCombinatorics.Forcing.TailValue

/-! Cardinal computations from families of challenges or responses
with countably many exceptional indices. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {D E : ℕ → Type} {I B : Type} [CompleteBooleanAlgebra B]
    {R : ∀ n, D n → E n → Prop} {h : ℕ → ℕ}

omit [CompleteBooleanAlgebra B] in
theorem count_partition_space [∀ n, Countable (E n)] [∀ n, Nonempty (E n)]
    (count : #(ℕ → B) ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    #(∀ n, E n → B) ≤ #I := by
  choose f sur using fun n => exists_surjective_nat (E n)
  let enc (v : ∀ n, E n → B) (n m : ℕ) := v n (f n m)
  have inj : Function.Injective enc := by
    intro v w eq
    funext n a
    obtain ⟨m,rfl⟩ := sur n a
    exact congrFun (congrFun eq n) m
  exact (mk_le_of_injective inj).trans (count_sequences count pow)

theorem tail_unbounded_family (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (v : I → ∀ n, D n → B) (hv : ∀ i, PartitionName (v i))
    (few : ∀ w, PartitionName w → {i | tailValue R (v i) w ≠ ⊥}.Countable)
    (big : ℵ₁ ≤ #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := B) R) ℵ₁ := by
  obtain ⟨S,size,escape⟩ := Cohen.one_outside big
  refine ⟨⟨v '' S,mk_image_le.trans size,?_,?_⟩,fun _ small => fit.small grow small⟩
  · rintro _ ⟨i,_,rfl⟩
    exact hv i
  intro w hw
  obtain ⟨i,hi,out⟩ := escape _ (few w hw)
  exact bot_unique ((iInf_le_of_le (v i) (iInf_le _ (mem_image_of_mem v hi))).trans_eq
    (Classical.byContradiction out))

theorem tail_dominating_of_family [∀ n, Countable (E n)]
    (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (v : I → ∀ n, D n → B) (hv : ∀ i, PartitionName (v i))
    (few : ∀ w, PartitionName w → {i | tailValue R (v i) w ≠ ⊥}.Countable)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) (count : #(ℕ → B) ≤ #I) :
    DominatingValue PartitionName PartitionName (tailValue (B := B) R) #I := by
  haveI (n : ℕ) : Nonempty (E n) := (fit n ∅ (Nat.zero_le _)).nonempty
  refine ⟨⟨{w | PartitionName w},(mk_set_le _).trans (count_partition_space count pow),
    fun _ h => h,?_⟩,?_⟩
  · intro u hu
    obtain ⟨w,hw,test⟩ := fit.diagonal grow (fun _ => u) (fun _ => hu)
    exact top_unique (le_iSup_of_le w (le_iSup_of_le hw (test 0).ge))
  intro J small f hf
  obtain ⟨i,hi⟩ := Cohen.outside big small _ (fun j => few _ (hf j))
  exact ⟨_,hv i,fun j => Classical.byContradiction (hi j)⟩

end InfinitaryCombinatorics.Forcing
