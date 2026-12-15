import InfinitaryCombinatorics.MAD.PositiveSplitting

/-! A countable union of fewer than s tests cannot be cofinal
in the index order of a minimal splitting family. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

theorem thin_tests (hi : s.Infinite) (hc : #A < R0.splittingNumber) :
    ∃ b ⊆ s, b.Infinite ∧ ∀ a ∈ A, ¬ R0.Splits a b := by
  let f (n : ℕ) := (hi.natEmbedding s n).val
  have hin : Function.Injective f := Subtype.val_injective.comp (hi.natEmbedding s).injective
  have hn : ¬ R0.Splitting (Set.preimage f '' A) :=
    fun h => hc.not_ge ((R0.splittingNumber_le h).trans mk_image_le)
  unfold R0.Splitting at hn
  push Not at hn
  obtain ⟨b,hb,h⟩ := hn
  refine ⟨f '' b,?_,hb.image hin.injOn,fun a ha he => h _ (mem_image_of_mem _ ha) ?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact (hi.natEmbedding s n).property
  · constructor
    · intro hf
      apply he.1
      apply (hf.image f).subset
      rintro _ ⟨⟨n,hn,rfl⟩,h'⟩
      exact ⟨n,⟨hn,h'⟩,rfl⟩
    · intro hf
      apply he.2
      apply (hf.image f).subset
      rintro _ ⟨⟨n,hn,rfl⟩,h'⟩
      exact ⟨n,⟨hn,h'⟩,rfl⟩

theorem split_index_bound (d : ℕ → SIndex) : ∃ i, ∀ n, d n < i := by
  classical
  obtain ⟨S,hs,he⟩ := R0.exists_minimal_splitting
  obtain ⟨e⟩ := Cardinal.eq.mp (show #SIndex = #S from (mk_ord_toType _).trans he.symm)
  let F (n) := (fun i => (e i).val) '' Iic (d n)
  have small (n) : #(F n) < R0.splittingNumber := by
    apply mk_image_le.trans_lt
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_one_lt_of_lt aleph0_lt_splittingNumber.le
      (show #(Iio (d n)) < R0.splittingNumber from lt_ord.mp (Ordinal.typein_lt_self _)))
  let Y := {s : Set ℕ // s.Infinite}
  have step (n) (s : Y) : ∃ t : Y, t.val ⊆ s.val ∧ ∀ a ∈ F n, ¬ R0.Splits a t.val := by
    obtain ⟨b,hb,hi,h⟩ := thin_tests s.property (small n)
    exact ⟨⟨b,hi⟩,hb,h⟩
  choose next hn ht using step
  let v : ℕ → Y := Nat.rec ⟨Set.univ,infinite_univ⟩ next
  let Q (n) := (v n).val
  obtain ⟨b,hb,h⟩ := diagonal_infinite (Q := Q)
    (antitone_nat_of_succ_le (fun n => hn n (v n))) (fun n => (v n).property)
  obtain ⟨a,ha,h1,h2⟩ := hs b hb
  obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
  refine ⟨i,fun n => lt_of_not_ge fun he' => ?_⟩
  apply ht n (v n) a ⟨i,he',congrArg Subtype.val hi⟩
  have he := h (n+1)
  constructor
  · apply (h1.diff he).mono
    exact fun _ hx => ⟨not_not.mp (fun h' => hx.2 ⟨hx.1.1,h'⟩),hx.1.2⟩
  · apply (h2.diff he).mono
    exact fun _ hx => ⟨not_not.mp (fun h' => hx.2 ⟨hx.1.1,h'⟩),hx.1.2⟩

end InfinitaryCombinatorics.MADTheory
