import InfinitaryCombinatorics.Principles.Stationary
import InfinitaryCombinatorics.MAD.BorelMED
import InfinitaryCombinatorics.MAD.RavingExtension
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Borel parametrized diamonds at the first uncountable ordinal

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, §4.4, Theorem 44.
The input at i is a binary string on the *strict* initial segment.
A test is Borel on each countable product separately, and the success
set for each global binary branch must be stationary. We derive the
separate coding of a matrix of blocks and the previous AD members;
the initial-segment requirement cannot silently be dropped.
-/

namespace InfinitaryCombinatorics.MADTheory.Parametrized

open Set Cardinal

abbrev Index := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev Seq := ℕ → ℕ
abbrev Rel := Seq → Seq → Prop

def Diamond (R : Rel) : Prop :=
  ∀ F : (i : Index) → (Iio i → Bool) → Seq, (∀ i, Measurable (F i)) →
    ∃ g : Index → Seq, ∀ z : Index → Bool,
      Stationary {i | R (F i (fun j => z j.val)) (g i)}

def Often (f g : Seq) := ∀ m : ℕ, ∃ k ≥ m, f k < g k
def Eventually (f g : Seq) := ∃ m : ℕ, ∀ k ≥ m, f k ≤ g k

abbrev DiamondB := Diamond Often
abbrev DiamondD := Diamond Eventually

theorem diamondB_of_diamondD (h : DiamondD) : DiamondB := by
  intro F hm
  obtain ⟨g,hg⟩ := h F hm
  refine ⟨fun i n => g i n + 1,fun z => (hg z).mono ?_⟩
  rintro i ⟨m,l⟩ n
  exact ⟨max m n,le_max_right _ _,Nat.lt_succ_of_le (l _ (le_max_left _ _))⟩

theorem countable_initial (i : Index) : (Iio i).Countable := by
  have hi := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hi.trans_eq (mk_ord_toType _)))

abbrev Request := ℕ × Finset ℕ
abbrev Tag := Request ⊕ (Index × ℕ)
abbrev Past (i : Index) := Request ⊕ (Iio i × ℕ)

def includeTag (i : Index) : Past i → Tag
  | .inl t => .inl t
  | .inr p => .inr (p.1.val,p.2)

theorem tag_embedding : Nonempty (Tag ↪ Index) := by
  change #Tag ≤ #Index
  have h : #Request ≤ ℵ₁ := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_lt_aleph_one.le
  have v : #(Index × ℕ) = ℵ₁ := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType,mk_nat,
      Cardinal.mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero]
  rw [Tag,mk_sum,lift_id,lift_id,v,Cardinal.add_eq_right aleph0_lt_aleph_one.le h,
    mk_ord_toType]

theorem bounded_countable {T : Type} [Countable T] (f : T → Index) :
    ∃ b : Index, ∀ t, f t < b := by
  by_contra! h
  have co : IsCofinal (range f) := by
    intro i
    obtain ⟨t,ht⟩ := h i
    exact ⟨_,mem_range_self t,ht⟩
  have large : Order.cof Index = ℵ₁ :=
    (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord
  exact aleph0_lt_aleph_one.not_ge (large.ge.trans ((Order.cof_le co).trans
    (le_aleph0_iff_set_countable.mpr (countable_range f))))

theorem coding_club (e : Tag ↪ Index) : ∃ C : Set Index, IsClub C ∧
    ∀ i ∈ C, ∀ t : Past i, e (includeTag i t) < i := by
  obtain ⟨b,hb⟩ := bounded_countable (fun t : Request => e (.inl t))
  choose f hf using fun j : Index => bounded_countable (fun n : ℕ => e (.inr (j,n)))
  have hn : Order.cof Index ≠ ℵ₀ := ((Ordinal.cof_toType _).trans
    isRegular_aleph_one.cof_ord).trans_ne aleph0_lt_aleph_one.ne'
  have hc := PcfProject.diagonalClubHypothesis_of_small_initial_segments hn
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular isRegular_aleph_one)
    (fun j => Ici (f j)) (fun _ => PcfProject.isClub_Ici _)
  refine ⟨_,hc.inter hn (PcfProject.isClub_Ici b),fun i hi t => ?_⟩
  rcases t with t | ⟨j,n⟩
  · exact (hb t).trans_le hi.2
  · exact (hf j.val n).trans_le (hi.1 j.val j.property)

noncomputable def readPast (e : Tag ↪ Index) (i : Index) (b : Iio i → Bool)
    (t : Past i) : Bool :=
  if h : e (includeTag i t) < i then b ⟨_,h⟩ else false

theorem measurable_readPast (e : Tag ↪ Index) (i : Index) : Measurable (readPast e i) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases h : e (includeTag i t) < i
  · simpa only [readPast,dif_pos h] using
      (measurable_pi_apply (⟨_,h⟩ : Iio i) : Measurable (fun b : Iio i → Bool => b ⟨_,h⟩))
  · simp only [readPast,dif_neg h]
    exact measurable_const

theorem predict {R : Rel} (h : Diamond R) (F : (i : Index) → (Past i → Bool) → Seq)
    (hm : ∀ i, Measurable (F i)) :
    ∃ g : Index → Seq, ∀ c : Tag → Bool, ∃ i,
      R (F i (fun t => c (includeTag i t))) (g i) := by
  obtain ⟨e⟩ := tag_embedding
  obtain ⟨C,hC,cl⟩ := coding_club e
  obtain ⟨g,hg⟩ := h (fun i => F i ∘ readPast e i)
    (fun i => (hm i).comp (measurable_readPast _ _))
  refine ⟨g,fun c => ?_⟩
  let z := Function.extend e c (fun _ => false)
  obtain ⟨i,hi,ic⟩ := hg z C hC
  have eq : readPast e i (fun j => z j.val) = fun t => c (includeTag i t) := by
    funext t
    rw [readPast,dif_pos (cl i ic t)]
    exact e.injective.extend_apply c _ _
  exact ⟨i,by rw [← eq]; exact hi⟩

end InfinitaryCombinatorics.MADTheory.Parametrized
