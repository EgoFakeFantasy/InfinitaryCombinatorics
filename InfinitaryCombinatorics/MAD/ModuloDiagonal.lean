import InfinitaryCombinatorics.MAD.Modulo
import InfinitaryCombinatorics.MAD.PositiveExhaustion

/-! A bounding-number lower bound for infinite maximal almost disjoint
families modulo a P-ideal with positive pseudointersections. The P-ideal
property absorbs row errors, while P⁺ keeps the diagonal positive. -/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- A single truncation works for all members. For each b, a tail of the
truncated rows meets b in a J-small set. The exceptional row equal to b
is omitted before applying the P-ideal property and passed over in the tail. -/
theorem ADMod.truncate_rows (ha : ADMod J A) (hp : PIdeal J) (hb : Bounding A)
    (e : ℕ ↪ A) :
    ∃ g : ℕ → ℕ, ∀ b ∈ A, ∃ m : ℕ,
      J.Small (· ∈ ((⋃ n ≥ m, (e n).val \ Iio (g n)) ∩ b : Set ℕ)) := by
  let S (b : A) (n : ℕ) := {x | e n ≠ b ∧ x ∈ (e n).val ∩ b.val}
  have small (b : A) (n : ℕ) : J.Small (· ∈ S b n) := by
    by_cases h : e n = b
    · exact J.subset_small J.empty_small fun _ hx => hx.1 h
    · exact J.subset_small (ha.2 _ (e n).property _ b.property
        (fun he => h (Subtype.ext he))) fun _ hx => hx.2
  choose t ht he using fun b => hp (S b) (small b)
  choose d hd using fun b n => (he b n).bddAbove
  obtain ⟨g,hg⟩ := hb d
  refine ⟨fun n => g n + 1,fun b hba => ?_⟩
  let c : A := ⟨b,hba⟩
  obtain ⟨N,hN⟩ := hg c
  have fin : {n | e n = c}.Finite := (finite_singleton c).preimage e.injective.injOn
  obtain ⟨M,hM⟩ := fin.bddAbove
  refine ⟨max N (M+1),J.subset_small (ht c) ?_⟩
  rintro x ⟨hx,hxb⟩
  obtain ⟨n,hn,hxn⟩ := mem_iUnion₂.mp hx
  have ne : e n ≠ c := fun eq =>
    (Nat.not_succ_le_self M) (((le_max_right _ _).trans hn).trans (hM eq))
  by_contra out
  have le : x ≤ d c n := hd c n ⟨⟨ne,hxn.1,hxb⟩,out⟩
  exact hxn.2 (Nat.lt_succ_of_le (le.trans (hN n ((le_max_left _ _).trans hn))))

/-- Convert eventual small intersections along a decreasing positive
sequence to simultaneous small intersections on a single positive set. -/
theorem positive_orthogonal_of_small_tail_inter (hj : Admissible J)
    (hplus : PositivePseudointersections J) (T : ℕ → Set ℕ) (dec : Antitone T)
    (pos : ∀ n, Positive J (T n))
    (thin : ∀ b ∈ A, ∃ n, J.Small (· ∈ (T n ∩ b : Set ℕ))) :
    ∃ X : Set ℕ, Positive J X ∧ ∀ b ∈ A, J.Small (· ∈ (X ∩ b : Set ℕ)) := by
  obtain ⟨X,hX,hsub⟩ := hplus T dec pos
  refine ⟨X,hX,fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := thin b hb
  apply J.subset_small (J.union_small hn (hj.finite_small (hsub n)))
  rintro x ⟨hx,hxb⟩
  exact (em (x ∈ T n)).imp (fun h => ⟨h,hxb⟩) (fun h => ⟨hx,h⟩)

theorem ADMod.exists_positive_orthogonal_of_lt_boundingNumber (ha : ADMod J A)
    (hi : A.Infinite) (hj : Admissible J) (hp : PIdeal J)
    (hplus : PositivePseudointersections J) (hc : #A < boundingNumber) :
    ∃ X : Set ℕ, Positive J X ∧ ∀ b ∈ A, J.Small (· ∈ (X ∩ b : Set ℕ)) := by
  let e : ℕ ↪ A := hi.natEmbedding A
  obtain ⟨g,hg⟩ := ha.truncate_rows hp (bounding_of_card_lt hc) e
  let T (m : ℕ) := ⋃ n ≥ m, (e n).val \ Iio (g n)
  have dec : Antitone T := by
    intro m k hmk x hx
    obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,hmk.trans hn,hx⟩
  have pos (n : ℕ) : Positive J (T n) := by
    intro hs
    apply ha.1 _ (e n).property
    apply J.subset_small (J.union_small (hj.finite_small (finite_lt_nat (g n))) hs)
    intro x hx
    by_cases h : x < g n
    · exact Or.inl h
    exact Or.inr (mem_iUnion₂.mpr ⟨n,le_rfl,hx,h⟩)
  exact positive_orthogonal_of_small_tail_inter hj hplus T dec pos hg

/-- Infinitude is essential since a finite partition can be maximal. -/
theorem MaximalMod.boundingNumber_le (ha : MaximalMod J A) (hi : A.Infinite)
    (hj : Admissible J) (hp : PIdeal J) (hplus : PositivePseudointersections J) :
    boundingNumber ≤ #A := by
  apply le_of_not_gt
  intro hc
  obtain ⟨X,hX,ho⟩ := ha.1.exists_positive_orthogonal_of_lt_boundingNumber hi hj hp hplus hc
  obtain ⟨b,hb,pos⟩ := ha.2 X hX
  exact pos (ho b hb)

theorem MaximalMod.boundingNumber_le_of_fsigma (ha : MaximalMod J A) (hi : A.Infinite)
    (hj : Admissible J) (hp : PIdeal J) (hf : FSigma J) : boundingNumber ≤ #A :=
  ha.boundingNumber_le hi hj hp hf.positivePseudointersections

end InfinitaryCombinatorics.MADTheory
