import InfinitaryCombinatorics.MAD.CommonChainBound

/-!
# Simultaneous positive choices from finite rows

The options at a level form a prescribed finite type. Give each option
its own colour. For every test, arbitrarily late packets can be put in
each of those colours. Bound the finitely many costs at a level before
using non-domination. Any choice of one option at each level now works.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants MADTheory

variable {I : Type} {K : I → SetIdeal ℕ} {D : ℕ → Set ℕ} {L : ℕ → Type}

/-- Labels are local to their level. All cells, even across different
levels, are disjoint. A cell may be empty. -/
structure DisjointChoices (K : I → SetIdeal ℕ) (D : ℕ → Set ℕ)
    (W : ∀ n, L n → Set ℕ) : Prop where
  finite : ∀ n a, (W n a).Finite
  below : ∀ n a, W n a ⊆ D n
  separate : ∀ n a m b x, x ∈ W n a → x ∈ W m b →
    (⟨n,a⟩ : Σ k, L k) = ⟨m,b⟩
  live : ∀ (u : ∀ n, L n) i, Positive (K i) (⋃ n, W n (u n))

theorem simultaneous_choices (dec : Antitone D) (size : #I < min dominatingNumber reapingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) (L : ℕ → Type) [∀ n, Finite (L n)] :
    ∃ W : ∀ n, L n → Set ℕ, DisjointChoices K D W := by
  classical
  choose P spec live using packs
  choose g bound using fun i n => (spec i n).1.bddAbove
  obtain ⟨few,split⟩ := lt_min_iff.mp size
  obtain ⟨c,rich⟩ := rich_intervals_of_lt g few split
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat (Σ n, L n)
  choose t high paint using fun i n (a : L n) => rich i (code ⟨n,a⟩) n
  choose b cap using fun i n =>
    (finite_range (fun a : L n => g i (t i n a))).bddAbove
  obtain ⟨f,hit⟩ := frequent_bound b few
  let W (n) (a : L n) := D n ∩ Iio (f n) ∩ c ⁻¹' {code ⟨n,a⟩}
  refine ⟨W,fun n _ => (finite_Iio (f n)).subset fun _ m => m.1.2,
    fun _ _ _ m => m.1.1,?_,?_⟩
  · intro n a m b x hx hy
    exact inj ((show c x = code ⟨n,a⟩ from hx.2).symm.trans hy.2)
  intro u i small
  let T (n : ℕ) := t i n (u n)
  let H := {n | b i n < f n}
  have inf : (T '' H).Infinite := by
    intro fin
    obtain ⟨N,hN⟩ := fin.bddAbove
    obtain ⟨n,mem,gt⟩ := (hit i).exists_gt N
    exact (gt.trans (high i n (u n))).not_ge (hN (mem_image_of_mem T mem))
  apply live i _ inf
  apply (K i).subset_small small
  intro x hx
  obtain ⟨_,⟨n,hn,rfl⟩,m⟩ := mem_iUnion₂.mp hx
  obtain ⟨inD,lo⟩ := (spec i (T n)).2 m
  have hi : x ≤ g i (T n) := bound i (T n) m
  have cost : g i (T n) ≤ b i n := cap i n (mem_range_self (u n))
  exact mem_iUnion.mpr ⟨n,⟨dec (high i n (u n)).le inD,(hi.trans cost).trans_lt hn⟩,
    paint i n (u n) x lo hi⟩

namespace DisjointChoices
variable {W : ∀ n, L n → Set ℕ} (h : DisjointChoices K D W)
include h

theorem diagonal (dec : Antitone D) (u : ∀ n, L n) :
    (⋃ n, W n (u n)) ⊆ D 0 ∧ ∀ m, AlmostSubset (⋃ n, W n (u n)) (D m) := by
  constructor
  · intro x hx
    obtain ⟨n,m⟩ := mem_iUnion.mp hx
    exact dec (Nat.zero_le _) (h.below _ _ m)
  intro m
  apply ((finite_Iio m).biUnion fun n _ => h.finite n (u n)).subset
  intro x hx
  obtain ⟨n,t⟩ := mem_iUnion.mp hx.1
  exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun le => hx.2 (dec le (h.below _ _ t))),t⟩

theorem finite_inter (u v : ∀ n, L n) (diff : {n | u n = v n}.Finite) :
    ((⋃ n, W n (u n)) ∩ (⋃ n, W n (v n))).Finite := by
  apply (diff.biUnion fun n _ => h.finite n (u n)).subset
  intro x hx
  obtain ⟨n,a⟩ := mem_iUnion.mp hx.1
  obtain ⟨m,b⟩ := mem_iUnion.mp hx.2
  have eq := h.separate n _ m _ x a b
  have e : n = m := congrArg Sigma.fst eq
  subst m
  exact mem_iUnion₂.mpr ⟨n,eq_of_heq (Sigma.mk.inj eq).2,a⟩

end DisjointChoices
end InfinitaryCombinatorics.SetIdeal
