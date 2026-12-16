import Mathlib.SetTheory.Cardinal.Continuum
import InfinitaryCombinatorics.Partitions.Bracket
import InfinitaryCombinatorics.Partitions.ErdosRado

/-! Three ways to use the square-bracket relation. Unordered pairs,
uncountable subdomains, and colourings specified only for x < y. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v
variable {V : Type u} {K : Type v} {μ : Cardinal.{u}}

/-- Colourings of finite sets evaluated only on the specified arity. -/
def FiniteBracket (V : Type u) (K : Type v) (n : ℕ) (μ : Cardinal.{u}) : Prop :=
  ∀ f : Finset V → K, ∃ s : Set V, #s = μ ∧ ∃ k,
    ∀ a : Finset V, a.card = n → (↑a : Set V) ⊆ s → f a ≠ k

theorem finiteBracket_two_iff [Nonempty K] : FiniteBracket V K 2 μ ↔ PairBracket V K μ := by
  classical
  constructor
  · intro h c
    obtain ⟨f,hf⟩ := c.exists_finset
    obtain ⟨s,hs,k,m⟩ := h f
    refine ⟨s,hs,k,PairColoring.omits_iff.mpr fun x hx y hy ne => ?_⟩
    rw [← hf x y ne {x,y} (by simp)]
    exact m _ (Finset.card_eq_two.mpr ⟨x,y,ne,rfl⟩) (by simp [Set.insert_subset_iff,hx,hy])
  intro h f
  let c : PairColoring V K := ⟨fun x y => f {x,y},fun x y => congrArg f (Finset.pair_comm x y)⟩
  obtain ⟨s,hs,k,m⟩ := h c
  refine ⟨s,hs,k,fun a ha sub => ?_⟩
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp ha
  exact PairColoring.omits_iff.mp m x (sub (by simp)) y (sub (by simp)) ne

theorem pairBracket_iff_uncountable :
    PairBracket V K ℵ₁ ↔ ∀ c : PairColoring V K, ∃ s : Set V, ¬ s.Countable ∧ ∃ k, c.Omits s k := by
  constructor
  · intro h c
    obtain ⟨s,hs,m⟩ := h c
    exact ⟨s,fun ct => aleph0_lt_aleph_one.not_ge
      (hs.ge.trans (le_aleph0_iff_set_countable.mpr ct)),m⟩
  intro h c
  obtain ⟨s,big,k,m⟩ := h c
  have l : ℵ₁ ≤ #s := aleph_one_le_iff.mpr (lt_of_not_ge
    fun u => big (le_aleph0_iff_set_countable.mp u))
  obtain ⟨t,sub,e⟩ := le_mk_iff_exists_subset.mp l
  exact ⟨t,e,k,m.mono sub⟩

theorem allColors_iff_uncountable [LinearOrder V] {c : PairColoring V K} :
    AllColors c ℵ₁ ↔ ∀ s : Set V, ¬ s.Countable →
      ∀ k, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k := by
  rw [allColors_iff_large]
  simp only [aleph_one_le_iff,lt_iff_not_ge,le_aleph0_iff_set_countable,
    Set.eq_univ_iff_forall,PairColoring.mem_colorsOn_iff_lt]

def PairColoring.ofLT [LinearOrder V] (f : ∀ x y : V, x < y → K) (d : K) :
    PairColoring V K where
  color x y := if h : x < y then f x y h else if h : y < x then f y x h else d
  symm x y := by
    rcases lt_trichotomy x y with h|rfl|h
    · simp [h,h.asymm]
    · rfl
    simp [h,h.asymm]

theorem not_pairBracket_iff_lt [LinearOrder V] [Nonempty K] :
    ¬ PairBracket V K μ ↔ ∃ f : ∀ x y : V, x < y → K,
      ∀ s : Set V, #s = μ → ∀ k, ∃ x ∈ s, ∃ y ∈ s, ∃ l : x < y, f x y l = k := by
  rw [not_pairBracket_iff]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun x y _ => c.color x y,fun s hs k => ?_⟩
    obtain ⟨x,hx,y,hy,l,e⟩ := PairColoring.mem_colorsOn_iff_lt.mp
      (show k ∈ c.colorsOn s from h s hs k)
    exact ⟨x,hx,y,hy,l,e⟩
  rintro ⟨f,h⟩
  refine ⟨PairColoring.ofLT f (Classical.arbitrary K),fun s hs k => ?_⟩
  obtain ⟨x,hx,y,hy,l,e⟩ := h s hs k
  exact ⟨x,hx,y,hy,l.ne,by simp [PairColoring.ofLT,l,e]⟩

theorem PairBracket.erdosRado {κ : Cardinal.{u}} {C : Type u} [Nontrivial C]
    (hk : ℵ₀ ≤ κ) (hc : #C ≤ κ) (hv : 2 ^ κ < #V) :
    PairBracket V C (Order.succ κ) :=
  (PairPartition.erdosRado hk hc hv).bracket

/-- The CH side of the countable-colour relation at the successor of ℵ₁. -/
theorem pairBracket_of_ch {X : Type} (ch : Cardinal.continuum.{0} = ℵ₁)
    (large : Order.succ ℵ₁ ≤ #X) : PairBracket X ℕ ℵ₁ := by
  rw [← succ_aleph0]
  exact PairBracket.erdosRado le_rfl mk_nat.le
    ((two_power_aleph0.trans ch).trans_lt ((Order.lt_succ _).trans_le large))

end InfinitaryCombinatorics
