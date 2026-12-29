import InfinitaryCombinatorics.Principles.PaletteSuccessors
import InfinitaryCombinatorics.Bridges.PaperLib.Independent

/-!
# Simultaneous finite patterns in continuum many colorings

Hausdorff independence on a countable alphabet lets one choose a
continuum of countable colorings. Every finite prescription is read
on an entire fiber of the original coloring. In particular the
diagonal cutoff remains uniform across all finite prescriptions.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal Invariants
universe u

/-- Encode the value at a coordinate by the first marked bit there. -/
theorem independent_countable_codes :
    ∃ read : Set ℕ → ℕ → ℕ,
      ∀ (F : Finset (Set ℕ)) (p : Set ℕ → ℕ), ∃ n, ∀ a ∈ F, read a n = p a := by
  classical
  obtain ⟨B,ind,size⟩ := PaperLib.exists_isIndependentFamily_card_two_pow ℕ
  have num : #(Set ℕ × ℕ) ≤ #B := by
    simp only [size,mk_prod,Cardinal.lift_id,mk_set,mk_nat,two_power_aleph0]
    exact mul_le_of_le aleph0_lt_continuum.le le_rfl aleph0_lt_continuum.le
  obtain ⟨e⟩ : Nonempty (Set ℕ × ℕ ↪ B) := num
  let bit (z : Set ℕ × ℕ) := (e z).val
  have inj : Function.Injective bit := Subtype.val_injective.comp e.injective
  have sub : range bit ⊆ B := by
    rintro _ ⟨z,rfl⟩
    exact (e z).property
  let read (a : Set ℕ) (n : ℕ) :=
    if h : ∃ i, n ∈ bit (a,i) then Nat.find h else 0
  refine ⟨read,fun F p => ?_⟩
  let P := F.image fun a => (a,p a)
  let Q := F.biUnion fun a => (Finset.range (p a)).image fun i => (a,i)
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (lt_irrefl _) (Finset.mem_range.mp hj)
  have card := ind.card_biInter_compl_of_injective inj sub dis
  obtain ⟨n,yes,no⟩ := (aleph0_le_mk_set.mp (card.trans mk_nat).ge).nonempty
  refine ⟨n,fun a ha => ?_⟩
  have marked : n ∈ bit (a,p a) :=
    mem_iInter₂.mp yes (a,p a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have found : ∃ i, n ∈ bit (a,i) := ⟨p a,marked⟩
  unfold read
  rw [dite_eq_left found]
  refine le_antisymm (Nat.find_min' found marked) (le_of_not_gt fun lt => ?_)
  have mem : (a,Nat.find found) ∈ Q := Finset.mem_biUnion.mpr
    ⟨a,ha,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr lt,rfl⟩⟩
  exact (mem_iInter₂.mp no _ mem) (Nat.find_spec found)

/-- All finite patterns occur stationarily often on the same successful
rows. The diagonal test uses the same set of positions for each pattern
through all earlier clubs, and one cutoff for all patterns at once. -/
theorem independent_successor_guessing {ν τ : Cardinal.{u}}
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) < τ)
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ)
      (c : Point (Order.succ ν) → ULift.{u} ℕ)
      (d : Set ℕ → Point (Order.succ ν) → ℕ),
      let J := coloredGuessIdeal hc S f c
      GuessesSuccessors S f ∧ J.IsProper ∧ J.Normal ∧ Function.Injective d ∧
      (∀ E, IsClub E → Stationary {δ ∈ S |
        ∀ (F : Finset (Set ℕ)) (p : Set ℕ → ℕ),
          Stationary {k | f δ (Order.succ k) ∈ E ∧ ∀ a ∈ F, d a k = p a}}) ∧
      ∀ T, Positive J T → ∀ E : Point τ → Set (Point τ), (∀ x, IsClub (E x)) →
        Positive J {δ ∈ S ∩ T |
          ∃ D : Finset (Set ℕ) → (Set ℕ → ℕ) → Set (Point (Order.succ ν)),
            (∀ F p, Stationary (D F p) ∧ ∀ k ∈ D F p, ∀ a ∈ F, d a k = p a) ∧
            ∀ x < δ, ∃ j, ∀ F p, ∀ k ∈ D F p, j ≤ k → f δ (Order.succ k) ∈ E x} := by
  classical
  intro hc
  obtain ⟨f,c,guess,proper,normal,hit⟩ := shelah_small_palette_guessing hn ht gap
    (ULift.{u} ℕ) (Or.inl ⟨inferInstance,bound⟩) hs hS
  obtain ⟨read,codes⟩ := independent_countable_codes
  choose code eval using codes
  let d (a : Set ℕ) (k : Point (Order.succ ν)) := read a (c k).down
  have realizes (F : Finset (Set ℕ)) (p : Set ℕ → ℕ) (k : Point (Order.succ ν))
      (eq : c k = ULift.up (code F p)) : ∀ a ∈ F, d a k = p a := by
    unfold d
    rw [eq]
    exact eval F p
  have patterns (E) (hE : IsClub E) :
      Stationary {δ ∈ S | ∀ (F : Finset (Set ℕ)) (p : Set ℕ → ℕ),
        Stationary {k | f δ (Order.succ k) ∈ E ∧ ∀ a ∈ F, d a k = p a}} := by
    apply (hit E hE).mono
    intro δ h
    refine ⟨h.1,fun F p => ?_⟩
    exact (h.2 (ULift.up (code F p))).mono fun k m => ⟨m.1,realizes F p k m.2⟩
  refine ⟨f,c,d,guess,proper,normal,?_,patterns,?_⟩
  · intro a b eq
    by_contra ne
    let p (z : Set ℕ) : ℕ := if z = a then 0 else 1
    obtain ⟨δ,⟨_,all⟩,_⟩ := patterns univ IsClub.univ univ IsClub.univ
    obtain ⟨k,⟨_,m⟩,_⟩ := all {a,b} p univ IsClub.univ
    have same := (m a (by simp)).symm.trans ((congrFun eq k).trans (m b (by simp)))
    simp [p,Ne.symm ne] at same
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) := by
    simpa using PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x
  intro T pos E hE bad
  apply coloredGuessIdeal.diagonal_hits hc guess.rows small pos E hE
  apply (coloredGuessIdeal hc S f c).subset_small bad
  rintro δ ⟨m,D,colors,tail⟩
  refine ⟨m,fun F p => D (ULift.up (code F p)),fun F p => ?_,fun x hx => ?_⟩
  · exact ⟨(colors _).1,fun k hk => realizes F p k ((colors _).2 k hk)⟩
  obtain ⟨j,hj⟩ := tail x hx
  exact ⟨j,fun F p => hj (ULift.up (code F p))⟩

end InfinitaryCombinatorics
