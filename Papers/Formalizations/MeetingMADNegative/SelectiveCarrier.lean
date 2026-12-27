import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Actual selective-carrier diagonal and finite-arity Ramsey property

The single selective-ultrafilter hypothesis is pair Ramsey.  The finite-arity
homogenization and simultaneous tail diagonal are derived, rather than
postulated for each local lift.
-/
namespace Formalizations.MeetingMADNegative

open Filter

/-- Ramsey selectivity in its two-coordinate form. -/
def PairRamsey (U : Ultrafilter ℕ) : Prop :=
  ∀ R : ℕ → ℕ → Prop, ∃ Y : Set ℕ, Y ∈ U ∧
    ((∀ x ∈ Y, ∀ y ∈ Y, x < y → R x y) ∨
      (∀ x ∈ Y, ∀ y ∈ Y, x < y → ¬ R x y))

theorem carrier_tail_nonempty (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) {Y : Set ℕ} (hy : Y ∈ U) (n : ℕ) :
    ∃ y ∈ Y, n < y := by
  have ht : {y : ℕ | n < y} ∈ U := hu (eventually_gt_atTop n)
  obtain ⟨y,hy,ht⟩ := nonempty_of_mem (inter_mem hy ht)
  exact ⟨y,hy,ht⟩

/-- A diagonal Ramsey carrier follows all prescribed one-coordinate future
sets, including the common carrier in which the diagonal is taken. -/
theorem selective_diagonal (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {Y : Set ℕ} (hy : Y ∈ U) (D : ℕ → Set ℕ) (hd : ∀ n, D n ∈ U) :
    ∃ H : Set ℕ, H ∈ U ∧ H ⊆ Y ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → y ∈ D x := by
  obtain ⟨H,hH,hmono⟩ := hs (fun x y => y ∈ D x)
  refine ⟨H ∩ Y, inter_mem hH hy, Set.inter_subset_right, ?_⟩
  rcases hmono with h | h
  · intro x hx y hyy hxy
    exact h x hx.1 y hyy.1 hxy
  · obtain ⟨x,hx⟩ := nonempty_of_mem hH
    obtain ⟨y,hy',hxy⟩ := carrier_tail_nonempty U hu (inter_mem hH (hd x)) x
    exact False.elim (h x hx y hy'.1 hxy hy'.2)

/-- Finite initial intersections are actual ultrafilter-large sets. -/
def PrefixCarrier (D : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => D 0
  | n+1 => PrefixCarrier D n ∩ D (n+1)

theorem prefixCarrier_mem (U : Ultrafilter ℕ) (D : ℕ → Set ℕ)
    (hD : ∀ n, D n ∈ U) (n : ℕ) : PrefixCarrier D n ∈ U := by
  induction n with
  | zero => exact hD 0
  | succ n ih => exact inter_mem ih (hD (n+1))

theorem prefixCarrier_subset (D : ℕ → Set ℕ) {i n : ℕ} (h : i ≤ n) :
    PrefixCarrier D n ⊆ D i := by
  induction n with
  | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero h
      subst i
      exact Set.Subset.rfl
  | succ n ih =>
      by_cases hi : i ≤ n
      · exact Set.inter_subset_left.trans (ih hi)
      · have hi' : i = n+1 := by omega
        subst i
        exact Set.inter_subset_right

/-- The countably many local lift carriers have one almost-subset carrier. -/
theorem selective_pseudointersection (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (D : ℕ → Set ℕ) (hd : ∀ n, D n ∈ U) :
    ∃ H : Set ℕ, H ∈ U ∧ ∀ n, ∃ k : ℕ,
      ∀ x ∈ H, k < x → x ∈ D n := by
  obtain ⟨H,hH,_,hdiag⟩ := selective_diagonal U hu hs Filter.univ_mem
    (PrefixCarrier D) (prefixCarrier_mem U D hd)
  refine ⟨H,hH,?_⟩
  intro n
  obtain ⟨k,hk,hnk⟩ := carrier_tail_nonempty U hu hH n
  exact ⟨k, fun x hx hkx => prefixCarrier_subset D hnk.le (hdiag k hk x hx hkx)⟩

/-- Pair Ramsey implies every finite-color finite-arity ordered tuple
Ramsey theorem. The color range is an actual finite type. -/
theorem selective_list_ramsey (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {α : Type*} [Finite α] (k : ℕ) (c : List ℕ → α) :
    ∃ H : Set ℕ, H ∈ U ∧ ∃ v : α, ∀ l : List ℕ,
      l.Pairwise (· < ·) → l.length = k → (∀ x ∈ l, x ∈ H) → c l = v := by
  classical
  induction k generalizing c with
  | zero =>
      refine ⟨Set.univ,Filter.univ_mem,c [],?_⟩
      intro l _ hlen _
      have hl : l = [] := List.length_eq_zero_iff.mp hlen
      simp [hl]
  | succ k ih =>
      have hfor : ∀ x : ℕ, ∃ H : Set ℕ, H ∈ U ∧ ∃ v : α, ∀ l : List ℕ,
          l.Pairwise (· < ·) → l.length = k → (∀ y ∈ l, y ∈ H) →
          c (x :: l) = v := by
        intro x
        exact ih (fun l => c (x :: l))
      choose H hH v hv using hfor
      have hev : ∀ᶠ x : ℕ in (U : Filter ℕ), ∃ a : α, v x = a :=
        Filter.Eventually.of_forall (fun x => ⟨v x,rfl⟩)
      obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp hev
      obtain ⟨Y,hY,hsub,hd⟩ := selective_diagonal U hu hs ha H hH
      refine ⟨Y,hY,a,?_⟩
      intro l hsort hlen hl
      cases l with
      | nil => simp at hlen
      | cons x xs =>
          have hx := hl x List.mem_cons_self
          have hxs := (List.pairwise_cons.mp hsort)
          have hlen' : xs.length = k := by simpa using hlen
          have hxsv : ∀ y ∈ xs, y ∈ H x := by
            intro y hy
            exact hd x hx y (hl y (List.mem_cons_of_mem _ hy)) (hxs.1 y hy)
          exact (hv x xs hxs.2 hlen' hxsv).trans (hsub hx)

/-- A nonprincipal selective ultrafilter can choose arbitrarily spaced
remaining free points relative to any old unbounded anchor carrier. The
numerical gap requirement increases with the preceding physical point. -/
theorem selective_gap_bound (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {Y : Set ℕ} (hy : Y ∈ U) (f : ℕ → ℕ) :
    ∃ H : Set ℕ, H ∈ U ∧ H ⊆ Y ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → f x < y := by
  exact selective_diagonal U hu hs hy (fun x => {y | f x < y})
    (fun x => hu (eventually_gt_atTop (f x)))

#print axioms selective_diagonal
#print axioms selective_pseudointersection
#print axioms selective_list_ramsey
#print axioms selective_gap_bound

end Formalizations.MeetingMADNegative
