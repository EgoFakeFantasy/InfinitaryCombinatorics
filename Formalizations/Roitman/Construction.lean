/- Adapted from jjpelay/roitman-lean, 31512df38d0ec2f5e7232c30d9592b7682e49eed.
   José de Jesús Pelayo Gómez, Apache-2.0. See docs/PCF-LICENSE.
   First construction only. Merged modules, narrowed imports, isolated
   namespace and adapted to Lean / Mathlib 4.30.0. -/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common

namespace InfinitaryCombinatorics.Formalizations

/-! ## Basic -/

/-! Elementary combinatorics from Section 2 of the earlier draft of arXiv:2610.00639 (first construction). -/
namespace Roitman

noncomputable def count (x : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun i => i ∈ x)).card

def K (d : ℕ → ℕ) (x : Set ℕ) : Prop := ∀ n, n + 1 ≤ count x (d n)

def h (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => d (h d j) + 1

def interval (d : ℕ → ℕ) (j : ℕ) : Set ℕ := Set.Ico (h d j) (h d (j + 1))

def traceSet (c : ℕ → Set ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {i | ∀ k, i ∈ c k → i < g k}

theorem count_mono {x y : Set ℕ} (hxy : x ⊆ y) (N : ℕ) : count x N ≤ count y N := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hxy hi.2⟩

theorem K_mono {d : ℕ → ℕ} {x y : Set ℕ} (hx : K d x) (hxy : x ⊆ y) : K d y :=
  fun n => (hx n).trans (count_mono hxy (d n))

theorem count_le_card {x : Set ℕ} (hx : x.Finite) (N : ℕ) :
    count x N ≤ hx.toFinset.card := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact hx.mem_toFinset.mpr (Finset.mem_filter.mp hi).2

theorem K_infinite {d : ℕ → ℕ} {x : Set ℕ} (hx : K d x) : x.Infinite := by
  intro hfin
  have h₁ := hx hfin.toFinset.card
  have h₂ := count_le_card hfin (d hfin.toFinset.card)
  omega

theorem h_strictMono {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n) : StrictMono (h d) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [h]
  exact Nat.lt_succ_of_le (hd _)

theorem le_h {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n) (j : ℕ) : j ≤ h d j :=
  (h_strictMono hd).id_le j

theorem interval_nonempty {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n) (j : ℕ) :
    (interval d j).Nonempty :=
  ⟨h d j, le_rfl, (h_strictMono hd) (Nat.lt_succ_self j)⟩

theorem interval_finite (d : ℕ → ℕ) (j : ℕ) : (interval d j).Finite :=
  Set.finite_Ico _ _

theorem K_meets_interval {d : ℕ → ℕ} {x : Set ℕ} (hx : K d x) (j : ℕ) :
    (x ∩ interval d j).Nonempty := by
  classical
  by_contra hn
  have hsub : (Finset.range (d (h d j) + 1)).filter (fun i => i ∈ x) ⊆
      Finset.range (h d j) := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi
    have hi₃ := Finset.mem_range.mp hi₁
    apply Finset.mem_range.mpr
    by_contra hi₄
    apply hn
    exact ⟨i, hi₂, by change h d j ≤ i ∧ i < d (h d j) + 1; omega⟩
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_range] at hc
  have hxj := hx (h d j)
  change h d j + 1 ≤ ((Finset.range (d (h d j) + 1)).filter (fun i => i ∈ x)).card at hxj
  omega

theorem not_K_of_missed_interval {d : ℕ → ℕ} {z : Set ℕ} {j : ℕ}
    (hz : Disjoint z (interval d j)) : ¬ K d z := by
  intro hk
  obtain ⟨i, hiz, hii⟩ := K_meets_interval hk j
  exact Set.disjoint_left.mp hz hiz hii

theorem infinite_diff_of_infinite_missed {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n)
    {x z : Set ℕ} (hx : K d x)
    (hz : {j | Disjoint z (interval d j)}.Infinite) : (x \ z).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, hNj⟩ := hz.exists_gt N
  obtain ⟨i, hix, hij⟩ := K_meets_interval hx j
  refine ⟨i, ⟨hix, ?_⟩, ?_⟩
  · intro hiz
    exact Set.disjoint_left.mp hj hiz hij
  · have := le_h hd j
    have := hij.1
    omega

theorem exists_count_le_of_not_K {d : ℕ → ℕ} {x : Set ℕ} (hx : ¬ K d x) :
    ∃ m, count x (d m) ≤ m := by
  simp only [K, not_forall, not_le] at hx
  obtain ⟨m, hm⟩ := hx
  exact ⟨m, by omega⟩

def hittingSet (G E : Set ℕ) (N : ℕ) : Set ℕ := (G \ E) ∩ Set.Iic N

theorem hittingSet_finite (G E : Set ℕ) (N : ℕ) : (hittingSet G E N).Finite :=
  (Set.finite_Iic N).subset (fun _ hi => hi.2)

theorem hittingSet_meets {G E x : Set ℕ} {N m : ℕ}
    (hGE : count (G ∩ E) N ≤ m) (hxG : x ⊆ G) (hx : m + 1 ≤ count x N) :
    (x ∩ hittingSet G E N).Nonempty := by
  classical
  by_contra hn
  have hc : count x N ≤ count (G ∩ E) N := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiN, hix⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_filter, Set.mem_inter_iff]
    refine ⟨hiN, hxG hix, ?_⟩
    by_contra hiE
    apply hn
    refine ⟨i, hix, ⟨hxG hix, hiE⟩, ?_⟩
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hiN)
  omega

theorem finite_hitting {d : ℕ → ℕ} {G E : Set ℕ} (hG : K d G)
    (hGE : ¬ K d (G ∩ E)) :
    ∃ m, count (G ∩ E) (d m) ≤ m ∧
      (hittingSet G E (d m)).Finite ∧ (hittingSet G E (d m)).Nonempty ∧
      ∀ x, K d x → x ⊆ G → (x ∩ hittingSet G E (d m)).Nonempty := by
  obtain ⟨m, hm⟩ := exists_count_le_of_not_K hGE
  refine ⟨m, hm, hittingSet_finite _ _ _, ?_, ?_⟩
  · exact (hittingSet_meets hm (Set.Subset.refl G) (hG m)).mono Set.inter_subset_right
  · intro x hx hxG
    exact hittingSet_meets hm hxG (hx m)

theorem subset_traceSet_iff {x : Set ℕ} {c : ℕ → Set ℕ} {g : ℕ → ℕ} :
    x ⊆ traceSet c g ↔ ∀ k, x ∩ c k ⊆ Set.Iio (g k) := by
  constructor
  · intro hx k i hi
    exact hx hi.1 k hi.2
  · intro hx i hi k hic
    exact hx k ⟨hi, hic⟩

theorem traceSet_inter_finite (c : ℕ → Set ℕ) (g : ℕ → ℕ) (k : ℕ) :
    (traceSet c g ∩ c k).Finite :=
  (Set.finite_Iio (g k)).subset (fun _ hi => hi.1 k hi.2)

@[simp] theorem h_zero (d : ℕ → ℕ) : h d 0 = 0 := rfl
@[simp] theorem h_succ (d : ℕ → ℕ) (j : ℕ) : h d (j + 1) = d (h d j) + 1 := rfl

@[simp] theorem mem_interval {d : ℕ → ℕ} {j i : ℕ} :
    i ∈ interval d j ↔ h d j ≤ i ∧ i < h d (j + 1) := Iff.rfl

theorem intervals_disjoint {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (interval d j) (interval d k) := by
  apply Set.disjoint_left.mpr
  intro i hij hik
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · have hh := (h_strictMono hd).monotone (Nat.succ_le_of_lt hjk)
    exact (not_lt_of_ge (hh.trans hik.1)) hij.2
  · have hh := (h_strictMono hd).monotone (Nat.succ_le_of_lt hkj)
    exact (not_lt_of_ge (hh.trans hij.1)) hik.2

theorem exists_trace_bound {x : Set ℕ} {c : ℕ → Set ℕ}
    (hx : ∀ k, (x ∩ c k).Finite) : ∃ g : ℕ → ℕ, x ⊆ traceSet c g := by
  have hb : ∀ k, ∃ N : ℕ, ∀ i ∈ x ∩ c k, i < N := by
    intro k
    obtain ⟨N, hN⟩ := (hx k).bddAbove
    exact ⟨N + 1, fun i hi => Nat.lt_succ_of_le (hN hi)⟩
  choose g hg using hb
  exact ⟨g, subset_traceSet_iff.mpr hg⟩

theorem traceSet_mono {c : ℕ → Set ℕ} {f g : ℕ → ℕ} (hfg : ∀ k, f k ≤ g k) :
    traceSet c f ⊆ traceSet c g := by
  intro i hi k hic
  exact (hi k hic).trans_le (hfg k)

end Roitman

/-! ## Bookkeeping -/

/-! Bookkeeping for the recursion: a small copy of omega one, enumerations
of its proper initial segments, and schedules repeating every requirement. -/

noncomputable section

namespace Roitman.Bookkeeping

open Set Ordinal Cardinal

/-- The countable ordinals, represented by a type in universe zero. -/
abbrev I := (ω₁ : Ordinal.{0}).ToType

instance : Nonempty I :=
  Ordinal.nonempty_toType_iff.mpr (Cardinal.isSuccLimit_omega 1).bot_lt.ne'

instance : OrderBot I := WellFoundedLT.toOrderBot I

theorem cardinal_I : Cardinal.mk I = ℵ₁ := by
  simp [I]

/-- Adding a finite sequence of natural numbers does not enlarge omega one. -/
def normalizedIndexEquiv : (I × List ℕ) ≃ I :=
  Classical.choice (Cardinal.eq.mp (by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, cardinal_I,
      Cardinal.mk_list_eq_max_mk_aleph0, Cardinal.mk_nat, max_self]
    exact Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le
      Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_ne_zero))

instance countableIio (a : I) : Countable (Set.Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt a (by simp [I])
  simpa [cardinal_I] using h

instance countableIic (a : I) : Countable (Set.Iic a) := by
  have h : (Set.Iic a).Countable := by
    rw [← Set.Iio_insert]
    exact (Set.to_countable (Set.Iio a)).insert a
  exact h.to_subtype

/-- An enumeration of the earlier indices, permitting `none` at empty stages. -/
def enumEarlier (a : I) (n : ℕ) : Option I :=
  letI := Encodable.ofCountable (Set.Iio a)
  (Encodable.decode n : Option (Set.Iio a)).map Subtype.val

theorem enumEarlier_lt {a j : I} {n : ℕ}
    (h : enumEarlier a n = some j) : j < a := by
  unfold enumEarlier at h
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
  exact hk ▸ k.property

theorem enumEarlier_complete {a j : I} (h : j < a) :
    ∃ n, enumEarlier a n = some j := by
  letI := Encodable.ofCountable (Set.Iio a)
  refine ⟨Encodable.encode (⟨j, h⟩ : Set.Iio a), ?_⟩
  simp [enumEarlier, Encodable.encodek]

/-- A surjective enumeration of a nonempty countable requirement type. -/
def enumerate (R : Type*) [Countable R] [Nonempty R] : ℕ → R :=
  letI := Encodable.ofCountable R
  fun n => (Encodable.decode n).getD (Classical.choice ‹Nonempty R›)

theorem enumerate_surjective (R : Type*) [Countable R] [Nonempty R] :
    Function.Surjective (enumerate R) := by
  letI := Encodable.ofCountable R
  exact Encodable.surjective_decode_getD R _

/-- Every requirement appears infinitely often in this schedule. -/
def fairSchedule (R : Type*) [Countable R] [Nonempty R] (n : ℕ) : R :=
  enumerate R (Nat.unpair n).1

theorem fairSchedule_infinite (R : Type*) [Countable R] [Nonempty R] (r : R) :
    {n | fairSchedule R n = r}.Infinite := by
  obtain ⟨k, hk⟩ := enumerate_surjective R r
  apply (Set.infinite_range_of_injective (f := fun n => Nat.pair k n) ?_).mono
  · rintro _ ⟨n, rfl⟩
    simpa [fairSchedule] using hk
  · intro n m h
    exact (Nat.pair_eq_pair.mp h).2

/-- The ordinal represented by an index. -/
def ord (a : I) : Ordinal := a.toOrd.val

theorem ord_lt_omega_one (a : I) : ord a < ω₁ := a.toOrd.property

@[simp] theorem ord_le_ord {a b : I} : ord a ≤ ord b ↔ a ≤ b :=
  Ordinal.ToType.mk.symm.le_iff_le

@[simp] theorem ord_lt_ord {a b : I} : ord a < ord b ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

private def raiseStep (f : I → I) (a : I) (previous : ∀ b, b < a → I) : I :=
  Ordinal.ToType.mk ⟨max (ord (f a))
      (⨆ b : Set.Iio a, Order.succ (ord (previous b.val b.property))), by
    apply max_lt (ord_lt_omega_one (f a))
    apply Ordinal.iSup_lt_omega_one
    intro b
    exact (Cardinal.isSuccLimit_omega 1).succ_lt (ord_lt_omega_one _)⟩

private theorem ord_raiseStep (f : I → I) (a : I) (previous : ∀ b, b < a → I) :
    ord (raiseStep f a previous) = max (ord (f a))
      (⨆ b : Set.Iio a, Order.succ (ord (previous b.val b.property))) := by
  simp [ord, raiseStep]

private theorem raiseStep_bound (f : I → I) (a : I) (previous : ∀ b, b < a → I) :
    f a ≤ raiseStep f a previous := by
  rw [← ord_le_ord, ord_raiseStep]
  exact le_max_left _ _

private theorem raiseStep_previous (f : I → I) (a b : I)
    (previous : ∀ b, b < a → I) (h : b < a) :
    previous b h < raiseStep f a previous := by
  rw [← ord_lt_ord, ord_raiseStep]
  apply (Order.lt_succ (ord (previous b h))).trans_le
  exact (Ordinal.le_iSup _ (⟨b, h⟩ : Set.Iio a)).trans (le_max_right _ _)

/-- Raise any map on omega one to a strictly increasing pointwise majorant. -/
private def raise (f : I → I) : I → I :=
  wellFounded_lt.fix (raiseStep f)

private theorem raise_eq (f : I → I) (a : I) :
    raise f a = raiseStep f a (fun b _ => raise f b) := by
  exact WellFounded.fix_eq _ _ _

private theorem le_raise (f : I → I) (a : I) : f a ≤ raise f a := by
  rw [raise_eq]
  exact raiseStep_bound _ _ _

private theorem raise_strictMono (f : I → I) : StrictMono (raise f) := by
  intro a b h
  rw [raise_eq f b]
  exact raiseStep_previous f b a (fun j _ => raise f j) h

private def pairEquiv : (I × I) ≃ I :=
  Classical.choice (Cardinal.eq.mp (by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, cardinal_I]
    exact Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le))

/-- An injective assignment of pair requirements to stages. Unassigned stages
are allowed; the assigned stage is always late enough to know its first index. -/
def gamma (p : I × I) : I :=
  raise (fun a => (pairEquiv.symm a).1) (pairEquiv p)

theorem gamma_injective : Function.Injective gamma :=
  (raise_strictMono _).injective.comp pairEquiv.injective

theorem le_gamma (a b : I) : a ≤ gamma (a, b) := by
  simpa [gamma] using le_raise (fun a => (pairEquiv.symm a).1) (pairEquiv (a, b))

/-- At unassigned stages we repeat the harmless requirement `(⊥, ⊥)`. -/
def task (i : I) : I × I := by
  classical
  exact if h : ∃ p, gamma p = i then h.choose else (⊥, ⊥)

theorem task_gamma (p : I × I) : task (gamma p) = p := by
  classical
  have h : ∃ q, gamma q = gamma p := ⟨p, rfl⟩
  simp only [task, dif_pos h]
  exact gamma_injective h.choose_spec

theorem task_fst_le (i : I) : (task i).1 ≤ i := by
  classical
  unfold task
  split_ifs with h
  · have hle := le_gamma h.choose.1 h.choose.2
    simpa only [Prod.mk.eta, h.choose_spec] using hle
  · exact bot_le

end Roitman.Bookkeeping
end

/-! ## ConstructionDefs -/

noncomputable section
namespace Roitman
open Bookkeeping

def earlier (A : I → Set ℕ) (α : I) (k : ℕ) : Set ℕ :=
  (enumEarlier α k).elim ∅ A

def traceClass (d : I → ℕ → ℕ) (A : I → Set ℕ) (α β : I) : Set ℕ :=
  traceSet (earlier A α) (d β)

def gapIndices (d : I → ℕ → ℕ) (A : I → Set ℕ) (α : I) (u : Finset I) : Set ℕ :=
  {j | ∀ η ∈ u, Disjoint (A η) (interval (d α) j)}

/-- All invariants newly certified at an individual stage. -/
def GoodAt (d : I → ℕ → ℕ) (task : I → I × I) (ξ : I) (A : I → Set ℕ) : Prop :=
  (A ξ).Infinite ∧
  (∀ η, η < ξ → (A ξ ∩ A η).Finite) ∧
  (∀ α, α ≤ ξ → ∀ u : Finset I,
    (∀ η ∈ u, α ≤ η ∧ η ≤ ξ) → (gapIndices d A α u).Infinite) ∧
  (∀ x, K (d (task ξ).1) x → x ⊆ traceClass d A (task ξ).1 (task ξ).2 →
    (x ∩ A ξ).Infinite)

end Roitman
end

/-! ## ConstructionSupport -/

noncomputable section
namespace Roitman
open Bookkeeping

theorem earlier_congr {A B : I → Set ℕ} {α : I}
    (h : ∀ η, η < α → A η = B η) : earlier A α = earlier B α := by
  funext k
  unfold earlier
  cases he : enumEarlier α k with
  | none => rfl
  | some η => exact h η (enumEarlier_lt he)

theorem traceClass_congr {d : I → ℕ → ℕ} {A B : I → Set ℕ} {α β : I}
    (h : ∀ η, η < α → A η = B η) :
    traceClass d A α β = traceClass d B α β := by
  unfold traceClass
  rw [earlier_congr h]

theorem gapIndices_congr {d : I → ℕ → ℕ} {A B : I → Set ℕ}
    {α : I} {u : Finset I} (h : ∀ η ∈ u, A η = B η) :
    gapIndices d A α u = gapIndices d B α u := by
  ext j
  simp only [gapIndices, Set.mem_setOf_eq]
  constructor <;> intro hj η hη
  · rw [← h η hη]
    exact hj η hη
  · rw [h η hη]
    exact hj η hη

private theorem goodAt_transfer (d : I → ℕ → ℕ) (task : I → I × I)
    (task_le : ∀ ξ, (task ξ).1 ≤ ξ) (ξ : I) (A B : I → Set ℕ)
    (h : ∀ η, η ≤ ξ → A η = B η) (hA : GoodAt d task ξ A) :
    GoodAt d task ξ B := by
  obtain ⟨hinf, had, hgap, hcapture⟩ := hA
  have hξ := h ξ le_rfl
  refine ⟨hξ ▸ hinf, ?_, ?_, ?_⟩
  · intro η hη
    rw [← hξ, ← h η hη.le]
    exact had η hη
  · intro α hα u hu
    rw [← gapIndices_congr (fun η hη => h η (hu η hη).2)]
    exact hgap α hα u hu
  · intro x hx hxsub
    rw [← hξ]
    apply hcapture x hx
    rw [traceClass_congr (fun η hη => h η (hη.le.trans (task_le ξ)))]
    exact hxsub

theorem goodAt_locality (d : I → ℕ → ℕ) (task : I → I × I)
    (task_le : ∀ ξ, (task ξ).1 ≤ ξ) (ξ : I) (A B : I → Set ℕ)
    (h : ∀ η, η ≤ ξ → A η = B η) :
    GoodAt d task ξ A ↔ GoodAt d task ξ B :=
  ⟨goodAt_transfer d task task_le ξ A B h,
    goodAt_transfer d task task_le ξ B A (fun η hη => (h η hη).symm)⟩

/-- At a stage, every finite earlier gap requirement has already been
certified at its largest index. This also handles limit stages. -/
theorem gaps_before {d : I → ℕ → ℕ} {task : I → I × I}
    {ξ : I} {A : I → Set ℕ}
    (hprev : ∀ η, η < ξ → GoodAt d task η A)
    (α : I) (u : Finset I) (hu : ∀ η ∈ u, α ≤ η ∧ η < ξ) :
    (gapIndices d A α u).Infinite := by
  classical
  by_cases hne : u.Nonempty
  · have hm := hu (u.max' hne) (Finset.max'_mem u hne)
    exact (hprev (u.max' hne) hm.2).2.2.1 α hm.1 u
      (fun η hη => ⟨(hu η hη).1, Finset.le_max' u η hη⟩)
  · have he : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa [he, gapIndices] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end Roitman
end

/-! ## Recursion -/

/-! A local extension principle for well-ordered recursion.
The extension hypothesis is explicit: this theorem alone is not the
construction lemma from the manuscript. -/
namespace Roitman

theorem local_recursion {ι X : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [Inhabited X] (P : ι → (ι → X) → Prop)
    (locality : ∀ i f g, (∀ j, j ≤ i → f j = g j) → (P i f ↔ P i g))
    (extend : ∀ i f, (∀ j, j < i → P j f) →
      ∃ x, P i (Function.update f i x)) :
    ∃ f, ∀ i, P i f := by
  classical
  let chooseStep : ι → (ι → X) → X := fun i f =>
    if h : ∃ x, P i (Function.update f i x) then h.choose else default
  let step : (i : ι) → ((j : ι) → j < i → X) → X := fun i rec =>
    chooseStep i (fun j => if h : j < i then rec j h else default)
  let f : ι → X := WellFounded.fix wellFounded_lt step
  have fix_eq (i : ι) :
      f i = chooseStep i (fun j => if h : j < i then f j else default) := by
    exact WellFounded.fix_eq wellFounded_lt step i
  refine ⟨f, ?_⟩
  intro i
  induction i using (wellFounded_lt (α := ι)).induction with
  | h i ih =>
    let prev : ι → X := fun j => if j < i then f j else default
    have hp : ∀ j, j < i → P j prev := by
      intro j hj
      apply (locality j f prev ?_).mp (ih j hj)
      intro k hk
      simp only [prev, if_pos (lt_of_le_of_lt hk hj)]
    have hex := extend i prev hp
    have chosen : P i (Function.update prev i (chooseStep i prev)) := by
      simpa only [chooseStep, dif_pos hex] using hex.choose_spec
    apply (locality i (Function.update prev i (chooseStep i prev)) f ?_).mp chosen
    intro j hj
    by_cases heq : j = i
    · subst j
      simpa only [Function.update_self, prev, dite_eq_ite] using (fix_eq i).symm
    · have hlt : j < i := lt_of_le_of_ne hj heq
      simp [Function.update_of_ne heq, prev, hlt]

end Roitman

/-! ## Stage -/

/-!
# The countable finite-block construction

This file formalizes the diagonal recursion within a single stage of Section 3.
The two hypotheses are local choices: a finite hitting block outside finitely
many old sets, and an allowed gap above any prescribed bound.  Neither assumes
an infinite new set or any conclusion of the stage theorem.
-/

namespace Roitman

/-- A schedule visits each requirement arbitrarily late. -/
def FairSchedule (schedule : ℕ → ℕ) : Prop :=
  ∀ r N, ∃ n, N ≤ n ∧ schedule n = r

/-- Local finite choices suffice for the entire countable stage.  `targets`
may be uncountable: each finite block must hit every target simultaneously.
The permitted gaps already miss the appropriate finite union of old members. -/
theorem finiteBlocksStage
    (previous : ℕ → Set ℕ) (targets : Set (Set ℕ))
    (intervals : ℕ → ℕ → Finset ℕ) (allowed : ℕ → Set ℕ)
    (schedule : ℕ → ℕ) (fair : FairSchedule schedule)
    (blocks : ∀ n b : ℕ, ∃ s : Finset ℕ,
      s.Nonempty ∧
      (∀ i ∈ s, b ≤ i) ∧
      (∀ k ≤ n, ∀ i ∈ s, i ∉ previous k) ∧
      (∀ x ∈ targets, ∃ i ∈ s, i ∈ x))
    (gaps : ∀ r M : ℕ, ∃ j : ℕ,
      M ≤ j ∧ j ∈ allowed r ∧ ∀ i ∈ intervals r j, M ≤ i) :
    ∃ a : Set ℕ,
      a.Infinite ∧
      (∀ k, (a ∩ previous k).Finite) ∧
      (∀ x ∈ targets, (x ∩ a).Infinite) ∧
      (∀ r, {j | j ∈ allowed r ∧ ∀ i ∈ intervals r j, i ∉ a}.Infinite) := by
  classical
  let Step (n b : ℕ) (v : ℕ × Finset ℕ × ℕ) : Prop :=
    b < v.1 ∧ v.2.1.Nonempty ∧
    (∀ i ∈ v.2.1, b ≤ i ∧ i < v.1) ∧
    (∀ k ≤ n, ∀ i ∈ v.2.1, i ∉ previous k) ∧
    (∀ x ∈ targets, ∃ i ∈ v.2.1, i ∈ x) ∧
    n ≤ v.2.2 ∧ v.2.2 ∈ allowed (schedule n) ∧
    (∀ i ∈ intervals (schedule n) v.2.2,
      b ≤ i ∧ i < v.1 ∧ ∀ z ∈ v.2.1, z < i)
  have localChoice (n b : ℕ) : ∃ v, Step n b v := by
    obtain ⟨s, hs, hlow, hav, hhit⟩ := blocks n b
    let M := max (n + 1) (s.sup id + 1)
    obtain ⟨j, hj, hallowed, hgap⟩ := gaps (schedule n) M
    let B := max (max b (s.sup id)) ((intervals (schedule n) j).sup id) + 1
    refine ⟨(B, s, j), ?_⟩
    dsimp only [Step]
    refine ⟨?_, hs, ?_, hav, hhit, ?_, hallowed, ?_⟩
    · dsimp [B]
      omega
    · intro i hi
      have his : i ≤ s.sup id := Finset.le_sup (f := id) hi
      dsimp [B]
      exact ⟨hlow i hi, by omega⟩
    · dsimp [M] at hj
      omega
    · intro i hi
      have hilow := hgap i hi
      have hiup : i ≤ (intervals (schedule n) j).sup id :=
        Finset.le_sup (f := id) hi
      obtain ⟨z, hz⟩ := hs
      have hzlow := hlow z hz
      have hzup : z ≤ s.sup id := Finset.le_sup (f := id) hz
      refine ⟨?_, ?_, ?_⟩
      · dsimp [M] at hilow
        omega
      · dsimp [B]
        omega
      · intro z hz
        have hzup : z ≤ s.sup id := Finset.le_sup (f := id) hz
        dsimp [M] at hilow
        omega
  let next (n b : ℕ) := Classical.choose (localChoice n b)
  have next_spec (n b : ℕ) : Step n b (next n b) :=
    Classical.choose_spec (localChoice n b)
  let b : ℕ → ℕ := fun n => Nat.rec 0 (fun n v => (next n v).1) n
  let s (n : ℕ) := (next n (b n)).2.1
  let j (n : ℕ) := (next n (b n)).2.2
  have bsucc (n : ℕ) : b (n + 1) = (next n (b n)).1 := rfl
  have spec (n : ℕ) :
      b n < b (n + 1) ∧ (s n).Nonempty ∧
      (∀ i ∈ s n, b n ≤ i ∧ i < b (n + 1)) ∧
      (∀ k ≤ n, ∀ i ∈ s n, i ∉ previous k) ∧
      (∀ x ∈ targets, ∃ i ∈ s n, i ∈ x) ∧
      n ≤ j n ∧ j n ∈ allowed (schedule n) ∧
      (∀ i ∈ intervals (schedule n) (j n),
        b n ≤ i ∧ i < b (n + 1) ∧ ∀ z ∈ s n, z < i) := by
    exact next_spec n (b n)
  have bstrict : StrictMono b := strictMono_nat_of_lt_succ fun n => (spec n).1
  have bn (n : ℕ) : n ≤ b n := bstrict.id_le n
  let a : Set ℕ := {i | ∃ n, i ∈ s n}
  have gapAvoid (n : ℕ) : ∀ i ∈ intervals (schedule n) (j n), i ∉ a := by
    intro i hi ⟨m, hm⟩
    have hs := (spec m).2.2.1 i hm
    have hg := (spec n).2.2.2.2.2.2.2 i hi
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · have hb : b (m + 1) ≤ b n := bstrict.monotone (Nat.succ_le_of_lt hmn)
      omega
    · subst m
      have := hg.2.2 i hm
      omega
    · have hb : b (n + 1) ≤ b m := bstrict.monotone (Nat.succ_le_of_lt hmn)
      omega
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨i, hi⟩ := (spec (N + 1)).2.1
    refine ⟨i, ⟨N + 1, hi⟩, ?_⟩
    have := (spec (N + 1)).2.2.1 i hi
    have := bn (N + 1)
    omega
  · intro k
    apply (Set.finite_Iio (b k)).subset
    intro i hi
    obtain ⟨n, hn⟩ := hi.1
    by_cases hkn : k ≤ n
    · exact False.elim ((spec n).2.2.2.1 k hkn i hn hi.2)
    · have hb := bstrict.monotone (show n + 1 ≤ k by omega)
      have hs := (spec n).2.2.1 i hn
      exact lt_of_lt_of_le hs.2 hb
  · intro x hx
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨i, hi, hix⟩ := (spec (N + 1)).2.2.2.2.1 x hx
    refine ⟨i, ⟨hix, N + 1, hi⟩, ?_⟩
    have := (spec (N + 1)).2.2.1 i hi
    have := bn (N + 1)
    omega
  · intro r
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, heq⟩ := fair r (N + 1)
    refine ⟨j n, ⟨?_, ?_⟩, ?_⟩
    · simpa [heq] using (spec n).2.2.2.2.2.2.1
    · simpa [heq] using gapAvoid n
    · have := (spec n).2.2.2.2.2.1
      omega

/-- The standard pairing function gives a concrete fair schedule. -/
theorem unpairSchedule_fair : FairSchedule (fun n => (Nat.unpair n).1) := by
  intro r N
  exact ⟨Nat.pair r N, Nat.right_le_pair r N, by simp⟩

/-- Version where gaps are supplied as infinite sets of allowed indices.
The lower endpoint condition holds for the manuscript's intervals because
`j ≤ h d j`. The fair schedule is supplied explicitly by `Nat.unpair`. -/
theorem finiteBlocksStage_of_infinite_gaps
    (previous : ℕ → Set ℕ) (targets : Set (Set ℕ))
    (intervals : ℕ → ℕ → Finset ℕ) (allowed : ℕ → Set ℕ)
    (blocks : ∀ n b : ℕ, ∃ s : Finset ℕ,
      s.Nonempty ∧ (∀ i ∈ s, b ≤ i) ∧
      (∀ k ≤ n, ∀ i ∈ s, i ∉ previous k) ∧
      (∀ x ∈ targets, ∃ i ∈ s, i ∈ x))
    (allowed_infinite : ∀ r, (allowed r).Infinite)
    (lower : ∀ r j i, i ∈ intervals r j → j ≤ i) :
    ∃ a : Set ℕ,
      a.Infinite ∧
      (∀ k, (a ∩ previous k).Finite) ∧
      (∀ x ∈ targets, (x ∩ a).Infinite) ∧
      (∀ r, {j | j ∈ allowed r ∧ ∀ i ∈ intervals r j, i ∉ a}.Infinite) := by
  apply finiteBlocksStage previous targets intervals allowed
    (fun n => (Nat.unpair n).1) unpairSchedule_fair blocks
  intro r M
  obtain ⟨j, hj, hMj⟩ := (allowed_infinite r).exists_gt M
  exact ⟨j, hMj.le, hj, fun i hi => hMj.le.trans (lower r j i hi)⟩
end Roitman

/-! ## CaptureStage -/

namespace Roitman

/-- The finite exclusions at step `n` with lower cutoff `b`. -/
def exclusions (previous : ℕ → Set ℕ) (n b : ℕ) : Set ℕ :=
  {i | i < b ∨ ∃ k ≤ n, i ∈ previous k}

/-- The manuscript's single-stage construction.  `noCover` and `escape` are
local consequences of the gap invariant (the latter using alpha = 0).
The output preserves every enumerated old gap requirement. -/
theorem captureStage
    (d : ℕ → ℕ) (G : Set ℕ) (previous : ℕ → Set ℕ)
    (ds : ℕ → ℕ → ℕ) (old : ℕ → Set ℕ)
    (hds : ∀ r n, n ≤ ds r n)
    (noCover : ∀ n b, ¬ K d (G ∩ exclusions previous n b))
    (escape : ∀ n b, ∃ i, i ∉ exclusions previous n b)
    (oldGaps : ∀ r, {j | Disjoint (old r) (interval (ds r) j)}.Infinite) :
    ∃ a : Set ℕ,
      a.Infinite ∧
      (∀ k, (a ∩ previous k).Finite) ∧
      (∀ x, K d x → x ⊆ G → (x ∩ a).Infinite) ∧
      (∀ r, {j | Disjoint (old r ∪ a) (interval (ds r) j)}.Infinite) := by
  classical
  let targets : Set (Set ℕ) := {x | K d x ∧ x ⊆ G}
  let intervals (r j : ℕ) := (interval_finite (ds r) j).toFinset
  let allowed (r : ℕ) := {j | Disjoint (old r) (interval (ds r) j)}
  have blocks : ∀ n b : ℕ, ∃ s : Finset ℕ,
      s.Nonempty ∧ (∀ i ∈ s, b ≤ i) ∧
      (∀ k ≤ n, ∀ i ∈ s, i ∉ previous k) ∧
      (∀ x ∈ targets, ∃ i ∈ s, i ∈ x) := by
    intro n b
    by_cases hG : K d G
    · obtain ⟨m, _, hf, hne, hhit⟩ := finite_hitting hG (noCover n b)
      refine ⟨hf.toFinset, ?_, ?_, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hne
        exact ⟨i, hf.mem_toFinset.mpr hi⟩
      · intro i hi
        have hiE := (hf.mem_toFinset.mp hi).1.2
        exact Nat.le_of_not_gt (fun h => hiE (Or.inl h))
      · intro k hk i hi hip
        have hiE := (hf.mem_toFinset.mp hi).1.2
        exact hiE (Or.inr ⟨k, hk, hip⟩)
      · intro x hx
        obtain ⟨i, hix, his⟩ := hhit x hx.1 hx.2
        exact ⟨i, hf.mem_toFinset.mpr his, hix⟩
    · obtain ⟨i, hi⟩ := escape n b
      refine ⟨{i}, Finset.singleton_nonempty i, ?_, ?_, ?_⟩
      · intro z hz
        have hzi : z = i := Finset.mem_singleton.mp hz
        subst z
        exact Nat.le_of_not_gt (fun h => hi (Or.inl h))
      · intro k hk z hz hzp
        have hzi : z = i := Finset.mem_singleton.mp hz
        subst z
        exact hi (Or.inr ⟨k, hk, hzp⟩)
      · intro x hx
        exact False.elim (hG (K_mono hx.1 hx.2))
  have lower : ∀ r j i, i ∈ intervals r j → j ≤ i := by
    intro r j i hi
    have hi' := (interval_finite (ds r) j).mem_toFinset.mp hi
    exact (le_h (hds r) j).trans hi'.1
  obtain ⟨a, ha, had, hcapture, hpreserve⟩ :=
    finiteBlocksStage_of_infinite_gaps previous targets intervals allowed blocks oldGaps lower
  refine ⟨a, ha, had, ?_, ?_⟩
  · intro x hx hxG
    exact hcapture x ⟨hx, hxG⟩
  · intro r
    apply (hpreserve r).mono
    intro j hj
    apply Set.disjoint_left.mpr
    intro i hi hii
    rcases hi with hio | hia
    · exact Set.disjoint_left.mp hj.1 hio hii
    · exact hj.2 i ((interval_finite (ds r) j).mem_toFinset.mpr hii) hia
end Roitman

/-! ## NoCover -/

namespace Roitman

/-- Adding a finite set does not destroy infinitely many omitted intervals. -/
theorem gaps_finite_union {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n)
    {z B : Set ℕ} (hB : B.Finite)
    (hz : {j | Disjoint z (interval d j)}.Infinite) :
    {j | Disjoint (B ∪ z) (interval d j)}.Infinite := by
  obtain ⟨L, hL⟩ := hB.bddAbove
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, hjbig⟩ := hz.exists_gt (max N L)
  refine ⟨j, ?_, lt_of_le_of_lt (le_max_left _ _) hjbig⟩
  apply Set.disjoint_left.mpr
  intro i hi hii
  rcases hi with hi | hi
  · have hiL := hL hi
    have hjh := le_h hd j
    have hhi := hii.1
    have hLj : L < j := lt_of_le_of_lt (le_max_right _ _) hjbig
    omega
  · exact Set.disjoint_left.mp hj hi hii

/-- The no-cover lemma in the exact finite-head/tail form used at a stage. -/
theorem noCover {d : ℕ → ℕ} (hd : ∀ n, n ≤ d n)
    {G E early late : Set ℕ} (hE : E ⊆ early ∪ late)
    (hfinite : (G ∩ early).Finite)
    (hgaps : {j | Disjoint late (interval d j)}.Infinite) :
    ¬ K d (G ∩ E) := by
  have gaps := gaps_finite_union hd hfinite hgaps
  obtain ⟨j, hj⟩ := gaps.nonempty
  apply not_K_of_missed_interval (j := j)
  apply Set.disjoint_left.mpr
  intro i hi hii
  apply Set.disjoint_left.mp hj _ hii
  rcases hE hi.2 with he | hl
  · exact Or.inl ⟨hi.1, he⟩
  · exact Or.inr hl

end Roitman

/-! ## PrefixNoCover -/

noncomputable section
namespace Roitman
open Bookkeeping

/-- A finite union of members, used in the no-cover argument. -/
def memberUnion (A : I → Set ℕ) (u : Finset I) : Set ℕ :=
  ⋃ η ∈ u, A η

@[simp] theorem mem_memberUnion {A : I → Set ℕ} {u : Finset I} {i : ℕ} :
    i ∈ memberUnion A u ↔ ∃ η ∈ u, i ∈ A η := by
  simp [memberUnion]

/-- The finitely many actual indices appearing in the first `n+1` slots. -/
def prefixIndices (ξ : I) (n : ℕ) : Finset I :=
  (Finset.range (n + 1)).biUnion (fun k => (enumEarlier ξ k).toFinset)

theorem mem_prefixIndices {ξ η : I} {n : ℕ} :
    η ∈ prefixIndices ξ n ↔ ∃ k ≤ n, enumEarlier ξ k = some η := by
  simp [prefixIndices, Option.mem_def]

theorem prefixIndices_lt {ξ η : I} {n : ℕ} (h : η ∈ prefixIndices ξ n) : η < ξ := by
  obtain ⟨k, _, hk⟩ := mem_prefixIndices.mp h
  exact enumEarlier_lt hk

theorem exclusions_subset_prefix (A : I → Set ℕ) (ξ : I) (n b : ℕ) :
    exclusions (earlier A ξ) n b ⊆ Set.Iio b ∪ memberUnion A (prefixIndices ξ n) := by
  intro i hi
  rcases hi with hi | ⟨k, hk, hi⟩
  · exact Or.inl hi
  · right
    cases he : enumEarlier ξ k with
    | none => simp [earlier, he] at hi
    | some η =>
      apply mem_memberUnion.mpr
      exact ⟨η, mem_prefixIndices.mpr ⟨k, hk, he⟩, by simpa [earlier, he] using hi⟩

theorem gapIndices_union {d : I → ℕ → ℕ} {A : I → Set ℕ} {α : I}
    {u : Finset I} {j : ℕ} :
    j ∈ gapIndices d A α u ↔ Disjoint (memberUnion A u) (interval (d α) j) := by
  constructor
  · intro hj
    apply Set.disjoint_left.mpr
    intro i hi hii
    obtain ⟨η, hη, hiη⟩ := mem_memberUnion.mp hi
    exact Set.disjoint_left.mp (hj η hη) hiη hii
  · intro hj η hη
    apply Set.disjoint_left.mpr
    intro i hi hii
    exact Set.disjoint_left.mp hj (mem_memberUnion.mpr ⟨η, hη, hi⟩) hii

theorem traceClass_inter_earlier_finite (d : I → ℕ → ℕ) (A : I → Set ℕ)
    {α η : I} (β : I) (hη : η < α) : (traceClass d A α β ∩ A η).Finite := by
  obtain ⟨k, hk⟩ := enumEarlier_complete hη
  have hf := traceSet_inter_finite (earlier A α) (d β) k
  simpa [traceClass, earlier, hk] using hf

theorem traceClass_inter_memberUnion_finite (d : I → ℕ → ℕ) (A : I → Set ℕ)
    (α β : I) (u : Finset I) (hu : ∀ η ∈ u, η < α) :
    (traceClass d A α β ∩ memberUnion A u).Finite := by
  have hf : (⋃ η ∈ (u : Set I), traceClass d A α β ∩ A η).Finite :=
    u.finite_toSet.biUnion (fun η hη => traceClass_inter_earlier_finite d A β (hu η hη))
  apply hf.subset
  intro i hi
  obtain ⟨η, hη, hiη⟩ := mem_memberUnion.mp hi.2
  exact Set.mem_iUnion.mpr ⟨η, Set.mem_iUnion.mpr ⟨hη, hi.1, hiη⟩⟩

/-- The no-cover assertion used at any stage, derived from the gap invariant. -/
theorem prefix_noCover
    (d : I → ℕ → ℕ) (hd : ∀ α n, n ≤ d α n)
    (A : I → Set ℕ) (ξ α β : I) (hαξ : α ≤ ξ)
    (Hgap : ∀ γ ≤ ξ, ∀ u : Finset I,
      (∀ η ∈ u, γ ≤ η ∧ η < ξ) → (gapIndices d A γ u).Infinite) :
    ∀ n b, ¬ K (d α) (traceClass d A α β ∩ exclusions (earlier A ξ) n b) := by
  classical
  intro n b
  let u := prefixIndices ξ n
  let ue := u.filter (fun η => η < α)
  let ul := u.filter (fun η => α ≤ η)
  have hul : ∀ η ∈ ul, α ≤ η ∧ η < ξ := by
    intro η hη
    obtain ⟨hηu, hαη⟩ := Finset.mem_filter.mp hη
    exact ⟨hαη, prefixIndices_lt hηu⟩
  have hgap : {j | Disjoint (memberUnion A ul) (interval (d α) j)}.Infinite := by
    apply (Hgap α hαξ ul hul).mono
    intro j hj
    exact gapIndices_union.mp hj
  have hearly :
      (traceClass d A α β ∩ (Set.Iio b ∪ memberUnion A ue)).Finite := by
    have hfinite := traceClass_inter_memberUnion_finite d A α β ue
      (fun η hη => (Finset.mem_filter.mp hη).2)
    apply ((Set.finite_Iio b).union hfinite).subset
    intro i hi
    rcases hi.2 with hiB | hiE
    · exact Or.inl hiB
    · exact Or.inr ⟨hi.1, hiE⟩
  apply noCover (hd α) (early := Set.Iio b ∪ memberUnion A ue)
    (late := memberUnion A ul) ?_ hearly hgap
  intro i hi
  rcases exclusions_subset_prefix A ξ n b hi with hi | hi
  · exact Or.inl (Or.inl hi)
  · obtain ⟨η, hη, hiη⟩ := mem_memberUnion.mp hi
    by_cases hηα : η < α
    · exact Or.inl (Or.inr (mem_memberUnion.mpr
        ⟨η, Finset.mem_filter.mpr ⟨hη, hηα⟩, hiη⟩))
    · exact Or.inr (mem_memberUnion.mpr
        ⟨η, Finset.mem_filter.mpr ⟨hη, le_of_not_gt hηα⟩, hiη⟩)

/-- The alpha-zero gap invariant supplies a point outside every finite exclusion. -/
theorem prefix_escape
    (d : I → ℕ → ℕ) (hd : ∀ α n, n ≤ d α n)
    (A : I → Set ℕ) (ξ : I)
    (Hgap : ∀ γ ≤ ξ, ∀ u : Finset I,
      (∀ η ∈ u, γ ≤ η ∧ η < ξ) → (gapIndices d A γ u).Infinite) :
    ∀ n b, ∃ i, i ∉ exclusions (earlier A ξ) n b := by
  intro n b
  have hg := Hgap ⊥ bot_le (prefixIndices ξ n)
    (fun η hη => ⟨bot_le, prefixIndices_lt hη⟩)
  have hgap : {j | Disjoint (memberUnion A (prefixIndices ξ n))
      (interval (d ⊥) j)}.Infinite := by
    apply hg.mono
    intro j hj
    exact gapIndices_union.mp hj
  have hg' := gaps_finite_union (hd ⊥) (Set.finite_Iio b) hgap
  obtain ⟨j, hj⟩ := hg'.nonempty
  obtain ⟨i, hi⟩ := interval_nonempty (hd ⊥) j
  refine ⟨i, ?_⟩
  intro hiE
  exact Set.disjoint_left.mp hj (exclusions_subset_prefix A ξ n b hiE) hi

end Roitman
end

/-! ## Extension -/

noncomputable section
namespace Roitman
open Bookkeeping

abbrev GapRequirement (ξ : I) := Set.Iic ξ × Finset (Set.Iio ξ)

instance (ξ : I) : Nonempty (GapRequirement ξ) := ⟨(⟨ξ, by exact le_refl ξ⟩, ∅)⟩

def reqIndices {ξ : I} (r : GapRequirement ξ) : Finset I := by
  classical
  exact (r.2.filter (fun η => r.1.val ≤ η.val)).image Subtype.val

theorem reqIndices_bounds {ξ : I} (r : GapRequirement ξ) {η : I}
    (h : η ∈ reqIndices r) : r.1.val ≤ η ∧ η < ξ := by
  classical
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
  exact ⟨(Finset.mem_filter.mp he).2, e.property⟩

def unionMembers (A : I → Set ℕ) (u : Finset I) : Set ℕ :=
  {i | ∃ η ∈ u, i ∈ A η}

theorem unionMembers_disjoint {A : I → Set ℕ} {u : Finset I} {z : Set ℕ} :
    Disjoint (unionMembers A u) z ↔ ∀ η ∈ u, Disjoint (A η) z := by
  constructor
  · intro h η hη
    exact Set.disjoint_left.mpr (fun _ hi hiz => Set.disjoint_left.mp h ⟨η, hη, hi⟩ hiz)
  · intro h
    apply Set.disjoint_left.mpr
    rintro i ⟨η, hη, hi⟩ hiz
    exact Set.disjoint_left.mp (h η hη) hi hiz

theorem reqIndices_realize {ξ γ : I} (hγ : γ ≤ ξ) (u : Finset I)
    (hu : ∀ η ∈ u, γ ≤ η ∧ η < ξ) :
    ∃ r : GapRequirement ξ, r.1.val = γ ∧ reqIndices r = u := by
  classical
  refine ⟨(⟨γ, hγ⟩, u.subtype (fun η => η < ξ)), rfl, ?_⟩
  ext η
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_subtype.mp (Finset.mem_filter.mp he).1
  · intro h
    have hb := hu η h
    exact Finset.mem_image.mpr ⟨⟨η, hb.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr h, hb.1⟩, rfl⟩

theorem goodAt_extension (d : I → ℕ → ℕ) (hd : ∀ α n, n ≤ d α n)
    (ξ : I) (A : I → Set ℕ) (hprev : ∀ η, η < ξ → GoodAt d task η A) :
    ∃ a, GoodAt d task ξ (Function.update A ξ a) := by
  classical
  have hg : ∀ γ, γ ≤ ξ → ∀ u : Finset I,
      (∀ η ∈ u, γ ≤ η ∧ η < ξ) → (gapIndices d A γ u).Infinite := by
    intro γ _ u hu
    exact gaps_before hprev γ u hu
  let e : ℕ → GapRequirement ξ := enumerate (GapRequirement ξ)
  have he : Function.Surjective e := enumerate_surjective _
  let ds : ℕ → ℕ → ℕ := fun n => d (e n).1.val
  let old : ℕ → Set ℕ := fun n => unionMembers A (reqIndices (e n))
  have hold : ∀ r, {j | Disjoint (old r) (interval (ds r) j)}.Infinite := by
    intro r
    have hi := hg (e r).1.val (e r).1.property (reqIndices (e r))
      (fun η hη => reqIndices_bounds (e r) hη)
    simpa only [old, ds, unionMembers_disjoint, gapIndices] using hi
  obtain ⟨a, ha, had, hcap, hpres⟩ := captureStage
    (d (task ξ).1) (traceClass d A (task ξ).1 (task ξ).2) (earlier A ξ) ds old
    (fun r n => hd (e r).1.val n)
    (prefix_noCover d hd A ξ (task ξ).1 (task ξ).2 (task_fst_le ξ) hg)
    (prefix_escape d hd A ξ hg) hold
  refine ⟨a, ?_⟩
  refine ⟨by simpa using ha, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨k, hk⟩ := enumEarlier_complete hη
    have hadk := had k
    simpa [earlier, hk, Function.update_of_ne hη.ne] using hadk
  · intro γ hγ u hu
    let v := u.erase ξ
    have hv : ∀ η ∈ v, γ ≤ η ∧ η < ξ := by
      intro η hη
      have hm := Finset.mem_erase.mp hη
      exact ⟨(hu η hm.2).1, lt_of_le_of_ne (hu η hm.2).2 hm.1⟩
    obtain ⟨r, hrγ, hrv⟩ := reqIndices_realize hγ v hv
    obtain ⟨n, hn⟩ := he r
    have hp := hpres n
    apply hp.mono
    intro j hj η hη
    apply Set.disjoint_left.mpr
    intro i hi hii
    have hmem : i ∈ old n ∪ a := by
      by_cases heq : η = ξ
      · subst η
        exact Or.inr (by simpa using hi)
      · apply Or.inl
        have hiv : η ∈ reqIndices (e n) := by
          rw [hn, hrv]
          exact Finset.mem_erase.mpr ⟨heq, hη⟩
        exact ⟨η, hiv, by simpa [Function.update_of_ne heq] using hi⟩
    exact Set.disjoint_left.mp hj hmem (by simpa only [ds, hn, hrγ] using hii)
  · intro x hx hxG
    simp only [Function.update_self]
    apply hcap x hx
    have heq : traceClass d (Function.update A ξ a) (task ξ).1 (task ξ).2 =
        traceClass d A (task ξ).1 (task ξ).2 := by
      apply traceClass_congr
      intro η hη
      exact Function.update_of_ne (lt_of_lt_of_le hη (task_fst_le ξ)).ne _ _
    rwa [heq] at hxG

end Roitman
end

/-! ## Construction -/

noncomputable section
namespace Roitman
open Bookkeeping

/-- A bridge to transfinite recursion. Its extension premise must be discharged
by the finite-stage construction before this yields the construction lemma. -/
theorem construction_of_extension (d : I → ℕ → ℕ)
    (extend : ∀ ξ A, (∀ η, η < ξ → GoodAt d task η A) →
      ∃ a, GoodAt d task ξ (Function.update A ξ a)) :
    ∃ A, ∀ ξ, GoodAt d task ξ A := by
  apply local_recursion (GoodAt d task)
  · exact goodAt_locality d task task_fst_le
  · exact extend

/-- The construction lemma: no domination hypothesis is needed for the
almost-disjoint recursion and its simultaneous capture requirements. -/
theorem exists_good_family (d : I → ℕ → ℕ) (hd : ∀ α n, n ≤ d α n) :
    ∃ A, ∀ ξ, GoodAt d task ξ A :=
  construction_of_extension d (goodAt_extension d hd)

/-- The capture clause at the stage assigned to an arbitrary pair. -/
theorem good_capture {d : I → ℕ → ℕ} {A : I → Set ℕ}
    (hA : ∀ ξ, GoodAt d task ξ A) (α β : I) {x : Set ℕ}
    (hx : K (d α) x) (hsub : x ⊆ traceClass d A α β) :
    (x ∩ A (gamma (α, β))).Infinite := by
  have hc := (hA (gamma (α, β))).2.2.2
  rw [task_gamma] at hc
  exact hc x hx hsub

end Roitman
end

/-! ## Domination -/

namespace Roitman

theorem count_mono_bound (x : Set ℕ) {N M : ℕ} (hNM : N ≤ M) :
    count x N ≤ count x M := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiN, hix⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hiN; omega), hix⟩

theorem infinite_exists_K {x : Set ℕ} (hx : x.Infinite) :
    ∃ d : ℕ → ℕ, (∀ n, n ≤ d n) ∧ K d x := by
  classical
  have hb : ∀ n, ∃ N, n + 1 ≤ count x N := by
    intro n
    obtain ⟨t, htx, htcard⟩ := hx.exists_subset_card_eq (n + 1)
    refine ⟨t.sup id, ?_⟩
    rw [← htcard]
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, htx hi⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  choose d hd using hb
  refine ⟨fun n => max n (d n), fun n => le_max_left _ _, ?_⟩
  intro n
  exact (hd n).trans (count_mono_bound x (le_max_right _ _))

/-- A family cofinal for eventual domination. -/
def EventuallyDominating {ι : Type*} (D : ι → ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ i N, ∀ n, N ≤ n → f n ≤ D i n

/-- A family cofinal for pointwise domination. -/
def PointwiseDominating {ι : Type*} (D : ι → ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ i, ∀ n, f n ≤ D i n

/-- Closing under finite changes, while enforcing the lower bound by the identity. -/
def normalized {ι : Type*} (D : ι → ℕ → ℕ) (p : ι × List ℕ) (n : ℕ) : ℕ :=
  max n (max (D p.1 n) (p.2[n]?.getD 0))

theorem normalized_ge_id {ι : Type*} (D : ι → ℕ → ℕ) (p : ι × List ℕ) (n : ℕ) :
    n ≤ normalized D p n := le_max_left _ _

theorem normalized_pointwise {ι : Type*} {D : ι → ℕ → ℕ} (hD : EventuallyDominating D) :
    PointwiseDominating (normalized D) := by
  intro f
  obtain ⟨i, N, hi⟩ := hD f
  refine ⟨(i, List.ofFn (fun n : Fin N => f n)), ?_⟩
  intro n
  by_cases hn : n < N
  · have hprefix : (List.ofFn (fun k : Fin N => f k))[n]?.getD 0 = f n := by
      simp [hn]
    unfold normalized
    rw [hprefix]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hi n (by omega)).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem pointwise_covers_infinite {ι : Type*} {D : ι → ℕ → ℕ}
    (hD : PointwiseDominating D) {x : Set ℕ} (hx : x.Infinite) : ∃ i, K (D i) x := by
  obtain ⟨f, _, hf⟩ := infinite_exists_K hx
  obtain ⟨i, hi⟩ := hD f
  exact ⟨i, fun n => (hf n).trans (count_mono_bound x (hi n))⟩

theorem pointwise_bounds_trace {ι : Type*} {D : ι → ℕ → ℕ}
    (hD : PointwiseDominating D) {x : Set ℕ} {c : ℕ → Set ℕ}
    (hx : ∀ k, (x ∩ c k).Finite) : ∃ i, x ⊆ traceSet c (D i) := by
  obtain ⟨f, hf⟩ := exists_trace_bound hx
  obtain ⟨i, hi⟩ := hD f
  exact ⟨i, hf.trans (traceSet_mono hi)⟩

end Roitman

/-! ## Maximality -/

noncomputable section
namespace Roitman
open Bookkeeping

/-- The indexed version of an infinite maximal almost disjoint family. -/
def MADFamily (A : I → Set ℕ) : Prop :=
  (∀ i, (A i).Infinite) ∧
  Pairwise (fun i j => (A i ∩ A j).Finite) ∧
  Function.Injective A ∧
  ∀ x : Set ℕ, x.Infinite → ∃ i, (x ∩ A i).Infinite

theorem good_pairwise {d : I → ℕ → ℕ} {A : I → Set ℕ}
    (hA : ∀ ξ, GoodAt d task ξ A) : Pairwise (fun i j => (A i ∩ A j).Finite) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · simpa only [Set.inter_comm] using (hA j).2.1 i h
  · exact (hA i).2.1 j h

theorem good_injective {d : I → ℕ → ℕ} {A : I → Set ℕ}
    (hA : ∀ ξ, GoodAt d task ξ A) : Function.Injective A := by
  intro i j hij
  by_contra hne
  have hfin := good_pairwise hA hne
  change (A i ∩ A j).Finite at hfin
  rw [hij, Set.inter_self] at hfin
  exact (hA j).1 hfin

theorem good_maximal {d : I → ℕ → ℕ} {A : I → Set ℕ}
    (hA : ∀ ξ, GoodAt d task ξ A) (hd : PointwiseDominating d)
    {x : Set ℕ} (hx : x.Infinite) : ∃ i, (x ∩ A i).Infinite := by
  classical
  by_contra hn
  have hfinite : ∀ i, (x ∩ A i).Finite := by
    intro i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨α, hα⟩ := pointwise_covers_infinite hd hx
  have htrace : ∀ k, (x ∩ earlier A α k).Finite := by
    intro k
    cases he : enumEarlier α k with
    | none => simp [earlier, he]
    | some η => simpa [earlier, he] using hfinite η
  obtain ⟨β, hβ⟩ := pointwise_bounds_trace hd htrace
  have hcapture := (hA (gamma (α, β))).2.2.2
  rw [task_gamma] at hcapture
  have hcap : (x ∩ A (gamma (α, β))).Infinite := hcapture x hα hβ
  exact hcap (hfinite _)

theorem good_MAD {d : I → ℕ → ℕ} {A : I → Set ℕ}
    (hA : ∀ ξ, GoodAt d task ξ A) (hd : PointwiseDominating d) : MADFamily A :=
  ⟨fun i => (hA i).1, good_pairwise hA, good_injective hA, fun _ hx => good_maximal hA hd hx⟩

theorem MADFamily_cardinal {A : I → Set ℕ} (hA : MADFamily A) :
    Cardinal.mk (Set.range A) = Cardinal.aleph 1 := by
  rw [Cardinal.mk_range_eq A hA.2.2.1, cardinal_I]

/-- Finite changes add only a countable factor to the index set. -/
def normalizationEquiv : (I × List ℕ) ≃ I := Bookkeeping.normalizedIndexEquiv

/-- A pointwise family indexed again by omega one. -/
def normalizedI (D : I → ℕ → ℕ) (i : I) : ℕ → ℕ :=
  normalized D (normalizationEquiv.symm i)

theorem normalizedI_ge_id (D : I → ℕ → ℕ) (i : I) (n : ℕ) :
    n ≤ normalizedI D i n := normalized_ge_id _ _ _

theorem normalizedI_pointwise {D : I → ℕ → ℕ} (hD : EventuallyDominating D) :
    PointwiseDominating (normalizedI D) := by
  intro f
  obtain ⟨p, hp⟩ := normalized_pointwise hD f
  refine ⟨normalizationEquiv p, ?_⟩
  simpa [normalizedI] using hp

/-- Combining the construction with the two uses of domination. The construction
is an explicit premise here so this module is independent of its recursion proof. -/
theorem eventualDomination_implies_MAD_of_construction
    (construction : ∀ (d : I → ℕ → ℕ), (∀ i n, n ≤ d i n) →
      ∃ A, ∀ ξ, GoodAt d task ξ A)
    {D : I → ℕ → ℕ} (hD : EventuallyDominating D) :
    ∃ A : I → Set ℕ, MADFamily A ∧ Cardinal.mk (Set.range A) = Cardinal.aleph 1 := by
  obtain ⟨A, hA⟩ := construction (normalizedI D) (normalizedI_ge_id D)
  have hmad := good_MAD hA (normalizedI_pointwise hD)
  exact ⟨A, hmad, MADFamily_cardinal hmad⟩

/-- Domination expressed directly for a set of functions. -/
def DominatingSet (F : Set (ℕ → ℕ)) : Prop :=
  ∀ f : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n, N ≤ n → f n ≤ g n

theorem dominatingSet_indexed {F : Set (ℕ → ℕ)}
    (hF : DominatingSet F) (hcard : Cardinal.mk F = Cardinal.aleph 1) :
    ∃ D : I → ℕ → ℕ, EventuallyDominating D := by
  let e : I ≃ F := Classical.choice (Cardinal.eq.mp (cardinal_I.trans hcard.symm))
  refine ⟨fun i => (e i).val, ?_⟩
  intro f
  obtain ⟨g, hgF, N, hg⟩ := hF f
  refine ⟨e.symm ⟨g, hgF⟩, N, ?_⟩
  simpa using hg

theorem dominatingSet_implies_MAD_of_construction
    (construction : ∀ (d : I → ℕ → ℕ), (∀ i n, n ≤ d i n) →
      ∃ A, ∀ ξ, GoodAt d task ξ A)
    {F : Set (ℕ → ℕ)} (hF : DominatingSet F)
    (hcard : Cardinal.mk F = Cardinal.aleph 1) :
    ∃ A : I → Set ℕ, MADFamily A ∧ Cardinal.mk (Set.range A) = Cardinal.aleph 1 := by
  obtain ⟨D, hD⟩ := dominatingSet_indexed hF hcard
  exact eventualDomination_implies_MAD_of_construction construction hD

/-- The usual set-theoretic definition of an infinite MAD family. -/
def IsMAD (F : Set (Set ℕ)) : Prop :=
  F.Infinite ∧ (∀ a ∈ F, a.Infinite) ∧
  F.Pairwise (fun a b => (a ∩ b).Finite) ∧
  ∀ x : Set ℕ, x.Infinite → ∃ a ∈ F, (x ∩ a).Infinite

theorem MADFamily_isMAD {A : I → Set ℕ} (hA : MADFamily A) : IsMAD (Set.range A) := by
  let : Infinite I := Cardinal.aleph0_le_mk_iff.mp (by
    rw [cardinal_I]
    exact Cardinal.aleph0_lt_aleph_one.le)
  refine ⟨Set.infinite_range_of_injective hA.2.2.1, ?_, ?_, ?_⟩
  · rintro a ⟨i, rfl⟩
    exact hA.1 i
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hij
    exact hA.2.1 (fun h => hij (congrArg A h))
  · intro x hx
    obtain ⟨i, hi⟩ := hA.2.2.2 x hx
    exact ⟨A i, ⟨i, rfl⟩, hi⟩

end Roitman
end

/-! ## CardinalBounds -/

noncomputable section
namespace Roitman

/-- A countably indexed almost disjoint sequence is not maximal. -/
theorem countable_AD_has_avoider (A : ℕ → Set ℕ)
    (hinf : ∀ n, (A n).Infinite)
    (had : Pairwise (fun n m => (A n ∩ A m).Finite)) :
    ∃ x : Set ℕ, x.Infinite ∧ ∀ n, (x ∩ A n).Finite := by
  classical
  have hav : ∀ n, ∃ i, n < i ∧ i ∈ A n ∧ ∀ k < n, i ∉ A k := by
    intro n
    let E : Set ℕ := ⋃ k ∈ Set.Iio n, A n ∩ A k
    have hE : E.Finite := by
      apply (Set.finite_Iio n).biUnion
      intro k hk
      exact had (show n ≠ k from ne_of_gt hk)
    obtain ⟨i, hi, hni⟩ := ((hinf n).diff hE).exists_gt n
    refine ⟨i, hni, hi.1, ?_⟩
    intro k hk hik
    exact hi.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hi.1, hik⟩⟩)
  choose f hf using hav
  refine ⟨Set.range f, ?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    exact ⟨f n, ⟨n, rfl⟩, (hf n).1⟩
  · intro k
    apply ((Set.finite_Iic k).image f).subset
    rintro i ⟨⟨n, rfl⟩, hA⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hn
    exact (hf n).2.2 k (by simpa using hn) hA

theorem IsMAD_not_countable {F : Set (Set ℕ)} (hF : IsMAD F) : ¬ F.Countable := by
  intro hc
  let : Countable F := hc.to_subtype
  let : Infinite F := hF.1.to_subtype
  let e : ℕ ≃ F := Classical.choice (Cardinal.eq.mp (by simp))
  let A : ℕ → Set ℕ := fun n => (e n).val
  have hinf : ∀ n, (A n).Infinite := fun n => hF.2.1 _ (e n).property
  have had : Pairwise (fun n m => (A n ∩ A m).Finite) := by
    intro n m hnm
    apply hF.2.2.1 (e n).property (e m).property
    intro h
    exact hnm (e.injective (Subtype.ext h))
  obtain ⟨x, hx, hxA⟩ := countable_AD_has_avoider A hinf had
  obtain ⟨a, haF, hxa⟩ := hF.2.2.2 x hx
  have hfin := hxA (e.symm ⟨a, haF⟩)
  exact hxa (by simpa [A] using hfin)

theorem IsMAD_cardinal_lower_bound {F : Set (Set ℕ)} (hF : IsMAD F) :
    Cardinal.aleph 1 ≤ Cardinal.mk F := by
  by_contra h
  have hc : Cardinal.mk F ≤ Cardinal.aleph0 :=
    Cardinal.lt_aleph_one_iff.mp (lt_of_not_ge h)
  exact IsMAD_not_countable hF (Cardinal.mk_le_aleph0_iff.mp hc)

/-- A direct least-cardinality formulation of the almost disjointness number. -/
def IsAlmostDisjointnessNumber (κ : Cardinal) : Prop :=
  (∃ F : Set (Set ℕ), IsMAD F ∧ Cardinal.mk F = κ) ∧
  ∀ F : Set (Set ℕ), IsMAD F → κ ≤ Cardinal.mk F

theorem aleph_one_isAlmostDisjointnessNumber {A : Roitman.Bookkeeping.I → Set ℕ}
    (hA : MADFamily A) : IsAlmostDisjointnessNumber (Cardinal.aleph 1) :=
  ⟨⟨Set.range A, MADFamily_isMAD hA, MADFamily_cardinal hA⟩,
    fun _ hF => IsMAD_cardinal_lower_bound hF⟩

/-- A direct least-cardinality formulation of the dominating number. -/
def IsDominatingNumber (κ : Cardinal) : Prop :=
  (∃ F : Set (ℕ → ℕ), DominatingSet F ∧ Cardinal.mk F = κ) ∧
  ∀ F : Set (ℕ → ℕ), DominatingSet F → κ ≤ Cardinal.mk F

theorem IsAlmostDisjointnessNumber_unique {κ μ : Cardinal}
    (hκ : IsAlmostDisjointnessNumber κ) (hμ : IsAlmostDisjointnessNumber μ) : κ = μ := by
  obtain ⟨F, hF, hFcard⟩ := hκ.1
  obtain ⟨G, hG, hGcard⟩ := hμ.1
  exact le_antisymm (hGcard ▸ hκ.2 G hG) (hFcard ▸ hμ.2 F hF)

theorem IsDominatingNumber_unique {κ μ : Cardinal}
    (hκ : IsDominatingNumber κ) (hμ : IsDominatingNumber μ) : κ = μ := by
  obtain ⟨F, hF, hFcard⟩ := hκ.1
  obtain ⟨G, hG, hGcard⟩ := hμ.1
  exact le_antisymm (hGcard ▸ hκ.2 G hG) (hFcard ▸ hμ.2 F hF)

theorem d_eq_aleph_one_implies_a_eq_aleph_one_of_construction
    (construction : ∀ (d : Bookkeeping.I → ℕ → ℕ), (∀ i n, n ≤ d i n) →
      ∃ A, ∀ ξ, GoodAt d Bookkeeping.task ξ A)
    (hd : IsDominatingNumber (Cardinal.aleph 1)) :
    IsAlmostDisjointnessNumber (Cardinal.aleph 1) := by
  obtain ⟨F, hF, hcard⟩ := hd.1
  obtain ⟨A, hA, _⟩ := dominatingSet_implies_MAD_of_construction construction hF hcard
  exact aleph_one_isAlmostDisjointnessNumber hA

end Roitman
end

/-! ## Main -/

namespace Roitman
open Bookkeeping

/-- The title theorem, with both cardinal invariants expressed as least
cardinalities (existence of a witness plus the universal lower bound). -/
theorem d_eq_aleph_one_implies_a_eq_aleph_one
    (hd : IsDominatingNumber (Cardinal.aleph 1)) :
    IsAlmostDisjointnessNumber (Cardinal.aleph 1) :=
  d_eq_aleph_one_implies_a_eq_aleph_one_of_construction exists_good_family hd

/-- Main combinatorial conclusion, with the hypothesis and conclusion stated
as actual families of functions and sets, with their actual cardinalities.
The construction is proved, not assumed. -/
theorem dominating_aleph_one_implies_mad_aleph_one
    {D : Set (ℕ → ℕ)} (hD : DominatingSet D)
    (hcard : Cardinal.mk D = Cardinal.aleph 1) :
    ∃ A : Set (Set ℕ), IsMAD A ∧ Cardinal.mk A = Cardinal.aleph 1 := by
  obtain ⟨A, hA, hsize⟩ :=
    dominatingSet_implies_MAD_of_construction exists_good_family hD hcard
  exact ⟨Set.range A, MADFamily_isMAD hA, hsize⟩

theorem indexed_domination_implies_mad
    {D : I → ℕ → ℕ} (hD : EventuallyDominating D) :
    ∃ A : I → Set ℕ, MADFamily A ∧ Cardinal.mk (Set.range A) = Cardinal.aleph 1 :=
  eventualDomination_implies_MAD_of_construction exists_good_family hD

end Roitman

end InfinitaryCombinatorics.Formalizations
