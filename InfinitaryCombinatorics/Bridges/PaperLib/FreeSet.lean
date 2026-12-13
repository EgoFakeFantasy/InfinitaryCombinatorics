/-
Adapted from google-deepmind/formal-papers, PaperLib/SetTheory/Cardinal/PartitionCalculus.lean
Apache-2.0. Selected proofs, changed namespace and adapted to Lean 4.30.
Source pin and modification notes in docs/Partition.md.
-/
import InfinitaryCombinatorics.Principles.Stationary
import InfinitaryCombinatorics.PCF.ClubGuess
import InfinitaryCombinatorics.Bridges.Palomar.Tools
import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole
open Function
open scoped Cardinal

namespace InfinitaryCombinatorics.PaperLib
open Set

section UncountableDeltaSystem

variable {I α : Type*}

/-- **Pointwise-Countable Disjoint Extraction**: if `S : Set I` is uncountable and
`{i ∈ S | a ∈ F i}` is countable for every `a : α`, then there exists an uncountable `J ⊆ S` on
which `F : I → Finset α` is pairwise disjoint. -/
theorem exists_not_countable_pairwise_disjoint {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) (hcnt : ∀ a : α, {i ∈ S | a ∈ F i}.Countable) :
    ∃ J ⊆ S, ¬ J.Countable ∧ J.Pairwise (Disjoint on F) := by
  let P : Set (Set I) := {J : Set I | J ⊆ S ∧ J.Pairwise (Disjoint on F)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro i ⟨s₁, hs₁, hi⟩ j ⟨s₂, hs₂, hj⟩ hij
    rcases hch.total hs₁ hs₂ with hle | hle
    · exact (hc hs₂).2 (hle hi) hj hij
    · exact (hc hs₁).2 hi (hle hj) hij
  obtain ⟨J, hJmax⟩ := zorn_subset P hchain
  obtain ⟨hJS, hJdisj⟩ := hJmax.prop
  refine ⟨J, hJS, fun hJcnt ↦ hS ?_, hJdisj⟩
  have hcov : S ⊆ J ∪ ⋃ j ∈ J, ⋃ a ∈ (F j : Set α), {i ∈ S | a ∈ F i} := by
    intro i hiS
    by_cases hiJ : i ∈ J
    · exact Or.inl hiJ
    · right
      have hnotP : insert i J ∉ P := fun hins ↦
        hiJ (hJmax.le_of_ge hins (subset_insert i J) (mem_insert i J))
      have hnot_pw : ¬ (insert i J).Pairwise (Disjoint on F) :=
        fun hpw ↦ hnotP ⟨insert_subset hiS hJS, hpw⟩
      rw [pairwise_insert] at hnot_pw
      push Not at hnot_pw
      obtain ⟨j, hjJ, -, hndisj⟩ := hnot_pw hJdisj
      obtain ⟨a, ha_i, ha_j⟩ := Finset.not_disjoint_iff.mp fun hd ↦ hndisj hd hd.symm
      exact mem_biUnion hjJ (mem_biUnion ha_j ⟨hiS, ha_i⟩)
  exact (hJcnt.union (hJcnt.biUnion fun j _ ↦
    (F j).finite_toSet.countable.biUnion fun a _ ↦ hcnt a)).mono hcov

private lemma exists_not_countable_pairwise_inter_eq_of_card_le [DecidableEq α] :
    ∀ (n : ℕ) {F : I → Finset α} {S : Set I}, ¬ S.Countable → (∀ i ∈ S, (F i).card ≤ n) →
      ∃ J ⊆ S, ∃ r : Finset α, ¬ J.Countable ∧ (∀ i ∈ J, r ⊆ F i) ∧
        J.Pairwise fun i j ↦ F i ∩ F j = r
  | 0, F, S, hS, hcard => by
    refine ⟨S, Subset.rfl, ∅, hS, fun i _ ↦ Finset.empty_subset (F i), fun i hi _ _ _ ↦ ?_⟩
    dsimp only; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard i hi)), Finset.empty_inter]
  | n + 1, F, S, hS, hcard => by
    by_cases hex : ∃ a : α, ¬ {i ∈ S | a ∈ F i}.Countable
    · obtain ⟨a, ha⟩ := hex
      let S' : Set I := {i ∈ S | a ∈ F i}
      let F' : I → Finset α := fun i ↦ (F i).erase a
      have hcard' : ∀ i ∈ S', (F' i).card ≤ n := by
        rintro i ⟨hiS, hai⟩
        have h1 : (F' i).card + 1 = (F i).card := Finset.card_erase_add_one hai
        have h2 : (F i).card ≤ n + 1 := hcard i hiS
        omega
      obtain ⟨J, hJS', r', hJcnt, hr'F', hJpw⟩ :=
        exists_not_countable_pairwise_inter_eq_of_card_le n ha hcard'
      refine ⟨J, hJS'.trans fun _ h ↦ h.1, insert a r', hJcnt, fun i hiJ ↦ ?_,
        fun i hiJ j hjJ hij ↦ ?_⟩
      · rw [← Finset.insert_erase (hJS' hiJ).2]; exact Finset.insert_subset_insert a (hr'F' i hiJ)
      · dsimp only
        have hpw : F' i ∩ F' j = r' := hJpw hiJ hjJ hij
        rw [← Finset.insert_erase (hJS' hiJ).2, ← Finset.insert_erase (hJS' hjJ).2,
          ← Finset.insert_inter_distrib, hpw]
    · push Not at hex
      obtain ⟨J, hJS, hJcnt, hJdisj⟩ := exists_not_countable_pairwise_disjoint hS hex
      exact ⟨J, hJS, ∅, hJcnt, fun i _ ↦ Finset.empty_subset (F i),
        fun i hiJ j hjJ hij ↦ Finset.disjoint_iff_inter_eq_empty.mp (hJdisj hiJ hjJ hij)⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (uncountable `Finset` form): for
`F : I → Finset α` with `[DecidableEq α]` and uncountable `S : Set I`, there exist uncountable
`J ⊆ S` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `F i ∩ F j = r` for distinct `i, j ∈ J`. -/
theorem exists_not_countable_pairwise_inter_eq [DecidableEq α] {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, ¬ J.Countable ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  have hex : ∃ n : ℕ, ¬ {i ∈ S | (F i).card = n}.Countable := by
    by_contra! hcnt
    have hcov : S ⊆ ⋃ n : ℕ, {i ∈ S | (F i).card = n} :=
      fun i hi ↦ mem_iUnion.mpr ⟨(F i).card, hi, rfl⟩
    exact hS ((countable_iUnion hcnt).mono hcov)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨J, hJSn, r, hJcnt, hr, hJpw⟩ :=
    exists_not_countable_pairwise_inter_eq_of_card_le n hn fun _ h ↦ h.2.le
  exact ⟨J, hJSn.trans fun _ h ↦ h.1, r, hJcnt, hr, hJpw⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`ℵ₁` `Finset` form under `¬ S.Countable`):
for `F : I → Finset α` with `[DecidableEq α]` and uncountable `S : Set I`, there exist `J ⊆ S` with
`#J = ℵ₁` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `F i ∩ F j = r` on distinct pairs. -/
theorem exists_aleph_one_pairwise_inter_eq_of_not_countable [DecidableEq α] {F : I → Finset α}
    {S : Set I} (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  obtain ⟨J₀, hJ₀S, r, hJ₀_not_cnt, hr, hJ₀pw⟩ :=
    exists_not_countable_pairwise_inter_eq (F := F) hS
  have hJ₀_card : ℵ₁ ≤ #J₀ := by
    rwa [Cardinal.aleph_one_le_iff, ← not_le, Cardinal.le_aleph0_iff_set_countable]
  obtain ⟨J, hJJ₀, hJcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hJ₀_card
  exact ⟨J, hJJ₀.trans hJ₀S, r, hJcard, fun i hi ↦ hr i (hJJ₀ hi), hJ₀pw.mono hJJ₀⟩

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`ℵ₁` `Finset` form under `ℵ₁ ≤ #S`). -/
theorem exists_aleph_one_pairwise_inter_eq [DecidableEq α] {F : I → Finset α} {S : Set I}
    (hS : ℵ₁ ≤ #S) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ F i ∩ F j = r := by
  refine exists_aleph_one_pairwise_inter_eq_of_not_countable (F := F) ?_
  rwa [← Cardinal.le_aleph0_iff_set_countable, not_le, ← Cardinal.aleph_one_le_iff]

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`DecidableEq`-free form under
`¬ S.Countable`): for `F : I → Finset α` and uncountable `S : Set I`, there exist `J ⊆ S` with
`#J = ℵ₁` and `r : Finset α` with `∀ i ∈ J, r ⊆ F i` and `(F i : Set α) ∩ (F j : Set α) = r` for
distinct `i, j ∈ J`. -/
theorem exists_aleph_one_pairwise_coe_inter_eq_of_not_countable {F : I → Finset α} {S : Set I}
    (hS : ¬ S.Countable) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ (F i : Set α) ∩ (F j : Set α) = (r : Set α) := by
  classical
  obtain ⟨J, hJS, r, hJcard, hr, hJpw⟩ :=
    exists_aleph_one_pairwise_inter_eq_of_not_countable (F := F) hS
  refine ⟨J, hJS, r, hJcard, hr, fun i hi j hj hij ↦ ?_⟩
  dsimp only; rw [← Finset.coe_inter, hJpw hi hj hij]

/-- **Shanin–Erdős–Rado Uncountable `Δ`-System Lemma** (`DecidableEq`-free form under `ℵ₁ ≤ #S`). -/
theorem exists_aleph_one_pairwise_coe_inter_eq {F : I → Finset α} {S : Set I} (hS : ℵ₁ ≤ #S) :
    ∃ J ⊆ S, ∃ r : Finset α, #J = ℵ₁ ∧ (∀ i ∈ J, r ⊆ F i) ∧
      J.Pairwise fun i j ↦ (F i : Set α) ∩ (F j : Set α) = (r : Set α) := by
  refine exists_aleph_one_pairwise_coe_inter_eq_of_not_countable (F := F) ?_
  rwa [← Cardinal.le_aleph0_iff_set_countable, not_le, ← Cardinal.aleph_one_le_iff]
end UncountableDeltaSystem

section MonochromaticAndFreeSets

variable {X α : Type*}
/-- Given a unary set mapping `h : X → Set X`, a subset `H : Set X` is *pairwise `h`-free* if
`y ∉ h x` for all distinct `x, y ∈ H`. -/
def IsPairwiseFreeFor (h : X → Set X) (H : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x

theorem isPairwiseFreeFor_def (h : X → Set X) (H : Set X) :
    IsPairwiseFreeFor h H = ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x := by rfl

@[simp, grind =] theorem isPairwiseFreeFor_iff {h : X → Set X} {H : Set X} :
    IsPairwiseFreeFor h H ↔ ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → x ≠ y → y ∉ h x := by rfl

/-- Given a unary set mapping `h : X → Set X`, a subset `H : Set X` is *`h`-free* if `y ∉ h x` for
all `x, y ∈ H`. -/
def IsFreeFor (h : X → Set X) (H : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x

theorem isFreeFor_def (h : X → Set X) (H : Set X) :
    IsFreeFor h H = ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x := by rfl

@[simp, grind =] theorem isFreeFor_iff {h : X → Set X} {H : Set X} :
    IsFreeFor h H ↔ ∀ ⦃x : X⦄, x ∈ H → ∀ ⦃y : X⦄, y ∈ H → y ∉ h x := by rfl

/-- Every `h`-free subset is pairwise `h`-free. -/
theorem IsFreeFor.isPairwiseFreeFor {h : X → Set X} {H : Set X} (hH : IsFreeFor h H) :
    IsPairwiseFreeFor h H := by exact fun _ hx _ hy _ ↦ hH hx hy

/-- A pairwise `h`-free subset satisfying `∀ x ∈ H, x ∉ h x` is `h`-free. -/
theorem IsPairwiseFreeFor.isFreeFor {h : X → Set X} {H : Set X} (hH : IsPairwiseFreeFor h H)
    (hirr : ∀ ⦃x : X⦄, x ∈ H → x ∉ h x) : IsFreeFor h H := by
  classical
  exact fun x hx y hy ↦ if hxy : x = y then hxy ▸ hirr hx else hH hx hy hxy

/-- `H` is `h`-free if and only if `H` is pairwise `h`-free and `∀ x ∈ H, x ∉ h x`. -/
theorem isFreeFor_iff_isPairwiseFreeFor_and {h : X → Set X} {H : Set X} :
    IsFreeFor h H ↔ IsPairwiseFreeFor h H ∧ ∀ x ∈ H, x ∉ h x := by
  exact ⟨fun hH ↦ ⟨hH.isPairwiseFreeFor, fun _ hx ↦ hH hx hx⟩, fun ⟨hH, hirr⟩ ↦ hH.isFreeFor hirr⟩

/-- Under `∀ x ∈ H, x ∉ h x`, `Set.IsFreeFor h H` and `Set.IsPairwiseFreeFor h H` coincide. -/
theorem isFreeFor_iff_isPairwiseFreeFor {h : X → Set X} {H : Set X} (hh : ∀ x ∈ H, x ∉ h x) :
    IsFreeFor h H ↔ IsPairwiseFreeFor h H :=
  ⟨IsFreeFor.isPairwiseFreeFor, fun hH ↦ hH.isFreeFor hh⟩
end MonochromaticAndFreeSets

end InfinitaryCombinatorics.PaperLib
namespace InfinitaryCombinatorics.PaperLib
open Set

section HajnalSetMapping

open Cardinal Order Ordinal

universe u

private lemma card_Iic_lt_of_isRegularCardinalOrder {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (a : α) : #(Iic a) < #α := by
  rw [← Iio_union_right]
  refine (mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hreg.aleph0_le (mk_Iio_lt a ord_cardinalMk) ?_)
  rw [mk_singleton]; exact one_lt_aleph0.trans_le hreg.aleph0_le

private lemma exists_notMem_unaryForbidden {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {h : α → Set α}
    (hhcard : ∀ x : α, #(h x) < #α) (x : α) (recVal : Iio x → α) :
    ∃ z : α, z ∉ ⋃ y : Iio x, Iic (recVal y) ∪ h (recVal y) := by
  have hlt : #(⋃ y : Iio x, Iic (recVal y) ∪ h (recVal y)) < #α := by
    rw [card_iUnion_lt_iff_forall_of_isRegular hreg (mk_Iio_lt x ord_cardinalMk)]
    exact fun y ↦ (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le
      (card_Iic_lt_of_isRegularCardinalOrder hreg (recVal y)) (hhcard (recVal y)))
  by_contra! hall
  rw [eq_univ_of_forall hall, mk_univ] at hlt; exact lt_irrefl _ hlt

private noncomputable def unaryForwardFreeSeq {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (h : α → Set α)
    (hhcard : ∀ x : α, #(h x) < #α) : α → α :=
  WellFoundedLT.fix fun x recVal ↦
    (exists_notMem_unaryForbidden hreg hhcard x fun y ↦ recVal y.1 y.2).choose

private lemma unaryForwardFreeSeq_notMem {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) (h : α → Set α)
    (hhcard : ∀ x : α, #(h x) < #α) (x : α) :
    unaryForwardFreeSeq hreg h hhcard x ∉
      ⋃ y : Iio x,
        Iic (unaryForwardFreeSeq hreg h hhcard y.1) ∪
          h (unaryForwardFreeSeq hreg h hhcard y.1) := by
  unfold unaryForwardFreeSeq; rw [WellFoundedLT.fix_eq]
  exact (exists_notMem_unaryForbidden hreg hhcard x _).choose_spec

private lemma exists_strictMono_forward_free_unary {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {h : α → Set α}
    (hhcard : ∀ x : α, #(h x) < #α) :
    ∃ g : α → α, StrictMono g ∧ ∀ ⦃x y : α⦄, x < y → g y ∉ h (g x) := by
  let g := unaryForwardFreeSeq hreg h hhcard
  refine ⟨g, fun x y hxy ↦ ?_, fun x y hxy hmem ↦
    unaryForwardFreeSeq_notMem hreg h hhcard y (mem_iUnion.mpr ⟨⟨x, hxy⟩, Or.inr hmem⟩)⟩
  by_contra! hle
  exact unaryForwardFreeSeq_notMem hreg h hhcard y (mem_iUnion.mpr ⟨⟨x, hxy⟩, Or.inl hle⟩)

private lemma isCofinal_of_card_le {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) {S : Set α} (hS : #α ≤ #S) :
    IsCofinal S := by
  by_contra hncof
  unfold IsCofinal at hncof; push Not at hncof; obtain ⟨b, hb⟩ := hncof
  exact not_lt_of_ge (hS.trans (mk_le_mk_of_subset fun x hx ↦ (hb x hx).le))
    (card_Iic_lt_of_isRegularCardinalOrder hreg b)

private lemma exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat {α : Type u} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (hreg : (#α).IsRegular) :
    ∀ (m : ℕ) {h : α → Set α}, (∀ x : α, h x ⊆ Iio x) →
      (∀ x : α, #(h x) ≤ (m : Cardinal.{u})) → ∃ Y : Set α, #Y = #α ∧ IsPairwiseFreeFor h Y
  | 0, h, _, hcard => by
    refine ⟨univ, mk_univ, fun x _ y _ _ hmem ↦ ?_⟩
    have hzero : #(h x) = 0 := nonpos_iff_eq_zero.mp (by simpa using hcard x)
    exact (mk_eq_zero_iff.mp hzero).elim ⟨y, hmem⟩
  | m + 1, h, hsub, hcard => by
    let h_dual : α → Set α := fun a ↦ {x : α | a ∈ h x}
    by_cases hsmall : ∀ a : α, #(h_dual a) < #α
    · obtain ⟨g, hstrict, hfwd⟩ := exists_strictMono_forward_free_unary hreg hsmall
      refine ⟨range g, mk_range_eq g hstrict.injective, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hmem
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact not_lt_of_ge (hstrict hlt).le (hsub (g x) hmem)
      · exact hne rfl
      · exact hfwd hgt hmem
    · push Not at hsmall
      obtain ⟨a, ha⟩ := hsmall
      let e : α ≃o h_dual a := Order.enum (h_dual a) (isCofinal_of_card_le hreg ha)
      let h' : α → Set α := fun x ↦ {y : α | (e y).1 ∈ h (e x).1}
      have ha_notMem : a ∉ h_dual a := fun haa ↦ lt_irrefl a (hsub a haa)
      have hcard' : ∀ x : α, #(h' x) ≤ (m : Cardinal.{u}) := fun x ↦ by
        let φ : Option (h' x) → h (e x).1 :=
          fun o ↦ o.elim ⟨a, (e x).2⟩ fun y ↦ ⟨(e y.1).1, y.2⟩
        have hφ_inj : Injective φ := by
          rintro (_ | y₁) (_ | y₂) heq
          · rfl
          · have hmem : (e y₂.1).1 ∈ h_dual a := (e y₂.1).2
            rw [← Subtype.mk.inj heq] at hmem; exact False.elim (ha_notMem hmem)
          · have hmem : (e y₁.1).1 ∈ h_dual a := (e y₁.1).2
            rw [Subtype.mk.inj heq] at hmem; exact False.elim (ha_notMem hmem)
          · exact congrArg some (Subtype.ext (e.injective (Subtype.ext (Subtype.mk.inj heq))))
        have hle : #(h' x) + 1 ≤ ((m + 1 : ℕ) : Cardinal.{u}) :=
          mk_option (α := h' x) ▸ (mk_le_of_injective hφ_inj).trans (hcard (e x).1)
        obtain ⟨k, hkx⟩ := lt_aleph0.mp ((le_self_add.trans hle).trans_lt natCast_lt_aleph0)
        rw [hkx] at hle ⊢
        have hkm : ((k + 1 : ℕ) : Cardinal.{u}) ≤ ((m + 1 : ℕ) : Cardinal.{u}) := by
          simpa [Nat.cast_add] using hle
        exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hkm))
      obtain ⟨Y₀, hY₀card, hY₀free⟩ := exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat hreg m
        (fun x y hy ↦ e.lt_iff_lt.mp (hsub (e x).1 hy)) hcard'
      let emb : α → α := fun x ↦ (e x).1
      refine ⟨emb '' Y₀, (mk_image_eq fun _ _ hxy ↦ e.injective (Subtype.ext hxy)).trans hY₀card,
        ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmem
      exact hY₀free hx hy (fun hxy ↦ hne (congrArg emb hxy)) hmem

private lemma isStationary_cof_Iio_eq {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hθlt : θ < #α) :
    Stationary {x : α | Order.cof (Iio x) = θ} := fun C hC ↦ by
  haveI : Nonempty α := mk_ne_zero_iff.mp (hθ.pos.trans hθlt).ne'
  letI := WellFoundedLT.toOrderBot α
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  obtain ⟨e⟩ : Nonempty (θ.ord.ToType ↪o α) :=
    Palomar.Tools.exists_ordToType_embedding_of_card_ge hθlt.le
  let g (i : θ.ord.ToType) := (Order.enum C hC.isCofinal (e i)).val
  have hg : StrictMono g := fun _ _ hij => (Order.enum C hC.isCofinal).strictMono (e.strictMono hij)
  have hb : BddAbove (range g) := by
    by_contra h
    have co : IsCofinal (range g) := fun x => by
      obtain ⟨y,hy,hxy⟩ := not_bddAbove_iff.mp h x
      exact ⟨y,hy,hxy.le⟩
    exact hθlt.not_ge ((cof_eq_cardinalMk (α := α)).ge.trans
      ((Order.cof_le co).trans (mk_range_le.trans_eq (mk_ord_toType _))))
  haveI := PCF.point_nonempty hθ
  have hr := range_nonempty g
  exact ⟨_,(PCF.sup_cofinality hθ hg hb).2,hC.isLUB_mem
    (range_subset_iff.mpr fun i => (Order.enum C hC.isCofinal (e i)).property) hr (isLUB_csSup hr hb)⟩

/-- **Lázár–Hajnal Unary Set Mapping Theorem (Pairwise-Free Form)**: if `κ` is regular, `μ < κ`,
`#E = κ`, and `#(h u) < μ` for every `u ∈ E`, then there exists `H ⊆ E` with `#H = κ` and
`Set.IsPairwiseFreeFor h H`. -/
theorem exists_isPairwiseFreeFor_of_isRegular {X : Type u} {E : Set X} {μ κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) (hE : #E = κ) {h : X → Set X}
    (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = κ ∧ IsPairwiseFreeFor h H := by
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt E
  have hregE : (#E).IsRegular := hE.symm ▸ hκ
  have : IsRegularCardinalOrder E := ⟨by rw [← hord, ← hregE.cof_ord, hord, cof_type]⟩
  let hE_map : E → Set E := fun u ↦ {v : E | v.1 ∈ h u.1}
  have hhE_card : ∀ u : E, #(hE_map u) < μ := fun u ↦
    (mk_le_of_injective (f := fun v : hE_map u ↦ (⟨v.1.1, v.2⟩ : h u.1))
      fun _ _ hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))).trans_lt (hhcard u.2)
  let c : E → μ.ord.ToType := fun u ↦ ToType.mk ⟨(#(hE_map u)).ord, ord_lt_ord.mpr (hhE_card u)⟩
  have hc_lt : #(μ.ord.ToType) < (#E).ord.cof := by
    rw [hregE.cof_ord, hE, mk_toType, card_ord]; exact hμκ
  obtain ⟨o₀, hfiber⟩ := infinite_pigeonhole c (hE.symm ▸ hκ.aleph0_le) hc_lt
  let ν : Cardinal.{u} := (ToType.toOrd o₀).1.card
  have hνμ : ν < μ := lt_ord.mp (ToType.toOrd o₀).2
  let e : E ≃o (c ⁻¹' {o₀}) := Order.enum (c ⁻¹' {o₀}) (isCofinal_of_card_le hregE hfiber.symm.le)
  let hS₀_map : E → Set E := fun x ↦ {y : E | (e y).1 ∈ hE_map (e x).1}
  have hhS₀_card : ∀ x : E, #(hS₀_map x) ≤ ν := fun x ↦ by
    have hinj : Injective (fun y : hS₀_map x ↦ (⟨(e y.1).1, y.2⟩ : hE_map (e x).1)) :=
      fun _ _ hab ↦ Subtype.ext (e.injective (Subtype.ext (Subtype.mk.inj hab)))
    have hord_eq : (#(hE_map (e x).1)).ord = (ToType.toOrd o₀).1 :=
      congrArg Subtype.val (ToType.mk.symm_apply_eq.mpr ((e x).2 : c (e x).1 = o₀).symm).symm
    have hcard_eq : #(hE_map (e x).1) = ν := by rw [← card_ord #(hE_map (e x).1), hord_eq]
    exact (mk_le_of_injective hinj).trans hcard_eq.le
  have hμltE : μ < #E := hE.symm ▸ hμκ
  obtain ⟨g, hstrict, hfwd⟩ :=
    exists_strictMono_forward_free_unary hregE fun x ↦ (hhS₀_card x).trans_lt (hνμ.trans hμltE)
  let h' : E → Set E := fun x ↦ {y : E | y < x ∧ g y ∈ hS₀_map (g x)}
  have hsub : ∀ x : E, h' x ⊆ Iio x := fun _ _ hy ↦ hy.1
  have hcard' : ∀ x : E, #(h' x) ≤ ν := fun x ↦
    (mk_le_of_injective (f := fun y : h' x ↦ (⟨g y.1, y.2.2⟩ : hS₀_map (g x)))
      fun _ _ hab ↦ Subtype.ext (hstrict.injective (congrArg Subtype.val hab))).trans
      (hhS₀_card (g x))
  have hY_exists : ∃ Y : Set E, #Y = #E ∧ IsPairwiseFreeFor h' Y := by
    rcases lt_or_ge ν ℵ₀ with hfin | hinf
    · obtain ⟨m, hm⟩ := lt_aleph0.mp hfin
      exact exists_isPairwiseFreeFor_of_subset_Iio_of_le_nat hregE m hsub fun x ↦ hm ▸ hcard' x
    · let θ := Order.succ ν
      have hθ : θ.IsRegular := isRegular_succ hinf
      have hθlt : θ < #E := (Order.succ_le_of_lt hνμ).trans_lt hμltE
      let S : Set E := {x : E | Order.cof (Iio x) = θ}
      have hS : Stationary S := isStationary_cof_Iio_eq hθ hθlt
      choose b_reg hb_reg using (fun x : E ↦ if hx : x ∈ S then by
          have hc : #(h' x) < Order.cof (Iio x) :=
            (show Order.cof (Iio x) = θ from hx) ▸ Order.lt_succ_iff.mpr (hcard' x)
          have hncof : ¬ IsCofinal {y : Iio x | y.1 ∈ h' x} := fun hcof ↦
            not_lt_of_ge ((Order.cof_le hcof).trans (mk_le_of_injective
              (f := fun z : {y : Iio x | y.1 ∈ h' x} ↦ (⟨z.1.1, z.2⟩ : h' x))
              fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))) hc
          unfold IsCofinal at hncof; push Not at hncof; obtain ⟨⟨b, hbx⟩, hb⟩ := hncof
          exact ⟨b, fun _ ↦ ⟨hbx, fun z hz ↦ le_of_not_gt fun hbz ↦
            not_le_of_gt (hb ⟨z, hsub x hz⟩ hz) hbz.le⟩⟩
        else ⟨x, fun hcontra ↦ False.elim (hx hcontra)⟩ :
          ∀ x : E, ∃ b : E, x ∈ S → b < x ∧ h' x ⊆ Iic b)
      obtain ⟨a, ha⟩ := Stationary.press_down (f := b_reg)
        (cof_eq_cardinalMk (α := E) ▸ (hθ.aleph0_le.trans_lt hθlt).ne')
        (fun x => by rw [cof_eq_cardinalMk]; exact card_Iic_lt_of_isRegularCardinalOrder hregE x) hS
        fun x hx ↦ (hb_reg x hx).1
      have : Nonempty E := mk_ne_zero_iff.mp hregE.pos.ne'
      have : NoMaxOrder E :=
        (noTopOrder_iff_noMaxOrder E).mp ((Order.one_lt_cof_iff (α := E)).mp
          (cof_eq_cardinalMk (α := E) ▸ one_lt_aleph0.trans_le hregE.aleph0_le))
      let Y : Set E := (S ∩ b_reg ⁻¹' {a}) ∩ Ioi a
      have hYcof : IsCofinal Y := fun x ↦ by
        obtain ⟨b, hb⟩ := exists_gt (max a x)
        obtain ⟨d, hds, hbd⟩ := ha _ (⟨fun t ht ⟨u, hu⟩ _ z hz ↦ le_trans (ht hu) (hz.1 hu),
          fun z ↦ ⟨max b z, le_max_left b z, le_max_right b z⟩⟩ : IsClub (Ici b))
        exact ⟨d, ⟨hds, (le_max_left a x).trans_lt (hb.trans_le hbd)⟩,
          (le_max_right a x).trans (hb.le.trans hbd)⟩
      refine ⟨Y, le_antisymm (mk_set_le Y) (cof_eq_cardinalMk (α := E) ▸ Order.cof_le hYcof),
        fun x hx y hy hne hmem ↦ ?_⟩
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact not_lt_of_ge hxy.le (hsub x hmem)
      · exact hne rfl
      · exact not_lt_of_ge (((hb_reg x hx.1.1).2 hmem).trans_eq hx.1.2) hy.2
  obtain ⟨Y, hYcard, hYfree⟩ := hY_exists
  let f_emb : E → X := fun x ↦ (e (g x)).1.1
  have hf_inj : Injective f_emb :=
    fun _ _ hab ↦ hstrict.injective (e.injective (Subtype.ext (Subtype.ext hab)))
  refine ⟨f_emb '' Y, fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ (e (g x)).1.2,
    (mk_image_eq hf_inj).trans (hYcard.trans hE), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmem
  have hxy : x ≠ y := fun h ↦ hne (congrArg f_emb h)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hfwd hlt hmem
  · exact hxy rfl
  · exact hYfree hx hy hxy ⟨hgt, hmem⟩

/-- **Lázár–Hajnal Unary Set Mapping Theorem (Full-Free Form)**: if `κ` is regular, `μ < κ`,
`#E = κ`, `∀ u ∈ E, u ∉ h u`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with `#H = κ`
and `Set.IsFreeFor h H`. -/
theorem exists_isFreeFor_of_isRegular {X : Type u} {E : Set X} {μ κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) (hE : #E = κ) {h : X → Set X}
    (hh : ∀ ⦃u : X⦄, u ∈ E → u ∉ h u) (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = κ ∧ IsFreeFor h H := by
  obtain ⟨H, hHE, hHcard, hHpw⟩ := exists_isPairwiseFreeFor_of_isRegular hκ hμκ hE hhcard
  exact ⟨H, hHE, hHcard, hHpw.isFreeFor fun _ hu ↦ hh (hHE hu)⟩

/-- **Lázár–Hajnal Successor Cardinal Corollary (Pairwise-Free Form)**: if `ℵ₀ ≤ μ`,
`Order.succ μ ≤ #E`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with `#H = Order.succ μ`
and `Set.IsPairwiseFreeFor h H`. -/
theorem exists_isPairwiseFreeFor_succ {X : Type u} {E : Set X} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hE : Order.succ μ ≤ #E) {h : X → Set X}
    (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = Order.succ μ ∧ IsPairwiseFreeFor h H := by
  obtain ⟨E₀, hE₀E, hE₀card⟩ := le_mk_iff_exists_subset.mp hE
  obtain ⟨H, hHE₀, hHcard, hHfree⟩ := exists_isPairwiseFreeFor_of_isRegular
    (isRegular_succ hμ) (Order.lt_succ μ) hE₀card fun _ hu ↦ hhcard (hE₀E hu)
  exact ⟨H, hHE₀.trans hE₀E, hHcard, hHfree⟩

/-- **Lázár–Hajnal Successor Cardinal Corollary (Full-Free Form)**: if `ℵ₀ ≤ μ`,
`Order.succ μ ≤ #E`, `∀ u ∈ E, u ∉ h u`, and `∀ u ∈ E, #(h u) < μ`, then there exists `H ⊆ E` with
`#H = Order.succ μ` and `Set.IsFreeFor h H`. -/
theorem exists_isFreeFor_succ {X : Type u} {E : Set X} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hE : Order.succ μ ≤ #E) {h : X → Set X}
    (hh : ∀ ⦃u : X⦄, u ∈ E → u ∉ h u) (hhcard : ∀ ⦃u : X⦄, u ∈ E → #(h u) < μ) :
    ∃ H ⊆ E, #H = Order.succ μ ∧ IsFreeFor h H := by
  obtain ⟨H, hHE, hHcard, hHpw⟩ := exists_isPairwiseFreeFor_succ hμ hE hhcard
  exact ⟨H, hHE, hHcard, hHpw.isFreeFor fun _ hu ↦ hh (hHE hu)⟩

end HajnalSetMapping

end InfinitaryCombinatorics.PaperLib
