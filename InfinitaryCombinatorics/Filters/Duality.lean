import InfinitaryCombinatorics.PCF.StationaryIdeal
import Mathlib.Order.Filter.Basic

/-! Combinatorial ideals and mathlib filters use the same subsets of the fixed base.
The improper ideal corresponds to the bottom filter. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u

abbrev SetIdeal (X : Type u) := PcfProject.Ideal X

namespace SetIdeal
variable {X Y : Type u} (J : SetIdeal X)

def Positive (s : Set X) : Prop := ¬ J.Small (· ∈ s)

def dual : Filter X where
  sets := {s | J.Eventually (· ∈ s)}
  univ_sets := J.eventually_of_forall (fun _ => trivial)
  sets_of_superset h hst := J.eventually_mono h (fun _ hx => hst hx)
  inter_sets hs ht := J.eventually_and hs ht

def ofFilter (F : Filter X) : SetIdeal X where
  Small s := {x | ¬ s x} ∈ F
  empty_small := by simp
  subset_small hs h := Filter.mem_of_superset hs (fun x hx hy => hx (h x hy))
  union_small hs ht := Filter.mem_of_superset (Filter.inter_mem hs ht)
    (fun _ hx h => h.elim hx.1 hx.2)

@[simp] theorem mem_dual (s : Set X) : s ∈ dual J ↔ J.Small (· ∈ sᶜ) := Iff.rfl

@[simp] theorem ofFilter_dual : ofFilter (dual J) = J := by
  apply PcfProject.Ideal.ext
  intro s
  change J.Small (fun x => ¬¬ s x) ↔ J.Small s
  simp

@[simp] theorem dual_ofFilter (F : Filter X) : dual (ofFilter F) = F := by
  apply Filter.ext
  intro s
  change {x | ¬¬ x ∈ s} ∈ F ↔ s ∈ F
  simp

theorem dual_neBot_iff : (dual J).NeBot ↔ J.IsProper := by
  simp only [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, mem_dual, compl_empty]
  rfl

/-- Read an ideal predicate in mathlib's eventual notation. -/
theorem eventually_dual {p : X → Prop} :
    (∀ᶠ x in dual J, p x) ↔ J.Eventually p := Iff.rfl

theorem positive_iff_meets (s : Set X) :
    Positive J s ↔ ∀ t ∈ dual J, (s ∩ t).Nonempty := by
  constructor
  · intro hs t ht
    by_contra he
    exact hs (J.subset_small ((mem_dual J t).mp ht) (fun x hx hxt => he ⟨x, hx, hxt⟩))
  · intro h hs
    obtain ⟨x, hx, hn⟩ := h sᶜ (by rwa [mem_dual, compl_compl])
    exact hn hx

theorem positive_iff_ultra (s : Set X) : Positive J s ↔
    ∃ U : SetIdeal X, U.IsUltrafilterDual ∧ PcfProject.Ideal.Le J U ∧ s ∈ dual U := by
  constructor
  · intro h
    obtain ⟨U, hu, hle⟩ := PcfProject.exists_ultrafilterDual_ideal_extending
      (J.localize (· ∈ s)) ((J.localize_isProper_iff (· ∈ s)).mpr h)
    refine ⟨U, hu, PcfProject.Ideal.le_trans (J.le_localize (· ∈ s)) hle, hle _ ?_⟩
    exact J.subset_small J.empty_small (fun _ hx => hx.1 hx.2)
  · rintro ⟨U, hu, hle, hs⟩ hj
    exact hu.not_small_and_compl_small (· ∈ s) ⟨hle _ hj, hs⟩

/-- Closure under unions indexed by fewer than κ many sets, including κ singular. -/
def CompleteBelow (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃ι : Type u⦄, #ι < κ → ∀ f : ι → Set X, (∀ i, J.Small (· ∈ f i)) → J.Small (· ∈ ⋃ i, f i)

theorem complete_dual_iff (κ : Cardinal.{u}) : CompleteBelow J κ ↔
    ∀ ⦃ι : Type u⦄, #ι < κ → ∀ f : ι → Set X, (∀ i, f i ∈ dual J) → (⋂ i, f i) ∈ dual J := by
  constructor
  · intro h ι hi f hf
    rw [mem_dual, compl_iInter]
    exact h hi (fun i => (f i)ᶜ) hf
  · intro h ι hi f hf
    have ht := h hi (fun i => (f i)ᶜ) (fun i => by simpa using hf i)
    simpa only [mem_dual, compl_iInter, compl_compl] using ht

theorem positive_fiber {κ : Cardinal.{u}} (h : CompleteBelow J κ)
    {s : Set X} (hs : Positive J s) (c : X → Y) (hc : #Y < κ) :
    ∃ y, Positive J {x | x ∈ s ∧ c x = y} := by
  by_contra hn
  apply hs
  have hf (y : Y) : J.Small (fun x => x ∈ s ∧ c x = y) :=
    Classical.byContradiction (fun he => hn ⟨y, he⟩)
  exact J.subset_small (h hc (fun y => {x | x ∈ s ∧ c x = y}) hf) (fun x hx => mem_iUnion.mpr ⟨c x, hx, rfl⟩)

/-- A diagonal union of small sets is small. -/
def Normal [LinearOrder X] : Prop :=
  ∀ f : X → Set X, (∀ i, J.Small (· ∈ f i)) → J.Small (fun x => ∃ i < x, x ∈ f i)

theorem pressing_down [LinearOrder X] (hn : Normal J)
    {s : Set X} (hs : Positive J s) {f : X → X} (hf : ∀ x ∈ s, f x < x) :
    ∃ i, Positive J {x | x ∈ s ∧ f x = i} := by
  by_contra he
  have h (i : X) : J.Small (fun x => x ∈ s ∧ f x = i) :=
    Classical.byContradiction (fun h' => he ⟨i, h'⟩)
  exact hs (J.subset_small (hn (fun i => {x | x ∈ s ∧ f x = i}) h) (fun x hx => ⟨f x, hf x hx, hx, rfl⟩))

/-- Fubini product on actual ordered pairs. -/
def product (K : SetIdeal Y) : SetIdeal (X × Y) :=
  J.fubini (fun x => K.pushforward (Prod.mk x))

theorem product_small (K : SetIdeal Y) (s : Set (X × Y)) :
    (product J K).Small (· ∈ s) ↔ J.Small (fun x => Positive K {y | (x,y) ∈ s}) := Iff.rfl

theorem product_proper {K : SetIdeal Y} (hj : J.IsProper) (hk : K.IsProper) :
    (product J K).IsProper := by
  intro h
  exact hj (J.subset_small (show J.Small (fun _ => ¬ K.Small (fun _ => True)) from h) (fun _ _ => hk))

theorem product_ultra {K : SetIdeal Y} (hj : J.IsUltrafilterDual) (hk : K.IsUltrafilterDual) :
    (product J K).IsUltrafilterDual :=
  hj.fubini _ (fun x => hk.pushforward (Prod.mk x))

end SetIdeal
end InfinitaryCombinatorics
