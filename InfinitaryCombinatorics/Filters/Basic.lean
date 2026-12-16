import InfinitaryCombinatorics.Filters.Extension
import Mathlib.Order.Filter.Basic

/-! Combinatorial ideals and mathlib filters use the same subsets of the fixed base.
The improper ideal corresponds to the bottom filter. -/
namespace InfinitaryCombinatorics
open Set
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

/-- A positive set occurs frequently in the dual filter. -/
theorem frequently_dual {p : X → Prop} :
    (∃ᶠ x in dual J, p x) ↔ Positive J {x | p x} := by
  change (¬ J.Small (fun x => ¬¬ p x)) ↔ ¬ J.Small p
  simp

end SetIdeal
end InfinitaryCombinatorics
