import InfinitaryCombinatorics.Forcing.Hechler
import InfinitaryCombinatorics.Forcing.FrechetLinked
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The standard eventually different forcing is σ-Fréchet-linked.
Fix the stem and the number of requirements. A free ultrafilter picks
at most one persistent value per requirement and coordinate. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Stem Filter

namespace EventuallyDifferent

private theorem persistent (D : Ultrafilter ℕ) (f : ℕ → ℕ) :
    ∃ a, ∀ b : ℕ, a ≠ b → ∀ᶠ i in D, f i ≠ b := by
  by_cases h : ∃ a, ∀ᶠ i in D, f i = a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun b ne => ha.mono (fun _ eq => ne_of_eq_of_ne eq ne)⟩
  exact ⟨0,fun b _ => (D.em (fun i => f i = b)).resolve_left (fun e => h ⟨b,e⟩)⟩

private theorem amalgamate {p q r : Poset}
    (eq : stem p = stem r) (qr : q ≤ r)
    (miss : ∀ n, len r ≤ n → ∀ hn : n < len q, ∀ f ∈ req p, f n ≠ digit q n hn) :
    Compatible q p := by
  classical
  let t : Poset := (stem q,req q ∪ req p)
  have tq : t ≤ q := ⟨le_rfl,Finset.subset_union_left,fun _ _ _ => rfl,
    fun _ l h => (h.not_ge l).elim⟩
  have e : len p = len r := congrArg Sigma.fst eq
  refine ⟨t,tq,e.le.trans qr.1,Finset.subset_union_right,?_,
    fun n l => miss n (e.ge.trans l)⟩
  intro n hn hn'
  have same (u v : Prefix) (h : u = v) (a : n < u.1) (b : n < v.1) :
      v.2 ⟨n,b⟩ = u.2 ⟨n,a⟩ := by subst v; rfl
  exact (qr.2.2.1 n (hn.trans_le e.le) hn').trans (same _ _ eq hn _)

theorem linked (s : Prefix) (k : ℕ) :
    FrechetLinked {p : Poset | stem p = s ∧ (req p).card = k} := by
  classical
  intro p hp
  let D := hyperfilter ℕ
  let enum (i : ℕ) : Fin k ≃ (req (p i)) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hp i).2)).symm
  choose g hg using fun j n => persistent D (fun i => (enum i j).val n)
  let r : Poset := (s,Finset.univ.image g)
  refine ⟨r,fun q qr m => ?_⟩
  have ev : ∀ᶠ i in D, ∀ n : Fin (len q), ∀ j : Fin k, len r ≤ n.val →
      (enum i j).val n.val ≠ digit q n.val n.isLt := by
    refine eventually_all.mpr fun n => eventually_all.mpr fun j => ?_
    by_cases h : len r ≤ n.val
    · have ne : g j n.val ≠ digit q n.val n.isLt :=
        qr.2.2.2 _ h _ _ (Finset.mem_image_of_mem g (Finset.mem_univ j))
      exact (hg j n.val _ ne).mono fun _ hi _ => hi
    exact Eventually.of_forall (fun _ l => (h l).elim)
  have tail : ∀ᶠ i in D, m ≤ i := (eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,le,avoid⟩ := (tail.and ev).exists
  refine ⟨i,le,amalgamate (r := r) (hp i).1 qr ?_⟩
  intro n l hn f hf
  obtain ⟨j,hj⟩ := (enum i).surjective ⟨f,hf⟩
  have u := avoid ⟨n,hn⟩ j l
  rw [hj] at u
  exact u

theorem sigmaFrechet : SigmaFrechetLinked Poset := by
  haveI : Nonempty Prefix := ⟨⟨0,Fin.elim0⟩⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat (Prefix × ℕ)
  refine ⟨fun n => {p | stem p = (f n).1 ∧ (req p).card = (f n).2},
    fun n => linked _ _,fun p => ?_⟩
  obtain ⟨n,hn⟩ := sur (stem p,(req p).card)
  exact ⟨n,(congrArg Prod.fst hn).symm,(congrArg Prod.snd hn).symm⟩

end EventuallyDifferent

theorem Hechler.not_sigmaFrechet : ¬ SigmaFrechetLinked Hechler.Poset := by
  intro h
  have hu : Relational.Unbounded EventuallyLE univ := by
    rintro ⟨f,hf⟩
    obtain ⟨k,l⟩ := hf (fun n => f n + 1) (mem_univ _)
    exact Nat.not_succ_le_self _ (l k le_rfl)
  obtain ⟨x,_,miss⟩ := h.unbounded hu Hechler.large.free.partition
  exact top_ne_bot ((Hechler.dominates x).2.symm.trans miss)


end InfinitaryCombinatorics.Forcing
