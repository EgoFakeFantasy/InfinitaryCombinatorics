import InfinitaryCombinatorics.Invariants.Ideal
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! A moving-window basis for the meagre ideal of Cantor space.
At each starting position n the pattern and the right endpoint can change. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal TopologicalSpace
abbrev Real₂ := ℕ → Bool
abbrev Pattern := ℕ → Real₂

def category : SetIdeal Real₂ where
  Small s := IsMeagre {x | s x}
  empty_small := IsMeagre.empty
  subset_small h h' := IsMeagre.mono h' h
  union_small h h' := IsMeagre.union h h'

def Hit (x y : Real₂) (n m : ℕ) : Prop := ∀ i, n ≤ i → i ≤ m → x i = y i

def avoid (p : Pattern) (f : ℕ → ℕ) : Set Real₂ :=
  {x | ∃ N, ∀ n ≥ N, ¬ Hit x (p n) n (f n)}

theorem cylinder_inside {s : Set Real₂} {x : Real₂} (ho : IsOpen s) (hx : x ∈ s) :
    ∃ n, PiNat.cylinder x n ⊆ s := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  exact ⟨n,fun _ hz => hs (fun i hi => (hz i hi).trans (hy i hi))⟩

theorem avoid_small (p : Pattern) (f : ℕ → ℕ) : category.Small (· ∈ avoid p f) := by
  let U (N : ℕ) := {x : Real₂ | ∃ n ≥ N, Hit x (p n) n (f n)}
  have hu (N) : IsOpen (U N) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨n,hn,hx⟩
    refine ⟨PiNat.cylinder x (f n + 1),?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
    exact fun y hy => ⟨n,hn,fun i h h' => (hy i (Nat.lt_succ_of_le h')).trans (hx i h h')⟩
  have hd (N) : Dense (U N) := by
    apply dense_iff_inter_open.mpr
    rintro s hs ⟨x,hx⟩
    obtain ⟨k,hk⟩ := cylinder_inside hs hx
    let n := max k N
    refine ⟨fun i => if i < n then x i else p n i, hk ?_,n,le_max_right _ _,?_⟩
    · exact fun i hi => if_pos (lt_of_lt_of_le hi (le_max_left _ _))
    · exact fun i hi _ => if_neg hi.not_gt
  have hm (N) : IsMeagre (U N)ᶜ := by
    apply IsNowhereDense.isMeagre
    exact (isClosed_isNowhereDense_iff_compl.mpr (by rw [compl_compl]; exact ⟨hu N, hd N⟩)).2
  apply IsMeagre.mono _ (isMeagre_iUnion hm)
  rintro x ⟨N,hN⟩
  exact mem_iUnion.mpr ⟨N,fun ⟨n,hn,h⟩ => hN n hn h⟩

theorem category_admissible : Admissible category := by
  refine ⟨not_isMeagre_of_isOpen isOpen_univ univ_nonempty,fun x => ?_⟩
  apply category.subset_small (avoid_small (fun _ i => !(x i)) id)
  rintro y (rfl : y = x)
  exact ⟨0,fun n _ h => by simpa using h n le_rfl le_rfl⟩

/-- Extend a fixed tail successively for every forbidden set and prefix.
The finite induction preserves the earlier exclusions. -/
private theorem escape (n : ℕ) {ι : Type} (a : ι → Set Real₂)
    (ha : ∀ i, IsNowhereDense (a i)) (s : Finset (ι × (Fin n → Bool))) :
    ∃ y : Real₂, ∃ m ≥ n, ∀ t ∈ s, ∀ x ∈ a t.1,
      (∀ i : Fin n, x i = t.2 i) → ¬ Hit x y n m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false,n,le_rfl,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨y,m,hm,h⟩ := ih
    let z : Real₂ := fun i => if hi : i < n then t.2 ⟨i,hi⟩ else y i
    obtain ⟨ho,hd⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,(ha t.1).closure⟩
    obtain ⟨w,hw,hw'⟩ := hd.inter_open_nonempty (PiNat.cylinder z (m+1))
      (PiNat.isOpen_cylinder _ _ _) ⟨z,PiNat.self_mem_cylinder _ _⟩
    obtain ⟨l,hl⟩ := cylinder_inside ho hw'
    refine ⟨w,max m l,hm.trans (le_max_left _ _),?_⟩
    intro b hb x hx hp hh
    rcases Finset.mem_insert.mp hb with rfl | hb
    · refine hl (show x ∈ PiNat.cylinder w l from ?_) (subset_closure hx)
      intro i hi
      by_cases hi' : i < n
      · rw [hw i (by omega), show z i = _ from dif_pos hi']
        exact hp ⟨i,hi'⟩
      · exact hh i (by omega) (by omega)
    · apply h b hb x hx hp
      intro i hi hi'
      rw [hh i hi (by omega),hw i (by omega)]
      exact dif_neg hi.not_gt

theorem category_basis {s : Set Real₂} (hs : category.Small (· ∈ s)) :
    ∃ p f, s ⊆ avoid p f := by
  classical
  obtain ⟨A,ha,hc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
  letI : Countable A := hc
  obtain ⟨e,he⟩ := Countable.exists_injective_nat A
  have step (n : ℕ) := escape n (fun i : A => i.val) (fun i => ha _ i.property)
    (((Finset.range (n+1)).preimage e he.injOn) ×ˢ Finset.univ)
  choose p f hf h using step
  refine ⟨p,f,fun x hx => ?_⟩
  obtain ⟨a,ha',hx'⟩ := hsub hx
  let i : A := ⟨a,ha'⟩
  exact ⟨e i,fun n hn => h n (i,fun j => x j) (by simp [hn]) x hx' (fun _ => rfl)⟩

end InfinitaryCombinatorics.Invariants.Cichon
