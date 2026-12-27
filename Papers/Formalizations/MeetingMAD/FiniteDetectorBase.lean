import Formalizations.MeetingMAD.PositiveDiagonal
import InfinitaryCombinatorics.Invariants.SplittingCore

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics
open InfinitaryCombinatorics.Atlas

/-- Literal disjoint first-exit cells of a countable read table. -/
def firstCell (u : ℕ → Set ℕ) (i : ℕ) : Set ℕ :=
  u i \ ⋃ j < i, u j

def cellsUnion (u : ℕ → Set ℕ) (S : Set ℕ) : Set ℕ :=
  ⋃ i ∈ S, firstCell u i

theorem firstCell_subset (u : ℕ → Set ℕ) (i : ℕ) : firstCell u i ⊆ u i :=
  Set.sdiff_subset

theorem firstCell_unique {u : ℕ → Set ℕ} {i j x : ℕ}
    (hi : x ∈ firstCell u i) (hj : x ∈ firstCell u j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 (Set.mem_iUnion₂.mpr ⟨i,h,hi.1⟩)).elim
  · exact h
  · exact (hi.2 (Set.mem_iUnion₂.mpr ⟨j,h,hj.1⟩)).elim

noncomputable def firstIndex (u : ℕ → Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, x ∈ u i then Nat.find h else 0

theorem firstIndex_spec {u : ℕ → Set ℕ} {j x : ℕ} (h : x ∈ u j) :
    firstIndex u x ≤ j ∧ x ∈ firstCell u (firstIndex u x) := by
  classical
  let hx : ∃ i, x ∈ u i := ⟨j,h⟩
  rw [firstIndex,dite_eq_left hx]
  refine ⟨Nat.find_min' hx h,⟨Nat.find_spec hx,?_⟩⟩
  intro h'
  obtain ⟨k,hk,hmem⟩ := Set.mem_iUnion₂.mp h'
  exact Nat.find_min hx hk hmem

/-- The actual opposite-set interface of the full branch. The tables
must read the specified members, and every splitter output supplies
one true selected opposite (possibly enlarged by its terminal actor). -/
structure DetectorTables (F Spl : Set (Set ℕ)) : Prop where
  splitting : R0.Splitting Spl
  baseHit : ∀ X : Set ℕ, X.Infinite → ∃ W ∈ F, (X ∩ W).Infinite
  table : ∀ a : ℕ → Set ℕ, (∀ i, a i ∈ F) →
    ∃ u : ℕ → Set ℕ, (∀ i, u i ∈ F) ∧ Set.range a ⊆ Set.range u ∧
      ∀ S ∈ Spl, ∃ W ∈ F, cellsUnion u S ⊆ W ∨ (cellsUnion u S)ᶜ ⊆ W

/-- Countably many eventually finite-valued maps have a simultaneous
eventually constant restriction. This is a pure diagonal theorem, not
an assumption about an ultrafilter. -/
theorem countable_stabilize (f : ℕ → ℕ → ℕ) (cap : ℕ → ℕ)
    (hcap : ∀ i, ∃ N, ∀ n ≥ N, f i n ≤ cap i) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ a : ℕ → ℕ, (∀ i, a i ≤ cap i) ∧
      ∀ i, ∀ n ≥ i, f i (p n) = a i := by
  classical
  let State := {X : Set ℕ // X.Infinite}
  have step (i : ℕ) (X : State) :
      ∃ Y : State, Y.val ⊆ X.val ∧ ∃ a ≤ cap i, ∀ n ∈ Y.val, f i n = a := by
    obtain ⟨N,hN⟩ := hcap i
    let T := X.val \ (↑(Finset.range N) : Set ℕ)
    have hT : T.Infinite := X.property.diff (Finset.range N).finite_toSet
    letI : Infinite ↥T := Set.infinite_coe_iff.mpr hT
    let g (n : T) : Fin (cap i + 1) :=
      ⟨f i n.val,Nat.lt_succ_iff.mpr (hN _ (by
        have h := n.property.2
        change n.val ∉ Finset.range N at h
        rw [Finset.mem_range] at h
        omega))⟩
    obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber g
    let B : Set T := g ⁻¹' {a}
    have hB : B.Infinite := Set.infinite_coe_iff.mp ha
    let Y : Set ℕ := Subtype.val '' B
    refine ⟨⟨Y,hB.image Subtype.val_injective.injOn⟩,?_,a.val,Nat.lt_succ_iff.mp a.isLt,?_⟩
    · rintro _ ⟨n,hn,rfl⟩
      exact n.property.1
    · rintro _ ⟨n,hn,rfl⟩
      exact congrArg Fin.val (show g n = a from hn)
  choose next hnext a ha hconst using step
  let X : ℕ → State := Nat.rec ⟨Set.univ,Set.infinite_univ⟩ (fun i X => next i X)
  have hanti : Antitone (fun i => (X i).val) := antitone_nat_of_succ_le (fun i => hnext i (X i))
  choose pick hpick hpickgt using (fun i k => exists_nat_gt_of_infinite (X (i+1)).property k)
  let p : ℕ → ℕ := Nat.rec (pick 0 0) (fun i n => pick (i+1) n)
  have hp (i : ℕ) : p i ∈ (X (i+1)).val := by cases i <;> exact hpick _ _
  have hstrict : StrictMono p := strictMono_nat_of_lt_succ (fun i => hpickgt _ _)
  refine ⟨p,hstrict,fun i => a i (X i),fun i => ha i (X i),?_⟩
  intro i n hn
  exact hconst i (X i) (p n) (hanti (by omega : i+1 ≤ n+1) (hp n))

/-- Left-homogeneity for a coloring whose range is finite for each fixed
least vertex. The rest of the range is allowed to depend on that vertex. -/
theorem left_homogeneous (r : ℕ) (c : Finset ℕ → ℕ)
    (bound : ℕ → ℕ)
    (hbound : ∀ x e, e.card = r → (∀ y ∈ e, x < y) → c (insert x e) ≤ bound x) :
    ∃ p : ℕ → ℕ, ∃ hp : StrictMono p, ∃ d : ℕ → ℕ,
      ∀ i (e : Finset ℕ), e.card = r → (∀ j ∈ e, i < j) →
      c (insert (p i) (e.map ⟨p,hp.injective⟩)) = d i := by
  classical
  let State := {X : Set ℕ // X.Infinite}
  have step (X : State) :
      ∃ x ∈ X.val, ∃ Y : State, Y.val ⊆ X.val ∧ (∀ y ∈ Y.val, x < y) ∧
        ∃ d, ∀ e : Finset ℕ, e.card = r → (↑e : Set ℕ) ⊆ Y.val → c (insert x e) = d := by
    obtain ⟨x,hx⟩ := X.property.nonempty
    let T := X.val \ (↑(Finset.range (x+1)) : Set ℕ)
    have hT : T.Infinite := X.property.diff (Finset.range (x+1)).finite_toSet
    let g (e : Finset ℕ) : Fin (bound x+1) :=
      ⟨min (c (insert x e)) (bound x),Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
    obtain ⟨Y,hYT,hY,a,ha⟩ := infinite_ramsey hT r g
    have hYgt : ∀ y ∈ Y, x < y := by
      intro y hy
      have h := (hYT hy).2
      change y ∉ Finset.range (x+1) at h
      rw [Finset.mem_range] at h
      omega
    refine ⟨x,hx,⟨Y,hY⟩,fun y hy => (hYT hy).1,hYgt,a.val,?_⟩
    intro e he heY
    have hle := hbound x e he (fun y hy => hYgt y (heY hy))
    have h := congrArg Fin.val (ha e he heY)
    change min (c (insert x e)) (bound x) = a.val at h
    rwa [min_eq_left hle] at h
  choose x hx next hsub hgt d hd using step
  let chain : ℕ → State := Nat.rec ⟨Set.univ,Set.infinite_univ⟩ (fun _ X => next X)
  let p (i : ℕ) := x (chain i)
  have hanti : Antitone (fun i => (chain i).val) := antitone_nat_of_succ_le (fun i => hsub (chain i))
  have hlt {i j : ℕ} (h : i < j) : p i < p j :=
    hgt (chain i) _ (hanti (Nat.succ_le_of_lt h) (hx (chain j)))
  have hp : StrictMono p := fun _ _ h => hlt h
  refine ⟨p,hp,fun i => d (chain i),fun i e he htail => ?_⟩
  apply hd (chain i)
  · simp [he]
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact hanti (Nat.succ_le_of_lt (htail j hj)) (hx (chain j))

end Formalizations.MeetingMAD