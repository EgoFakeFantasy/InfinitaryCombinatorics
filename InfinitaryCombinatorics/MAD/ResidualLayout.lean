import InfinitaryCombinatorics.MAD.NearDensityZero
import InfinitaryCombinatorics.MAD.Bookkeeping
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Rows with room to spare

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, §5.2, the B-AD
invariant before Lemma 71. The layout is the interval partition of
widths 1,2,3,... used by BlockDensity. Countability is a hypothesis
on the extension steps, not on the eventual family.
-/

namespace InfinitaryCombinatorics.MADTheory.Residual
open Set BlockDensity
noncomputable section

variable {A : Set (Set ℕ)} {a c : Set ℕ}

def rest (a : Set ℕ) (i : ℕ) := keep (row i) aᶜ

theorem mem_rest {x i : ℕ} {a : Set ℕ} : x ∈ rest a i ↔ x ∈ row i ∧ x ∉ a := by
  simp only [rest,mem_keep,Set.mem_compl_iff]

theorem row_exists (x : ℕ) : ∃ i, x ∈ row i := by
  let i := Nat.findGreatest (fun j => cut j ≤ x) x
  refine ⟨i,Finset.mem_Ico.mpr ⟨Nat.findGreatest_spec (P := fun j => cut j ≤ x)
    (Nat.zero_le x) (show cut 0 ≤ x from Nat.zero_le x),?_⟩⟩
  by_contra! e
  exact Nat.not_succ_le_self i (Nat.le_findGreatest (P := fun j => cut j ≤ x)
    ((cut_inc.id_le _).trans e) e)

theorem row_unique {i j x} (h : x ∈ row i) (e : x ∈ row j) : i = j :=
  BlockSeq.unique row_grid h e

structure Room (a : Set ℕ) : Prop where
  width : ∀ d : ℕ, {i | (rest a i).card ≤ d}.Finite
  skip : ∀ N : ℕ, ∃ i ≥ N, Disjoint (row i : Set ℕ) a

def Stable (A : Set (Set ℕ)) := ∀ a, InIdeal A a → Room a

theorem Room.subset (h : Room c) (m : a ⊆ c) : Room a := by
  constructor
  · intro d
    refine (h.width d).subset fun i p => le_trans (Finset.card_le_card ?_) p
    intro x hx
    obtain ⟨u,v⟩ := mem_rest.mp hx
    exact mem_rest.mpr ⟨u,mt (fun k => m k) v⟩
  intro N
  obtain ⟨i,l,k⟩ := h.skip N
  exact ⟨i,l,k.mono_right m⟩

theorem room_finite (f : a.Finite) : Room a := by
  obtain ⟨N,b⟩ := f.bddAbove
  have dis (i : ℕ) (l : N < i) : Disjoint (row i : Set ℕ) a := by
    refine disjoint_left.mpr fun x m p => ?_
    exact l.not_ge ((cut_inc.id_le i).trans ((Finset.mem_Ico.mp m).1.trans (b p)))
  constructor
  · intro d
    apply (finite_le_nat (max d N)).subset
    intro i m
    change i ≤ max d N
    by_contra! hi
    have e : rest a i = row i := by
      ext x
      exact mem_rest.trans ⟨And.left,fun hx =>
        ⟨hx,disjoint_left.mp (dis i (max_lt_iff.mp hi).2) hx⟩⟩
    have l : (rest a i).card ≤ d := m
    rw [e,row_card] at l
    exact (max_lt_iff.mp hi).1.not_ge ((Nat.le_succ _).trans l)
  exact fun k => ⟨max k (N+1),le_max_left _ _,dis _ (Nat.lt_of_succ_le (le_max_right _ _))⟩

theorem stable_empty : Stable ∅ := by
  rintro a ⟨F,_,s,m⟩
  rw [Set.subset_empty_iff.mp s] at m
  exact room_finite (by simpa [AlmostSubset] using m)

theorem peel {t : Set ℕ} (h : InIdeal (insert a A) t) : InIdeal A (t \ a) := by
  obtain ⟨F,f,s,m⟩ := h
  refine ⟨F \ {a},f.diff,fun b z => (s z.1).resolve_left z.2,?_⟩
  apply (show (t \ ⋃ b ∈ F, b).Finite from m).subset
  rintro x ⟨⟨k,u⟩,v⟩
  refine ⟨k,fun hx => ?_⟩
  obtain ⟨b,l,q⟩ := mem_iUnion₂.mp hx
  exact v (mem_iUnion₂.mpr ⟨b,⟨l,fun e => u ((show b = a from e) ▸ q)⟩,q⟩)

theorem Stable.block_failure (h : Stable A) : ¬ BlockSS A := by
  have p : SetIdeal.FinPositive (generatedIdeal A) (range fun i => (row i : Set ℕ)) := by
    refine ⟨forall_mem_range.mpr (fun i => ⟨Finset.finite_toSet _,BlockSeq.live row_grid i⟩),?_⟩
    intro c hc
    obtain ⟨i,_,e⟩ := (h _ hc).skip 0
    exact ⟨_,mem_range_self i,e⟩
  intro test
  obtain ⟨c,hc,hit⟩ := test _ row_grid p
  refine hit (((h c hc).width 0).subset ?_)
  intro i u
  have e : rest c i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x m =>
    (mem_rest.mp m).2 (u (mem_rest.mp m).1)
  change (rest c i).card ≤ 0
  rw [e,Finset.card_empty]

end
end InfinitaryCombinatorics.MADTheory.Residual
