import InfinitaryCombinatorics.Forcing.MadMathiasEDTrees
import InfinitaryCombinatorics.MAD.Analytic
import InfinitaryCombinatorics.Filters.Borel
import InfinitaryCombinatorics.Invariants.Category

/-!
# Positive trees on the base of an ideal

Chodounský–Guzmán–Hrušák, Proposition 21, arXiv:1501.02400.
The successors here are individual natural numbers, not finite blocks.
A closed core of an analytic parametrization lets us freeze one
coordinate of a Baire witness at each move.
-/

namespace InfinitaryCombinatorics.SetIdeal

open Set MeasureTheory TopologicalSpace Forcing.MadMiller

variable {J : SetIdeal ℕ}

/-- The dual filter is ⁺-Ramsey in the ordinary, one-point sense. -/
def PositiveTrees (J : SetIdeal ℕ) : Prop :=
  ∀ T : Set (List ℕ), [] ∈ T → (∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T) →
    (∀ s ∈ T, J.Positive {i | i :: s ∈ T}) →
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ T) ∧ J.Positive (range x)

theorem FinRamsey.positiveTrees (h : J.FinRamsey) : J.PositiveTrees :=
  fun _ h₀ hc hb => h.base h₀ hc hb

namespace CodingTree

variable {K : Set (ℕ → ℕ)} {f : (ℕ → ℕ) → ℕ → Bool}

/-- If coordinate i occurs among the supports in V, retain a nonempty
open piece on which it still occurs and the next parameter entry is fixed. -/
theorem freeze (hf : Continuous f) (V : Set K) (n i : ℕ) :
    ∃ W : Set K, W ⊆ V ∧ (IsOpen V → IsOpen W) ∧
      (∀ z ∈ W, f z i = true) ∧ (∀ z ∈ W, ∀ t ∈ W, z.val n = t.val n) ∧
      ((∃ z ∈ V, f z i = true) → W.Nonempty) := by
  by_cases ex : ∃ z ∈ V, f z i = true
  · obtain ⟨u,hu,e⟩ := ex
    have o : IsOpen {z : K | f z i = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        ((continuous_apply i).comp (hf.comp continuous_subtype_val))
    have a : IsOpen {z : K | z.val n = u.val n} :=
      (isOpen_discrete ({u.val n} : Set ℕ)).preimage
        (show Continuous (fun z : K => z.val n) from
          (continuous_apply n).comp continuous_subtype_val)
    exact ⟨V ∩ {z : K | f z i = true} ∩ {z : K | z.val n = u.val n},
      fun _ h => h.1.1,fun v => (v.inter o).inter a,fun _ h => h.1.2,
      fun _ h _ h' => Eq.trans h.2 (Eq.symm h'.2),fun _ => ⟨u,⟨hu,e⟩,rfl⟩⟩
  exact ⟨∅,empty_subset _,fun _ => isOpen_empty,fun _ h => h.elim,
    fun _ h => h.elim,fun e => (ex e).elim⟩

/-- Any nonempty closed core with positive total support on every
nonempty relatively open part contains a code of a positive set. -/
theorem exists_positive_code (h : J.PositiveTrees) (hf : Continuous f)
    (closed : IsClosed K) (nk : K.Nonempty)
    (support : ∀ V : Set K, IsOpen V → V.Nonempty →
      J.Positive (⋃ z ∈ V, {i | f z i = true})) :
    ∃ y ∈ K, J.Positive {i | f y i = true} := by
  classical
  choose W sub op mem fixed hit using fun (V : Set K) n i => freeze hf V n i
  let U : List ℕ → Set K := List.rec (motive := fun _ => Set K)
    univ (fun i s V => W V s.length i)
  have hu (s : List ℕ) : IsOpen (U s) := by
    induction s with
    | nil => exact isOpen_univ
    | cons i t ih => exact op _ t.length i ih
  have mono {s t : List ℕ} (st : s <:+ t) : U t ⊆ U s := by
    obtain ⟨a,rfl⟩ := st
    induction a with
    | nil => exact Subset.rfl
    | cons i a ih => exact (sub _ (a ++ s).length i).trans ih
  let T := {s : List ℕ | (U s).Nonempty}
  have root : [] ∈ T := by
    obtain ⟨z,hz⟩ := nk
    exact ⟨⟨z,hz⟩,mem_univ _⟩
  have down : ∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T := by
    rintro s t ⟨z,hz⟩ st
    exact ⟨z,mono st hz⟩
  have pos (s) (hs : s ∈ T) : J.Positive {i | i :: s ∈ T} := by
    intro small
    apply support (U s) (hu s) hs
    refine J.subset_small small ?_
    intro i m
    obtain ⟨z,hz,eq⟩ := mem_iUnion₂.mp m
    exact hit (U s) s.length i ⟨z,hz,eq⟩
  obtain ⟨x,hx,big⟩ := h T root down pos
  choose z hz using (show ∀ n, (U (path x n)).Nonempty from hx)
  let y (n : ℕ) := (z (n+1)).val n
  have same (i k : ℕ) (l : i < k) : (z k).val i = y i := by
    have eq := fixed (U (path x i)) (path x i).length (x i)
      _ (mono (path_mono x (show i+1 ≤ k from l)) (hz k)) _ (hz (i+1))
    rwa [path_length] at eq
  have core (D : Set (ℕ → ℕ)) (cl : IsClosed D) (n : ℕ)
      (tail : ∀ k ≥ n, (z k).val ∈ D) : y ∈ D := by
    by_contra neg
    obtain ⟨_,⟨v,m,rfl⟩,hy,sub'⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
        (show y ∈ Dᶜ from neg) cl.isOpen_compl
    exact sub' (show (z (max m n)).val ∈ PiNat.cylinder v m from
      fun i hi => (same i _ (hi.trans_le (le_max_left _ _))).trans (hy i hi))
      (tail _ (le_max_right _ _))
  refine ⟨y,core K closed 0 (fun k _ => (z k).property),fun small => big ?_⟩
  apply J.subset_small small
  rintro _ ⟨i,rfl⟩
  apply core {w | f w (x i) = true}
    (isClosed_eq ((continuous_apply (x i)).comp hf) continuous_const) (i+1)
  exact fun k hki => mem (U (path x i)) (path x i).length (x i) _
    (mono (path_mono x hki) (hz k))

end CodingTree

end InfinitaryCombinatorics.SetIdeal
