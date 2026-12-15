import InfinitaryCombinatorics.MAD.NoPEnvelope
import InfinitaryCombinatorics.MAD.Silver
import InfinitaryCombinatorics.MAD.TightObstruction
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Analytic positive sets with prescribed small projection

A strengthened support invariant for the CH construction in BGHR,
Proposition 51. The ultrafilter is external to the analytic ideal. Do
not assume its dual is itself analytic: Silver's theorem is applied
only to a continuous transform of the given analytic ideal.
-/

namespace InfinitaryCombinatorics.SetIdeal

open Set MeasureTheory
variable {I U : SetIdeal ℕ} {A : Set (Set ℕ)} {y : Set ℕ}

/-- A countable list of small sets can be avoided modulo finite by
a positive set, by assigning each point to its first owner. -/
theorem WeakPIdeal.escape_countable (h : WeakPIdeal I) (hi : Admissible I)
    (e : ℕ → Set ℕ) (he : ∀ i, I.Small (· ∈ e i)) :
    ∃ y, Positive I y ∧ ∀ i, (y ∩ e i).Finite := by
  classical
  let r (k : ℕ) := if p : ∃ i, k ∈ e i then Nat.find p else k
  have hr (n) : I.Small (· ∈ {k | r k = n}) := by
    refine I.subset_small (I.union_small (he n) (hi.2 n)) ?_
    intro k hk
    change r k = n at hk
    unfold r at hk
    split at hk
    · rename_i p
      exact .inl (hk ▸ Nat.find_spec p)
    exact .inr hk
  obtain ⟨y,hp,f⟩ := h r hr
  refine ⟨y,hp,fun i => ((finite_Iic i).biUnion fun j _ => f j).subset ?_⟩
  rintro k ⟨ky,ke⟩
  have p : ∃ n, k ∈ e n := ⟨i,ke⟩
  have l : r k ≤ i := by rw [show r k = Nat.find p from dif_pos p]; exact Nat.find_min' p ke
  exact mem_iUnion₂.mpr ⟨r k,l,ky,rfl⟩

private def phase (x : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => if x n then !(phase x n) else phase x n

private theorem phase_cont (n : ℕ) : Continuous (fun x => phase x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let g (p : Bool × Bool) := if p.1 then !p.2 else p.2
    exact (show Continuous g from continuous_of_discreteTopology).comp
      ((continuous_apply n).prodMk ih)

open scoped Classical

private noncomputable def readBits (t : Set ℕ) (i : ℕ) : Bool := decide (i ∈ t)

def alternatingRows (y : Set ℕ) (r : ℕ → ℕ) (t : Set ℕ) : Set ℕ :=
  {k ∈ y | phase (readBits t) (r k) = true}

theorem analytic_alternatingRows (ha : AnalyticSet (codes I)) (y : Set ℕ) (r : ℕ → ℕ) :
    AnalyticSet {x : ℕ → Bool | I.Small (· ∈ alternatingRows y r {i | x i = true})} := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  letI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  letI : PolishSpace (ℕ → Bool) := by constructor
  let F := fun (x : ℕ → Bool) k => if k ∈ y then phase x (r k) else false
  have c : Continuous F := by
    apply continuous_pi
    intro k
    by_cases hy : k ∈ y
    · simpa only [F,if_pos hy] using phase_cont (r k)
    · simp only [F,if_neg hy]
      exact continuous_const
  have e (x : ℕ → Bool) : readBits {j | x j = true} = x := by
    funext i
    simp [readBits]
  have eq : {x : ℕ → Bool | I.Small (· ∈ alternatingRows y r {i | x i = true})} =
      F ⁻¹' codes I := by
    ext x
    change I.Small (· ∈ alternatingRows y r {i | x i = true}) ↔ I.Small (fun k => F x k = true)
    have same : (fun k => k ∈ alternatingRows y r {i | x i = true}) = fun k => F x k = true := by
      funext k
      change (k ∈ y ∧ phase (readBits {i | x i = true}) (r k) = true) = (F x k = true)
      rw [e]
      by_cases h : k ∈ y <;> simp [F,h]
    rw [same]
  rw [eq]
  exact ha.preimage c

/-- Deleting one point interchanges the two phases after that point. -/
private theorem phase_flip {t : Set ℕ} {m n : ℕ} (hm : m ∈ t) (h : m < n) :
    phase (readBits (t \ {m})) n =
      !(phase (readBits t) n) := by
  have early (k : ℕ) (l : k ≤ m) :
      phase (readBits (t \ {m})) k = phase (readBits t) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [phase,phase,ih (Nat.le_of_succ_le l)]
      simp [readBits,ne_of_lt (show k < m from l)]
  change m + 1 ≤ n at h
  induction n, h using Nat.le_induction with
  | base =>
    rw [phase,phase,early m le_rfl]
    simp [readBits,hm]
  | succ n l ih =>
    have ne : n ≠ m := (show m < n from l).ne'
    rw [phase,phase,ih]
    by_cases hn : n ∈ t <;> simp [readBits,hn,ne]

/-- One can impose a fixed dual-small projection without sacrificing
positivity, including when one fibre is already positive. -/
theorem analytic_small_image (ha : AnalyticSet (codes I)) (hy : Positive I y)
    (hu : U.IsUltrafilterDual) (free : Admissible U) (r : ℕ → ℕ) :
    ∃ z ⊆ y, Positive I z ∧ U.Small (· ∈ r '' z) := by
  classical
  by_contra bad
  have transfer (z : Set ℕ) (sub : z ⊆ y) (small : U.Small (· ∈ r '' z)) : I.Small (· ∈ z) := by
    by_contra p
    exact bad ⟨z,sub,p,small⟩
  let E := {t : Set ℕ | I.Small (· ∈ alternatingRows y r t)}
  obtain ⟨t,_,ht,hom⟩ := silver (E := E) (analytic_alternatingRows ha y r)
    (infinite_univ (α := ℕ))
  obtain ⟨m,hm⟩ := ht.nonempty
  let t' := t \ {m}
  let a := alternatingRows y r t
  let b := alternatingRows y r t'
  have equiv : I.Small (· ∈ a) ↔ I.Small (· ∈ b) := by
    rcases hom with p|p
    · exact iff_of_true (p _ Subset.rfl ht) (p t' diff_subset (ht.diff (finite_singleton _)))
    exact iff_of_false (p _ Subset.rfl ht) (p t' diff_subset (ht.diff (finite_singleton _)))
  have both : I.Small (· ∈ a) ∧ I.Small (· ∈ b) := by
    rcases hu.small_or_compl_small (fun i => phase (readBits t) i = true) with l|l
    · have h := transfer a (fun _ h => h.1) (U.subset_small l (by
        rintro _ ⟨_,h,rfl⟩
        exact h.2))
      exact ⟨h,equiv.mp h⟩
    have h := transfer b (fun _ h => h.1)
      (U.subset_small (U.union_small l (free.finite_small (finite_Iic m))) (by
        rintro _ ⟨k,h,rfl⟩
        rcases le_or_gt (r k) m with p|p
        · exact .inr p
        left
        intro q
        have hf : phase (readBits (t \ {m})) (r k) = true := h.2
        rw [phase_flip hm p,show phase (readBits t) (r k) = true from q] at hf
        contradiction))
    exact ⟨equiv.mpr h,h⟩
  have cut := transfer (y ∩ r ⁻¹' Iic m) inter_subset_left
    (U.subset_small (free.finite_small (finite_Iic m)) (by
      rintro _ ⟨k,h,rfl⟩
      exact h.2))
  refine hy (I.subset_small (I.union_small cut (I.union_small both.1 both.2)) ?_)
  intro k hk
  rcases le_or_gt (r k) m with p|p
  · exact .inl ⟨hk,p⟩
  right
  cases e : phase (readBits t) (r k) with
  | true => exact .inl ⟨hk,e⟩
  | false => exact .inr ⟨hk,(phase_flip hm p).trans (by rw [e]; rfl)⟩

theorem WeakPIdeal.escape_with_support (h : WeakPIdeal I) (hi : Admissible I)
    (ha : AnalyticSet (codes I)) (hu : U.IsUltrafilterDual) (free : Admissible U)
    (r : ℕ → ℕ) (hc : A.Countable) (ne : A.Nonempty) (small : ∀ a ∈ A, I.Small (· ∈ a)) :
    ∃ z : Set ℕ, Positive I z ∧ U.Small (· ∈ r '' z) ∧ ∀ a ∈ A, (z ∩ a).Finite := by
  obtain ⟨e,he⟩ := hc.exists_eq_range ne
  obtain ⟨y,hy,orth⟩ := h.escape_countable hi e
    (fun i => small _ (by rw [he]; exact mem_range_self i))
  obtain ⟨z,l,hz,s⟩ := analytic_small_image ha hy hu free r
  refine ⟨z,hz,s,fun a m => ?_⟩
  rw [he] at m
  obtain ⟨i,rfl⟩ := m
  exact (orth i).subset fun _ p => ⟨l p.1,p.2⟩

end InfinitaryCombinatorics.SetIdeal
