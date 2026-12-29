import InfinitaryCombinatorics.MAD.SupportGapCode
import InfinitaryCombinatorics.MAD.Spectrum

/-!
# Cantor copies avoiding a small set of infinite supports

Write the bits of an input on an infinite set of coordinates, placing
zeros elsewhere. An almost disjoint family of coordinate sets gives
copies with finite pairwise intersections. Each forbidden point with
infinite support can exclude at most one of the copies.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal

/-- A copy supported on prescribed coordinates, with an exact formula
for the support of every image. -/
theorem cantor_copy_on {p : ℕ → ℕ} (inj : Function.Injective p) :
    ∃ d : (ℕ → Bool) → ℕ → Bool, Continuous d ∧ Function.Injective d ∧
      (∀ x, {n | d x n = true} = p '' {n | x n = true}) ∧
      ∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes := by
  let z (_ : ℕ) := false
  let d (x : ℕ → Bool) := Function.extend p x z
  have read (x : ℕ → Bool) (n) : d x (p n) = x n := inj.extend_apply _ _ _
  have off (x : ℕ → Bool) (i : ℕ) (h : i ∉ range p) : d x i = false :=
    Function.extend_apply' (f := p) x z i h
  have supp (x : ℕ → Bool) : {n | d x n = true} = p '' {n | x n = true} := by
    ext i
    constructor
    · intro hi
      by_cases m : i ∈ range p
      · obtain ⟨n,rfl⟩ := m
        exact ⟨n,(read x n).symm.trans hi,rfl⟩
      exact (Bool.false_ne_true ((off x i m).symm.trans hi)).elim
    rintro ⟨n,hn,rfl⟩
    exact (read x n).trans hn
  refine ⟨d,continuous_pi fun i => ?_,?_,supp,?_⟩
  · by_cases m : i ∈ range p
    · obtain ⟨n,rfl⟩ := m
      simp_rw [read]
      exact continuous_apply n
    simp_rw [fun x => off x i m]
    exact continuous_const
  · intro x y eq
    funext i
    exact (read x i).symm.trans ((congrFun eq (p i)).trans (read y i))
  intro x
  change {n | d x n = true}.Finite ↔ {n | x n = true}.Finite
  rw [supp]
  refine ⟨?_,fun h => h.image p⟩
  intro h
  by_contra inf
  exact (show {n | x n = true}.Infinite from inf).image inj.injOn h

namespace CantorAvoidance

private theorem copies {H : Set (ℕ → Bool)} (small : #H < 𝔠) :
    ∃ A : (ℕ → Bool) → Set ℕ, (∀ i, (A i).Infinite) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) ∧
      ∀ i x, {n | x n = true} ⊆ A i → x ∈ H → x ∈ FiniteOnes := by
  classical
  obtain ⟨M,hm,card⟩ := spectrum_max.1
  let bad := {s ∈ M | ∃ x ∈ H, x ∉ FiniteOnes ∧ {n | x n = true} ⊆ s}
  have few : #bad < 𝔠 := by
    choose x mem inf sub using fun s : bad => s.property.2
    let f (s : bad) : H := ⟨x s,mem s⟩
    have inj : Function.Injective f := by
      intro s t h
      have eq : x s = x t := congrArg Subtype.val h
      apply Subtype.ext
      by_contra ne
      have fin := hm.1.2.2 _ s.property.1 _ t.property.1 ne
      apply inf s
      exact fin.subset (subset_inter (sub s) (by rw [eq]; exact sub t))
    exact (mk_le_of_injective inj).trans_lt small
  have many : 𝔠 ≤ #(M \ bad : Set (Set ℕ)) := by
    by_contra! sm
    have cover : M ⊆ (M \ bad) ∪ bad := by
      intro s hs
      by_cases h : s ∈ bad
      · exact Or.inr h
      exact Or.inl ⟨hs,h⟩
    exact card.ge.not_gt (((mk_le_mk_of_subset cover).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt aleph0_le_continuum sm few))
  obtain ⟨e⟩ : Nonempty ((ℕ → Bool) ↪ (M \ bad : Set (Set ℕ))) :=
    (show #(ℕ → Bool) ≤ #(M \ bad : Set (Set ℕ)) from by
      simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using many)
  refine ⟨fun i => (e i).val,fun i => hm.1.2.1 _ (e i).property.1,?_,?_⟩
  · intro i j ne
    exact hm.1.2.2 _ (e i).property.1 _ (e j).property.1
      (fun eq => ne (e.injective (Subtype.ext eq)))
  intro i x sub mem
  by_contra inf
  exact (e i).property.2 ⟨(e i).property.1,x,mem,inf,sub⟩

end CantorAvoidance

/-- Continuum many copies preserving finite support in both directions.
Every pair meets in only finitely many points, all of finite support.
The exceptional set may itself contain finite supports. -/
theorem cantor_avoid_small {H : Set (ℕ → Bool)} (small : #H < 𝔠) :
    ∃ d : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool,
      (∀ i, Continuous (d i) ∧ Function.Injective (d i) ∧
        (∀ x, d i x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
        ∀ x, x ∉ FiniteOnes → d i x ∉ H) ∧
      ∀ i j, i ≠ j → (range (d i) ∩ range (d j)).Finite ∧
        range (d i) ∩ range (d j) ⊆ FiniteOnes := by
  obtain ⟨A,inf,ad,avoid⟩ := CantorAvoidance.copies small
  let p (i : ℕ → Bool) (n : ℕ) := ((inf i).natEmbedding (A i) n).val
  have inj (i) : Function.Injective (p i) :=
    Subtype.val_injective.comp ((inf i).natEmbedding (A i)).injective
  choose d cont one supp finite using fun i => cantor_copy_on (inj i)
  have sub (i : ℕ → Bool) (y : ℕ → Bool) (h : y ∈ range (d i)) :
      {n | y n = true} ⊆ A i := by
    obtain ⟨x,rfl⟩ := h
    rw [supp]
    rintro _ ⟨n,_,rfl⟩
    exact ((inf i).natEmbedding (A i) n).property
  refine ⟨d,fun i => ⟨cont i,one i,finite i,fun x hx mem =>
    hx ((finite i x).mp (avoid i _ (sub i _ (mem_range_self x)) mem))⟩,?_⟩
  intro i j ne
  let s (x : ℕ → Bool) := {n | x n = true}
  have sinj : Function.Injective s := by
    intro x y eq
    funext n
    exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq n)
  have both : ∀ x ∈ range (d i) ∩ range (d j), s x ⊆ A i ∩ A j :=
    fun x m => subset_inter (sub i x m.1) (sub j x m.2)
  exact ⟨((ad i j ne).powerset.preimage sinj.injOn).subset fun x m => both x m,
    fun x m => (ad i j ne).subset (both x m)⟩

end InfinitaryCombinatorics.MADTheory
