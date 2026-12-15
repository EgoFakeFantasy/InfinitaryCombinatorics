import InfinitaryCombinatorics.MAD.Katetov

/-!
# The weak tightness test ideal WT

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Definition 25
and Proposition 26. Keep the internal square of each column visible:
the carrier is ℕ × (ℕ × ℕ). A direct diagonal supplies the weak P
property without a determinacy argument.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal

/-- The outer finite square, with a pair as the second coordinate. -/
abbrev outerSquare : SetIdeal (ℕ × ℕ × ℕ) :=
  product (finiteSet ℕ) (finiteSet (ℕ × ℕ))

/-- Every column is small in its own finite square, and all but
finitely many columns are actually finite. -/
def wtIdeal : SetIdeal (ℕ × ℕ × ℕ) where
  Small S := (∀ n, finiteSquare.Small (fun t => S (n,t))) ∧ outerSquare.Small (· ∈ S)
  empty_small := ⟨fun _ => finiteSquare.empty_small, outerSquare.empty_small⟩
  subset_small h sub := ⟨fun n => finiteSquare.subset_small (h.1 n) (fun t => sub (n,t)),
    outerSquare.subset_small h.2 sub⟩
  union_small h k := ⟨fun n => finiteSquare.union_small (h.1 n) (k.1 n),
    outerSquare.union_small h.2 k.2⟩

theorem wt_small (s : Set (ℕ × ℕ × ℕ)) :
    wtIdeal.Small (· ∈ s) ↔
      (∀ n : ℕ, {i | {j | (n,i,j) ∈ s}.Infinite}.Finite) ∧
      {n | {t | (n,t) ∈ s}.Infinite}.Finite := Iff.rfl

def wtColumn (n : ℕ) := {p : ℕ × ℕ × ℕ | p.1 = n}

theorem wt_column_positive (n : ℕ) : Positive wtIdeal (wtColumn n) := by
  intro h
  have hf := ((wt_small _).mp h).1 n
  exact infinite_univ (α := ℕ) (hf.subset (fun _ _ => infinite_univ.mono
    (fun _ _ => rfl)))

theorem wt_finite {s : Set (ℕ × ℕ × ℕ)} (h : s.Finite) : wtIdeal.Small (· ∈ s) := by
  refine (wt_small _).mpr ⟨fun n => finite_empty.subset ?_,finite_empty.subset ?_⟩
  · intro i hi
    exact hi ((h.image (fun p => p.2.2)).subset fun j hj => ⟨(n,i,j),hj,rfl⟩)
  intro n hn
  exact hn ((h.image Prod.snd).subset fun t ht => ⟨(n,t),ht,rfl⟩)

theorem wt_admissible : Admissible wtIdeal :=
  ⟨fun h => wt_column_positive 0 (wtIdeal.subset_small h (fun _ _ => trivial)),
    fun x => wt_finite (finite_singleton x)⟩

theorem wt_horizontal_small : wtIdeal.Small (· ∈ {p : ℕ × ℕ × ℕ | p.1 = 0 ∧ p.2.1 = 0}) := by
  refine (wt_small _).mpr ⟨fun n => (finite_singleton 0).subset ?_,
    (finite_singleton 0).subset ?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hi.nonempty
    exact hj.2
  intro n hn
  obtain ⟨t,ht⟩ := hn.nonempty
  exact ht.1

theorem wt_horizontal_infinite : {p : ℕ × ℕ × ℕ | p.1 = 0 ∧ p.2.1 = 0}.Infinite :=
  (infinite_range_of_injective (f := (fun n => (0,0,n) : ℕ → ℕ × ℕ × ℕ))
    (fun _ _ h => congrArg (fun p => p.2.2) h)).mono (by rintro _ ⟨n,rfl⟩;exact ⟨rfl,rfl⟩)

/-- The identification from Definition 25 uses only the outer
finiteness clause. The reverse implication fails even for arbitrary
Katětov maps. -/
theorem wt_copy_finiteSquare : CopyBelow wtIdeal finiteSquare := by
  let e := Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv.symm
  refine ⟨e,fun s hs => (finiteSquare_small _).mpr ?_⟩
  apply ((wt_small _).mp hs).2.subset
  intro n hn hfin
  have hf : (Nat.pairEquiv.symm ⁻¹' {t | (n,t) ∈ s}).Finite :=
    hfin.preimage Nat.pairEquiv.symm.injective.injOn
  exact hn hf

theorem wt_weakP : WeakPIdeal wtIdeal := by
  intro r hr
  have many (n k : ℕ) : ∃ t : ℕ × ℕ, n + k < r (n,t) := by
    by_contra! h
    apply wt_column_positive n
    apply wtIdeal.subset_small (small_finite_fibers hr (finite_Iic (n+k)))
    rintro ⟨i,t⟩ (e : i = n)
    subst i
    exact h t
  choose t ht using many
  let f (u : ℕ × ℕ) := (u.1,t u.1 u.2)
  refine ⟨range f,?_,fun i => ?_⟩
  · intro h
    apply infinite_univ (α := ℕ)
    refine ((wt_small _).mp h).2.subset fun n _ fin => ?_
    obtain ⟨k,hk⟩ := (fin.image (fun z => r (n,z))).bddAbove
    have le : r (n,t n k) ≤ k :=
      hk ⟨t n k,⟨(n,k),rfl⟩,rfl⟩
    exact (not_lt_of_ge (le.trans (Nat.le_add_left _ _))) (ht n k)
  apply (((finite_Iio i).prod (finite_Iio i)).image f).subset
  rintro _ ⟨⟨⟨n,k⟩,rfl⟩,he⟩
  have h : n+k < i := (ht n k).trans_eq he
  exact ⟨(n,k),⟨(Nat.le_add_right _ _).trans_lt h,(Nat.le_add_left _ _).trans_lt h⟩,rfl⟩

theorem wt_strict : CopyBelow wtIdeal finiteSquare ∧ ¬ Katetov finiteSquare wtIdeal :=
  ⟨wt_copy_finiteSquare,wt_weakP.not_finiteSquare⟩

end InfinitaryCombinatorics.SetIdeal
