import InfinitaryCombinatorics.MAD.PsiQSet
import InfinitaryCombinatorics.MAD.SacksTrace
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Simultaneous pairings on Cantor branch labels

In Mrówka's construction we can diagonalize against all *pairs* of
uncountable trace sets at once. The branch hits form Borel sets, so
the perfect set theorem supplies continuum many candidates for each
coordinate. No regularity of the continuum is used.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace.Branch
open Set Cardinal MADTheory Invariants

def hits (s : Set ℕ) := {x : Real | (s ∩ row x).Infinite}

theorem hits_measurable (s) : MeasurableSet (hits s) := by
  have eq : hits s = ⋂ n : ℕ, ⋃ m > n, ⋃ _ : m ∈ s, {x : Real | m ∈ row x} := by
    ext x
    simp only [hits,mem_setOf_eq,mem_iInter,mem_iUnion,exists_prop]
    constructor
    · intro h n
      obtain ⟨m,l,g⟩ := h.exists_gt n
      exact ⟨m,g,l⟩
    intro h
    apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨m,g,l⟩ := h n
    exact ⟨m,l,g⟩
  rw [eq]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => IsOpen.measurableSet ?_
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n,rfl⟩
  exact ⟨_,fun _ h => same_row.mpr h,PiNat.isOpen_cylinder _ x n,PiNat.self_mem_cylinder _ _⟩

theorem many_hits {s} (hu : ¬ (hits s).Countable) : 𝔠 ≤ #(hits s) := by
  obtain ⟨f,hf,_,inj⟩ := Forcing.Sacks.perfect_injection (hits_measurable s) hu
  apply le_trans _ (mk_le_mk_of_subset hf)
  rw [mk_range_eq f inj]
  simp only [Forcing.Sacks.Space,mk_arrow,mk_nat,mk_bool,lift_id,two_power_aleph0,le_refl]

/-- A single finite-to-one map identifies a pair from any two
uncountable hit sets, while retaining continuum many distinct labels. -/
theorem simultaneous_matching :
    ∃ f : Real → Real, (∀ y, {x | f x = y}.Finite) ∧ 𝔠 ≤ #(range f) ∧
      ∀ s t, ¬ (hits s).Countable → ¬ (hits t).Countable →
        ∃ x ∈ hits s, ∃ y ∈ hits t, f x = f y := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule (Set ℕ × Set ℕ) (by
    rw [mk_prod,mk_set_nat,lift_id,mul_eq_self aleph0_le_continuum])
  let src (s : Set ℕ) : Set Real := if (hits s).Countable then univ else hits s
  have many (s) : 𝔠 ≤ #(src s) := by
    by_cases h : (hits s).Countable
    · simp only [src,if_pos h,mk_univ,Real,mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0,
        le_refl]
    simpa only [src,if_neg h] using many_hits h
  have pick (i : CIndex) (v : Iio i → Real × Real) :
      ∃ x : Real × Real, x.1 ∈ src (q i).1 ∧ x.2 ∈ src (q i).2 ∧
        x.1 ∉ range (Prod.fst ∘ v) ∪ range (Prod.snd ∘ v) ∧
        x.2 ∉ range (Prod.fst ∘ v) ∪ range (Prod.snd ∘ v) := by
    let P := range (Prod.fst ∘ v) ∪ range (Prod.snd ∘ v)
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have hc : #P < 𝔠 := (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_continuum.le
      (mk_range_le.trans_lt hi) (mk_range_le.trans_lt hi))
    have fresh (s) : ¬ src s ⊆ P := fun h => (lt_irrefl _) ((many s).trans_lt
      ((mk_le_mk_of_subset h).trans_lt hc))
    obtain ⟨x,hx,nx⟩ := not_subset.mp (fresh (q i).1)
    obtain ⟨y,hy,ny⟩ := not_subset.mp (fresh (q i).2)
    exact ⟨(x,y),hx,hy,nx,ny⟩
  let b : CIndex → Real × Real := wellFounded_lt.fix fun i v =>
    (pick i (fun j => v j.val j.property)).choose
  have spec (i : CIndex) : (b i).1 ∈ src (q i).1 ∧ (b i).2 ∈ src (q i).2 ∧
      (b i).1 ∉ range (Prod.fst ∘ fun j : Iio i => b j.val) ∪
        range (Prod.snd ∘ fun j : Iio i => b j.val) ∧
      (b i).2 ∉ range (Prod.fst ∘ fun j : Iio i => b j.val) ∪
        range (Prod.snd ∘ fun j : Iio i => b j.val) := by
    have h : b i = (pick i (fun j => b j.val)).choose := WellFounded.fix_eq _ _ _
    rw [h]
    exact (pick i _).choose_spec
  have uniq {i j} {x : Real} (a : x = (b i).1 ∨ x = (b i).2)
      (c : x = (b j).1 ∨ x = (b j).2) : i = j := by
    have past {i j} (l : i < j) (u : x = (b i).1 ∨ x = (b i).2)
        (v : x = (b j).1 ∨ x = (b j).2) : False := by
      have old : x ∈ range (Prod.fst ∘ fun k : Iio j => b k.val) ∪
          range (Prod.snd ∘ fun k : Iio j => b k.val) :=
        u.elim (fun e => Or.inl ⟨⟨i,l⟩,e.symm⟩) (fun e => Or.inr ⟨⟨i,l⟩,e.symm⟩)
      exact v.elim (fun e => (spec j).2.2.1 (e ▸ old)) (fun e => (spec j).2.2.2 (e ▸ old))
    exact le_antisymm (le_of_not_gt fun l => past l c a) (le_of_not_gt fun l => past l a c)
  let g (i) := (b i).1
  let d (i) := (b i).2
  have gi : Function.Injective g := fun i j h => uniq (i := i) (j := j) (x := g i) (Or.inl rfl) (Or.inl h)
  let f : Real → Real := fun x => if h : x ∈ range d then g h.choose else x
  have fixed (i) : f (g i) = g i := by
    unfold f
    split
    · rename_i h
      exact congrArg g (uniq (Or.inr h.choose_spec.symm) (Or.inl rfl))
    rfl
  have pair (i) : f (d i) = g i := by
    have m : d i ∈ range d := mem_range_self _
    rw [show f (d i) = g m.choose by simp only [f,dif_pos m]]
    exact congrArg g (uniq (Or.inr m.choose_spec.symm) (Or.inr rfl))
  refine ⟨f,?_,?_,?_⟩
  · intro y
    have h := (finite_singleton y).preimage gi.injOn
    refine ((h.image d).insert y).subset ?_
    intro x e
    by_cases t : x ∈ range d
    · obtain ⟨i,rfl⟩ := t
      exact Or.inr ⟨i,(pair i).symm.trans e,rfl⟩
    exact Or.inl (show x = y by simpa only [f,dif_neg t] using (show f x = y from e))
  · have h : range g ⊆ range f := by rintro _ ⟨i,rfl⟩; exact ⟨_,fixed i⟩
    exact le_trans (by rw [mk_range_eq g gi,mk_ord_toType]) (mk_le_mk_of_subset h)
  intro s t hs ht
  obtain ⟨i,e⟩ := hq (s,t)
  have l := (spec i).1
  have r := (spec i).2.1
  simp only [e,src,if_neg hs,if_neg ht] at l r
  exact ⟨_,l,_,r,(fixed i).trans (pair i).symm⟩

end InfinitaryCombinatorics.TBE.PsiSpace.Branch
