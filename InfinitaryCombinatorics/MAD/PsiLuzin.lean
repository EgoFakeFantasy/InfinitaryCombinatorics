import InfinitaryCombinatorics.MAD.PsiQSet
import InfinitaryCombinatorics.MAD.Luzin

/-! # Normal Ψ-spaces, branch families and the Luzin obstruction

Hrušák, *Almost disjoint families and topology*, §§3.1–3.2.
Branch families are anti-Luzin without normality or a Q-set assumption.
The topological obstruction applies to families containing an inseparable
subfamily, not only spaces built from Luzin sequences themselves.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory
variable {A E : Set (Set ℕ)}

private theorem split_rows (h : ¬ E.Countable) :
    ∃ B ⊆ E, ¬ B.Countable ∧ ∃ C ⊆ E, ¬ C.Countable ∧ Disjoint B C := by
  let I := Luzin.Index
  have he : #I = ℵ₁ := mk_ord_toType _
  have hi : ℵ₁ ≤ #E := aleph_one_le_iff.mpr (lt_of_not_ge
    (fun l => h (le_aleph0_iff_set_countable.mp l)))
  have hp : #(I × I) ≤ #E := by
    rw [mk_prod,lift_id,he,mul_eq_self aleph0_lt_aleph_one.le]
    exact hi
  obtain ⟨e⟩ := hp
  let f (i j : I) := (e (i,j)).val
  have tall (i) : ¬ (range (f i)).Countable := by
    have hj : Function.Injective (f i) := fun _ _ h =>
      (Prod.mk.inj (e.injective (Subtype.ext h))).2
    rw [← le_aleph0_iff_set_countable,mk_range_eq (f i) hj,he]
    exact aleph0_lt_aleph_one.not_ge
  have sub (i) : range (f i) ⊆ E := by
    rintro _ ⟨j,rfl⟩
    exact (e (i,j)).property
  letI : Infinite I := aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans_eq he.symm)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  refine ⟨_,sub i,tall i,_,sub j,tall j,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  exact ne ((Prod.mk.inj (e.injective (Subtype.ext eq.symm))).1)

theorem normal_separates (h : NormalSpace (PsiSpace A))
    {B C : Set (Set ℕ)} (hb : B ⊆ A) (hc : C ⊆ A) (hd : Disjoint B C) :
    ∃ D, SeparatesAD B C D := by
  obtain ⟨D,p⟩ := normal_iff_partitioners.mp h (Subtype.val ⁻¹' B)
  exact ⟨D,fun a ha => p.1 ⟨a,hb ha⟩ ha,
    fun a ha => p.2 ⟨a,hc ha⟩ (Set.disjoint_right.mp hd ha)⟩

theorem normal_antiLuzin (ha : ADFamily A) (h : NormalSpace (PsiSpace A)) :
    AntiLuzin A := by
  refine ⟨ha,fun E he u => ?_⟩
  obtain ⟨B,hb,b,C,hc,c,d⟩ := split_rows u
  exact ⟨_,hb,b,_,hc,c,normal_separates h (hb.trans he) (hc.trans he) d⟩

theorem not_normal_of_inseparable (sub : E ⊆ A) (h : InseparableAD E) :
    ¬ NormalSpace (PsiSpace A) := by
  intro n
  obtain ⟨B,hb,b,C,hc,c,d⟩ := split_rows h.2.1
  exact h.2.2 _ hb b _ hc c (normal_separates n (hb.trans sub) (hc.trans sub) d)

theorem exists_not_normal : ∃ A, ADFamily A ∧ #A = ℵ₁ ∧ ¬ NormalSpace (PsiSpace A) := by
  obtain ⟨A,e,h⟩ := Luzin.exists_inseparable
  exact ⟨A,h.1,e,not_normal_of_inseparable Subset.rfl h⟩

namespace Branch

/-- One coordinate splits an uncountable set of branches into two
uncountable pieces. Otherwise all but countably many branches agree. -/
theorem split_bit {X : Set Real} (h : ¬ X.Countable) :
    ∃ n, ¬ {x ∈ X | x n = false}.Countable ∧ ¬ {x ∈ X | x n = true}.Countable := by
  by_contra bad
  have one (n : ℕ) : ∃ b : Bool, {x ∈ X | x n ≠ b}.Countable := by
    by_cases l : {x ∈ X | x n = false}.Countable
    · refine ⟨true,?_⟩
      apply l.mono
      exact fun _ m => ⟨m.1,Bool.eq_false_iff.mpr m.2⟩
    have r : {x ∈ X | x n = true}.Countable :=
      Classical.byContradiction fun u => bad ⟨n,l,u⟩
    refine ⟨false,?_⟩
    apply r.mono
    exact fun _ m => ⟨m.1,Bool.eq_true_of_not_eq_false m.2⟩
  choose b hb using one
  apply h
  apply ((countable_singleton b).union (countable_iUnion hb)).mono
  intro x hx
  by_cases e : x = b
  · exact Or.inl e
  obtain ⟨n,hn⟩ := Function.ne_iff.mp e
  exact Or.inr (mem_iUnion.mpr ⟨n,hx,hn⟩)

theorem antiLuzin (X : Set Real) : AntiLuzin (family X) := by
  refine ⟨ad X,fun E he u => ?_⟩
  let S := row ⁻¹' E
  have hr : E ⊆ range row := he.trans (image_subset_range _ _)
  have unc {T : Set Real} (ht : ¬ T.Countable) : ¬ (row '' T).Countable :=
    fun h => ht ((h.preimage injective).mono (show T ⊆ row ⁻¹' (row '' T) from fun _ m => mem_image_of_mem row m))
  have ns : ¬ S.Countable := fun c => u (by rw [← image_preimage_eq_of_subset hr]; exact c.image _)
  obtain ⟨n,p,q⟩ := split_bit ns
  let D := {m | ∃ x : Real, x n = false ∧ ∃ k > n, code x k = m}
  refine ⟨row '' {x ∈ S | x n = false},image_subset_iff.mpr (fun _ m => m.1),unc p,
    row '' {x ∈ S | x n = true},image_subset_iff.mpr (fun _ m => m.1),unc q,D,?_,?_⟩
  · rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    apply ((finite_le_nat n).image (code x)).subset
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    exact ⟨k,show k ≤ n from le_of_not_gt fun h => hk ⟨x,hx,k,h,rfl⟩,rfl⟩
  · rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    apply finite_empty.subset
    rintro _ ⟨⟨k,rfl⟩,x,hx,j,l,eq⟩
    have e := (code_eq eq).2 n l
    simp [hy,hx] at e

end Branch
end InfinitaryCombinatorics.TBE.PsiSpace
