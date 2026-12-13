import InfinitaryCombinatorics.Partitions.Classical
import InfinitaryCombinatorics.Partitions.DushnikMiller
import InfinitaryCombinatorics.Partitions.Sierpinski
import InfinitaryCombinatorics.Bridges.PaperLib.FreeSet

namespace InfinitaryCombinatorics
open Cardinal Set
universe u v

private theorem orient {V I : Type u} (f : V → V → I) :
    ∃ c : PairColoring V I, ∀ x y, c.color x y = f x y ∨ c.color x y = f y x := by
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT V
  refine ⟨⟨fun x y => f (min x y) (max x y),
    fun x y => by simp only [min_comm x y,max_comm x y]⟩,fun x y => ?_⟩
  rcases le_total x y with h|h
  · exact Or.inl (congrArg₂ f (min_eq_left h) (max_eq_right h))
  · exact Or.inr (congrArg₂ f (min_eq_right h) (max_eq_left h))

/-- Choose a differing bit on each edge. A colour class is bipartite. -/
theorem Arrow.no_triangle {κ : Cardinal.{u}} (hk : κ ≠ 0) :
    ¬ Arrow (2 ^ κ) 3 κ := by
  classical
  let I := κ.out
  let V := I → Bool
  haveI : Nonempty I := mk_ne_zero_iff.mp (by rw [show #I = κ from mk_out _]; exact hk)
  have ex (x y : V) : ∃ i : I, x ≠ y → x i ≠ y i := by
    by_cases he : x = y
    · exact ⟨Classical.arbitrary I,fun h => (h he).elim⟩
    simpa [he] using (show ∃ i, x i ≠ y i from by
      by_contra! h; exact he (funext h))
  choose f hf using ex
  obtain ⟨c,hc⟩ := orient f
  intro h
  obtain ⟨s,i,hs,hm⟩ := (arrow_iff (show #V = 2 ^ κ by simp [V,I]) (mk_out κ)).mp h c
  obtain ⟨q⟩ := Cardinal.mk_eq_nat_iff.mp hs
  let v (a : Fin 3) := (q.symm a).val
  have inj : Function.Injective v := Subtype.val_injective.comp q.symm.injective
  have diff (a b : Fin 3) (hne : a ≠ b) : v a i ≠ v b i := by
    rw [← hm (v a) (q.symm a).property (v b) (q.symm b).property (inj.ne hne)]
    rcases hc (v a) (v b) with h|h
    · rw [h]
      exact hf _ _ (inj.ne hne)
    · rw [h]
      exact (hf _ _ (inj.ne hne.symm)).symm
  have no : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact no _ _ _ (diff 0 1 (by decide)) (diff 0 2 (by decide)) (diff 1 2 (by decide))

/-- The order colouring precludes full rectangles even for singular size. -/
theorem Polarized.not_square (V : Type u) [Infinite V] : ¬ Polarized V V Bool #V #V := by
  obtain ⟨lo,wf,ht⟩ := Cardinal.exists_ord_eq_type_lt V
  intro h
  obtain ⟨s,t,k,hs,ht',hc⟩ := h (fun x y => decide (x < y))
  cases k with
  | false =>
    obtain ⟨x,hx⟩ := (infinite_coe_iff.mp (aleph0_le_mk_iff.mp
      ((aleph0_le_mk V).trans_eq hs.symm))).nonempty
    have sub : t ⊆ Iic x := fun y hy => le_of_not_gt (by simpa using hc x hx y hy)
    exact ht'.not_lt ((mk_le_mk_of_subset sub).trans_lt (mk_Iic_lt x ht (aleph0_le_mk V)))
  | true =>
    obtain ⟨y,hy⟩ := (infinite_coe_iff.mp (aleph0_le_mk_iff.mp
      ((aleph0_le_mk V).trans_eq ht'.symm))).nonempty
    have sub : s ⊆ Iio y := fun x hx => of_decide_eq_true (hc x hx y hy)
    exact hs.not_lt ((mk_le_mk_of_subset sub).trans_lt (mk_Iio_lt y ht))

/-- A graph with uniformly small neighbourhoods has a full independent set.
A common strict bound below the regular size is essential here. -/
theorem PairColoring.avoid {V : Type u} {K : Type v} (c : PairColoring V K)
    {κ μ : Cardinal.{u}} (hk : κ.IsRegular) (hm : μ < κ) {s : Set V} (hs : #s = κ)
    (bad : Set K) (hb : ∀ x ∈ s, #{y ∈ s | y ≠ x ∧ c.color x y ∈ bad} < μ) :
    ∃ t ⊆ s, #t = κ ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c.color x y ∉ bad := by
  obtain ⟨t,ht,he,h⟩ := PaperLib.exists_isPairwiseFreeFor_of_isRegular hk hm hs
    (h := fun x => {y ∈ s | y ≠ x ∧ c.color x y ∈ bad}) (fun x hx => hb x hx)
  exact ⟨t,ht,he,fun _ hx _ hy hn he => h hx hy hn ⟨ht hy,hn.symm,he⟩⟩

/-- Delta-system extraction stated directly for indexed finite supports. -/
theorem delta_system {V : Type u} {I : Type v} {s : Set I}
    (hs : ℵ₁ ≤ #s) (F : I → Finset V) :
    ∃ t ⊆ s, ∃ r : Finset V, #t = ℵ₁ ∧ (∀ i ∈ t, r ⊆ F i) ∧
      t.Pairwise fun i j => (F i : Set V) ∩ (F j : Set V) = (r : Set V) :=
  PaperLib.exists_aleph_one_pairwise_coe_inter_eq hs

end InfinitaryCombinatorics
