import Formalizations.KatetovMaximalMADSplitting.BranchRead

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set MADTheory SetIdeal Cardinal

variable {E : SIndex → Set ℕ} {a : Stage E} {J : SetIdeal ℕ}
variable (b : BranchRead a J)

/-- Uniform finite error over all sufficiently late masks. The uniformity,
rather than separately finite errors per row, is essential for §5. -/
def BranchRead.TailAvoid (U : Set ℕ) : Prop :=
  ∃ N, ∃ F : Set ℕ, F.Finite ∧ ∀ n ≥ N, b.mask n ∩ U ⊆ F

theorem BranchRead.tailAvoid_empty : b.TailAvoid ∅ :=
  ⟨0,∅,finite_empty,fun _ _ => by simp⟩

theorem BranchRead.tailAvoid_almost {U V : Set ℕ}
    (hU : b.TailAvoid U) (hV : AlmostSubset V U) : b.TailAvoid V := by
  obtain ⟨N,F,hF,hN⟩ := hU
  refine ⟨N,F ∪ (V \ U),hF.union hV,fun n hn x hx => ?_⟩
  by_cases hm : x ∈ U
  · exact Or.inl (hN n hn ⟨hx.1,hm⟩)
  · exact Or.inr ⟨hx.2,hm⟩

theorem BranchRead.tailAvoid_union {U V : Set ℕ}
    (hU : b.TailAvoid U) (hV : b.TailAvoid V) : b.TailAvoid (U ∪ V) := by
  obtain ⟨N,F,hF,hN⟩ := hU
  obtain ⟨K,G,hG,hK⟩ := hV
  refine ⟨max N K,F∪G,hF.union hG,fun n hn x hx => ?_⟩
  rcases hx.2 with h|h
  · exact Or.inl (hN n ((le_max_left _ _).trans hn) ⟨hx.1,h⟩)
  · exact Or.inr (hK n ((le_max_right _ _).trans hn) ⟨hx.1,h⟩)

theorem BranchRead.tailAvoid_finsetUnion (U : ℕ → Set ℕ) (F : Finset ℕ)
    (h : ∀ i ∈ F, b.TailAvoid (U i)) : b.TailAvoid (⋃ i ∈ F,U i) := by
  induction F using Finset.induction_on with
  | empty => simpa using b.tailAvoid_empty
  | @insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact b.tailAvoid_union (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem BranchRead.tailAvoid_of_complement {U : Set ℕ}
    (h : ∃ N, ∀ n ≥ N, b.mask n ⊆ Uᶜ) : b.TailAvoid U := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,∅,finite_empty,fun n hn x hx => False.elim (hN n hn hx.1 hx.2)⟩

theorem BranchRead.incompatible_image_tail (q : a.P) (hq : q ∈ b.W)
    {l : Label} {U : Set ℕ} (hi : (b.label q).Incompatible l)
    (hU : l.Carries E U) : b.TailAvoid (a.M.repr q '' U) := by
  obtain ⟨i,j,he,hne⟩ := hi
  have hv : l.bit j = !((b.label q).bit i) := by
    cases h₁ : (b.label q).bit i <;> cases h₂ : l.bit j <;> simp_all
  obtain ⟨N,hN⟩ := b.bit_tail q hq i
  have hfin : (U \ side (E i.val) (!((b.label q).bit i))).Finite := by
    change AlmostSubset U (side (E i.val) (!((b.label q).bit i)))
    simpa only [← he,hv] using hU j
  refine ⟨N,a.M.repr q '' (U \ side (E i.val) (!((b.label q).bit i))),hfin.image _,?_⟩
  intro n hn x hx
  obtain ⟨u,hu,heq⟩ := hx.2
  obtain ⟨v,hv',heq'⟩ := hN n hn hx.1
  have eq : u = v := a.M.injective q (heq.trans heq'.symm)
  subst v
  exact ⟨u,⟨hu,by rwa [side_flip,mem_compl_iff,not_not]⟩,heq⟩

theorem BranchRead.primitive_inactive_tail (q h : a.P) (hq : q ∈ b.W)
    (hn : q*h ∉ b.W) (l : Label) (hl : (h.val,l) ∈ a.primitive) :
    b.TailAvoid (a.M.repr q '' range (a.M.repr h)) := by
  by_cases hi : (b.label q).Incompatible l
  · apply b.incompatible_image_tail q hq hi
    simpa only [a.compatible h] using a.primitive_carries h.val l hl
  · rcases Label.comparable_of_compatible hi with he|he
    · obtain ⟨N,hN|⟨hn',hN⟩⟩ := b.primitive_tail q hq h l hl he
      · exact b.tailAvoid_of_complement ⟨N,hN⟩
      · exact False.elim (hn hn')
    · exact False.elim (b.fresh q hq l (Or.inl ⟨(h.val,l),hl,rfl⟩) he)

theorem BranchRead.map_inactive_tail (p : a.P) (hp : p ∉ b.W) :
    b.TailAvoid (range (a.M.repr p)) := by
  obtain ⟨l,hl,he⟩ := a.generates p
  have hprod (l : List MapClass) (hl : ∀ m ∈ l, ∃ t, (m,t) ∈ a.primitive) :
      l.prod ∈ a.P := by
    induction l with
    | nil => simp
    | cons m l ih =>
      obtain ⟨t,ht⟩ := hl m (by simp)
      exact a.P.mul_mem (a.primitive_mem m t ht) (ih (fun z hz => hl z (by simp [hz])))
  let q (l : List MapClass) (h : ∀ m ∈ l, ∃ t, (m,t) ∈ a.primitive) : a.P := ⟨l.prod,hprod l h⟩
  have hq : q l hl = p := Subtype.ext he
  rw [← hq] at hp ⊢
  clear hq he p
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hp b.one_mem)
  | append_singleton l h ih =>
    have hl' (m) (hm : m ∈ l) : ∃ t, (m,t) ∈ a.primitive := hl m (by simp [hm])
    obtain ⟨t,ht⟩ := hl h (by simp)
    let r := q l hl'
    let s : a.P := ⟨h,a.primitive_mem h t ht⟩
    have he : q (l++[h]) hl = r*s := Subtype.ext (by simp [q,r,s,List.prod_append])
    rw [he] at hp ⊢
    have hmul := mul_range_almost a.M r s
    by_cases hr : r ∈ b.W
    · exact b.tailAvoid_almost (b.primitive_inactive_tail r s hr hp t ht) hmul.2
    · have hh : b.TailAvoid (range (a.M.repr r)) := ih hl' hr
      exact b.tailAvoid_almost hh (hmul.2.trans (almostSubset_of_subset (image_subset_range _ _)))

theorem BranchRead.column_tail (q : a.P) (hq : q ∈ b.W) (C : Set ℕ) (l : Label)
    (hl : (C,l) ∈ a.small) (hc : l.Carries E C) :
    b.TailAvoid (a.M.repr q '' C) := by
  by_cases hi : (b.label q).Incompatible l
  · exact b.incompatible_image_tail q hq hi hc
  · rcases Label.comparable_of_compatible hi with he|he
    · exact b.tailAvoid_of_complement (b.delete_tail q hq C l hl he)
    · exact False.elim (b.fresh q hq l (Or.inr ⟨(C,l),hl,rfl⟩) he)

theorem BranchRead.seed_image_tail (q r : a.P) (A : Set ℕ) (hA : A ∈ a.seeds) :
    b.TailAvoid (ReducedImage a.M q r A) := by
  by_cases hq : q ∈ b.W
  · obtain ⟨C,he,hcol,htail⟩ := a.inverseBook A hA r
    have col (n : ℕ) : b.TailAvoid (a.M.repr q '' C n) := by
      rcases hcol n with h|⟨l,hl,hc⟩
      · simpa [h] using b.tailAvoid_empty
      · exact b.column_tail q hq (C n) l hl hc
    apply b.tailAvoid_almost (U := a.M.repr q '' (⋃ n,C n)) _ (SetEqFin.image he (a.M.repr q)).1
    rcases htail with ⟨N,hN⟩|⟨l,hl,hc⟩
    · have hh : a.M.repr q '' (⋃ n,C n) ⊆ ⋃ i ∈ Finset.range N,a.M.repr q '' C i := by
        rintro _ ⟨x,hx,rfl⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        have hiN : i < N := by
          by_contra hn
          rw [hN i (Nat.le_of_not_gt hn)] at hi
          exact hi.elim
        exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hiN,⟨x,hi,rfl⟩⟩
      exact b.tailAvoid_almost (b.tailAvoid_finsetUnion _ _ (fun i _ => col i)) (almostSubset_of_subset hh)
    · by_cases hi : (b.label q).Incompatible l
      · obtain ⟨i,j,he',hne⟩ := hi
        have hv : l.bit j = !((b.label q).bit i) := by
          cases h₁ : (b.label q).bit i <;> cases h₂ : l.bit j <;> simp_all
        obtain ⟨N,hN⟩ := b.bit_tail q hq i
        obtain ⟨K,hK⟩ := hc j
        have hlate : b.TailAvoid (⋃ n ∈ Ioi K,a.M.repr q '' C n) := by
          refine ⟨N,∅,finite_empty,?_⟩
          intro n hn x hx
          obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp hx.2
          obtain ⟨u,hu,heq⟩ := hzx
          obtain ⟨v,hv',heq'⟩ := hN n hn hx.1
          have eq : u = v := a.M.injective q (heq.trans heq'.symm)
          subst v
          have hh := hK z (le_of_lt hz) hu
          rw [← he',hv,side_flip] at hh
          exact False.elim (hh hv')
        have hearly := b.tailAvoid_finsetUnion (fun i => a.M.repr q '' C i)
          (Finset.range (K+1)) (fun i _ => col i)
        have hh : a.M.repr q '' (⋃ n,C n) ⊆
            (⋃ n ∈ Finset.range (K+1),a.M.repr q '' C n) ∪
              (⋃ n ∈ Ioi K,a.M.repr q '' C n) := by
          rintro _ ⟨x,hx,rfl⟩
          obtain ⟨z,hz⟩ := mem_iUnion.mp hx
          by_cases h : z < K+1
          · exact Or.inl (mem_iUnion₂.mpr ⟨z,Finset.mem_range.mpr h,⟨x,hz,rfl⟩⟩)
          · exact Or.inr (mem_iUnion₂.mpr ⟨z,by simpa only [mem_Ioi] using (by omega : K < z),⟨x,hz,rfl⟩⟩)
        exact b.tailAvoid_almost (b.tailAvoid_union hearly hlate) (almostSubset_of_subset hh)
      · rcases Label.comparable_of_compatible hi with he'|he'
        · exact b.tailAvoid_of_complement (b.delete_tail q hq (⋃ n,C n) l hl he')
        · exact False.elim (b.fresh q hq l (Or.inr ⟨((⋃ n,C n),l),hl,rfl⟩) he')
  · exact b.tailAvoid_almost (b.map_inactive_tail q hq)
      (almostSubset_of_subset (image_subset_range _ _))

theorem BranchRead.actor_tail {A : Set ℕ} (hA : A ∈ a.family) : b.TailAvoid A := by
  obtain ⟨_,q,r,C,hC,_,rfl⟩ := hA
  exact b.seed_image_tail q r C hC

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
