import Formalizations.KatetovMaximalMADSplitting.StageState

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

variable {E : SIndex → Set ℕ} (a : Stage E) (D : ExtensionData a.P a.M)

theorem extended_mono_old : a.P ≤ extendedMonoid D := by
  intro p hp
  exact ⟨formOld D ⟨p,hp⟩,normalForm_old D _⟩

theorem extension_h_mem (w : {w : a.P // D.active w}) :
    D.h w.val w.property ∈ extendedMonoid D := by
  obtain ⟨b,hb⟩ := D.reduce 1 w.val w.property
  refine ⟨([b],1),?_⟩
  simp only [NormalForm.map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Submonoid.coe_one]
  simpa using hb.symm

noncomputable def newPrimitive (L : {w : a.P // D.active w} → Label) :
    Set (MapClass × Label) := range (fun w => (D.h w.val w.property,L w))

private theorem generated_extended_form (L : {w : a.P // D.active w} → Label)
    (u : NormalForm D) :
    ∃ l : List MapClass, (∀ m ∈ l, ∃ t, (m,t) ∈ a.primitive ∪ newPrimitive a D L) ∧
      l.prod = NormalForm.map D u := by
  rcases u with ⟨l,r⟩
  induction l with
  | nil =>
    obtain ⟨l,hl,hp⟩ := a.generates r
    refine ⟨l,fun m hm => ?_,?_⟩
    · obtain ⟨t,ht⟩ := hl m hm
      exact ⟨t,Or.inl ht⟩
    · simpa [NormalForm.map] using hp
  | cons b bs ih =>
    obtain ⟨l,hl,hprod⟩ := a.generates b.numerator
    obtain ⟨t,ht,htprod⟩ := ih
    let w : {w : a.P // D.active w} := ⟨b.denominator,b.active⟩
    refine ⟨l ++ (D.h w.val w.property :: t),fun m hm => ?_,?_⟩
    · rcases List.mem_append.mp hm with hm|hm
      · obtain ⟨z,hz⟩ := hl m hm
        exact ⟨z,Or.inl hz⟩
      · rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨L w,Or.inr ⟨w,rfl⟩⟩
        · exact ht _ hm
    · rw [List.prod_append,List.prod_cons,hprod,htprod]
      change b.numerator.val * (D.h b.denominator b.active * NormalForm.map D (bs,r)) =
        NormalForm.map D (formCons D b (bs,r))
      rw [normalForm_cons,Block.map,mul_assoc]

/-- Assemble the next state of the manuscript from the actual sparse
selection and its fresh labels. No new seeds or seed records are inserted. -/
noncomputable def Stage.setExtension
    (hseeds : D.seeds = a.seeds)
    (hW : #{w : a.P // D.active w} < R0.splittingNumber)
    (L : {w : a.P // D.active w} → Label)
    (hL : ∀ w, (L w).Carries E (a.M.repr w.val ⁻¹' range D.g.repr))
    (hfresh : ∀ w, L w ∉ a.labels) : Stage E where
  P := extendedMonoid D
  M := extendedSystem D
  compatible := fun _ => rfl
  seeds := a.seeds
  seedInfinite := a.seedInfinite
  seedInd := by rw [← hseeds]; exact extended_seedIndependent D
  primitive := a.primitive ∪ newPrimitive a D L
  primitive_mem := by
    intro p l hp
    rcases hp with hp|hp
    · exact extended_mono_old a D (a.primitive_mem p l hp)
    · obtain ⟨w,he⟩ := hp
      change (D.h w.val w.property,L w) = (p,l) at he
      have hEq : D.h w.val w.property = p := congrArg Prod.fst he
      rw [← hEq]
      exact extension_h_mem a D w
  primitive_carries := by
    intro p l hp
    rcases hp with hp|hp
    · exact a.primitive_carries p l hp
    · obtain ⟨w,he⟩ := hp
      change (D.h w.val w.property,L w) = (p,l) at he
      have hEq : D.h w.val w.property = p := congrArg Prod.fst he
      have hEq' : L w = l := congrArg Prod.snd he
      rw [← hEq,← hEq']
      intro i
      exact (D.h_range w.val w.property).1.trans (hL w i)
  generates := by
    intro p
    obtain ⟨u,hu⟩ := p.property
    obtain ⟨l,hl,hprod⟩ := generated_extended_form a D L u
    exact ⟨l,hl,hprod.trans hu⟩
  small := a.small
  small_ideal := by
    intro C l hC
    obtain ⟨G,hG,hGs,hcov⟩ := a.small_ideal C l hC
    refine ⟨G,hG,?_ ,hcov⟩
    rw [← hseeds] at hGs ⊢
    exact hGs.trans (extended_reducedFamily_mono D)
  primitive_count := by
    intro l
    by_cases hl : l ∈ a.labels
    · have sub : {p : MapClass | (p,l) ∈ a.primitive ∪ newPrimitive a D L} ⊆
          {p : MapClass | (p,l) ∈ a.primitive} := by
        intro p hp
        rcases hp with h|h
        · exact h
        · obtain ⟨w,he⟩ := h
          change (D.h w.val w.property,L w) = (p,l) at he
          have hEq : L w = l := congrArg Prod.snd he
          exact False.elim (hfresh w (hEq.symm ▸ hl))
      exact (mk_le_mk_of_subset sub).trans_lt (a.primitive_count l)
    · have sub : {p : MapClass | (p,l) ∈ a.primitive ∪ newPrimitive a D L} ⊆
          range (fun w : {w : a.P // D.active w} => D.h w.val w.property) := by
        intro p hp
        rcases hp with h|h
        · exact False.elim (hl (Or.inl ⟨(p,l),h,rfl⟩))
        · obtain ⟨w,he⟩ := h
          change (D.h w.val w.property,L w) = (p,l) at he
          exact ⟨w,congrArg Prod.fst he⟩
      exact (mk_le_mk_of_subset sub).trans_lt (mk_range_le.trans_lt hW)
  small_count := a.small_count
  inverseBook := by
    intro A hA p
    by_cases hp : (extendedForm D p).1 = []
    · let r := (extendedForm D p).2
      have h : p = oldElement D r := by
        apply Subtype.ext
        rw [← extendedForm_spec D p,oldElement_val]
        change (List.map (Block.map D) (extendedForm D p).1).prod * r.val = r.val
        simp [hp]
      obtain ⟨C,hC,hCol,hTail⟩ := a.inverseBook A hA r
      refine ⟨C,?_,hCol,hTail⟩
      rw [h,oldElement_repr]
      exact hC
    · have hf : (p.val.repr ⁻¹' A).Finite :=
        new_map_preimage_finite D p hp (by rw [hseeds]; exact hA)
      refine ⟨fun _ => ∅,?_,fun n => Or.inl rfl,Or.inl ⟨0,fun _ _ => rfl⟩⟩
      change SetEqFin (p.val.repr ⁻¹' A) (⋃ _ : ℕ, (∅ : Set ℕ))
      simp only [iUnion_empty,SetEqFin]
      exact ⟨by simpa [AlmostSubset] using hf,almostSubset_of_subset (empty_subset _)⟩

theorem Stage.setExtension_extends
    (hseeds : D.seeds = a.seeds)
    (hW : #{w : a.P // D.active w} < R0.splittingNumber)
    (L : {w : a.P // D.active w} → Label)
    (hL : ∀ w, (L w).Carries E (a.M.repr w.val ⁻¹' range D.g.repr))
    (hfresh : ∀ w, L w ∉ a.labels) :
    (Stage.setExtension a D hseeds hW L hL hfresh).FreshExtends a := by
  let b := Stage.setExtension a D hseeds hW L hL hfresh
  have hP : a.P ≤ extendedMonoid D := extended_mono_old a D
  refine ⟨⟨hP,Subset.rfl,subset_union_left,Subset.rfl,?_⟩,?_,?_⟩
  · intro p q
    change (extendedGCD D ⟨p.val,hP p.property⟩ ⟨q.val,hP q.property⟩).val = _
    have h₁ : (⟨p.val,hP p.property⟩ : extendedMonoid D) = oldElement D p :=
      Subtype.ext (oldElement_val D p).symm
    have h₂ : (⟨q.val,hP q.property⟩ : extendedMonoid D) = oldElement D q :=
      Subtype.ext (oldElement_val D q).symm
    rw [h₁,h₂,extendedGCD_old,oldElement_val]
  · intro r hr hn
    change r ∈ a.primitive ∪ newPrimitive a D L at hr
    obtain ⟨w,he⟩ := hr.resolve_left hn
    change (D.h w.val w.property,L w) = r at he
    rw [← congrArg Prod.snd he]
    exact hfresh w
  · intro r hr hn
    exact False.elim (hn hr)

/-- Exact set-step interface, with all new-record cardinal bounds supplied. -/
theorem Stage.setStep_of_extension
    (hseeds : D.seeds = a.seeds)
    (hW : #{w : a.P // D.active w} < R0.splittingNumber)
    (L : {w : a.P // D.active w} → Label)
    (hL : ∀ w, (L w).Carries E (a.M.repr w.val ⁻¹' range D.g.repr))
    (hfresh : ∀ w, L w ∉ a.labels)
    (X : Set ℕ) (hX : AlmostSubset (range D.g.repr) X) :
    ∃ b : Stage E, a.SetStep b X ∧
      b.seeds = a.seeds ∧ b.small = a.small ∧
      (Cardinal.mk ↥(b.primitive \ a.primitive)) ≤ #{w : a.P // D.active w} := by
  let b := Stage.setExtension a D hseeds hW L hL hfresh
  refine ⟨b,⟨Stage.setExtension_extends a D hseeds hW L hL hfresh,
    D.g,extension_contains_g D,?_,hX⟩,rfl,rfl,?_⟩
  · intro hg
    exact extension_g_not_old D ⟨D.g,hg⟩ rfl
  · have sub : b.primitive \ a.primitive ⊆ newPrimitive a D L := by
      intro r hr
      exact hr.1.resolve_left hr.2
    exact (mk_le_mk_of_subset sub).trans mk_range_le

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
