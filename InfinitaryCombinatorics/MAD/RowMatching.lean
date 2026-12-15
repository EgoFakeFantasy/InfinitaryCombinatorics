import InfinitaryCombinatorics.MAD.PsiGrouping

/-!
# Pairing continuum-sized sets of rows

Hrušák–García Ferreira, Lemma 5.7. Rather than treating partitioners
and real functions separately, request a pair for any two sets of
naturals meeting continuum many of the original rows infinitely.
No regularity of the continuum is used.
-/
namespace InfinitaryCombinatorics.MADTheory.Grouping
open Set Cardinal

private theorem representatives {X T : Type} [Nonempty T] (w : #T ≤ 𝔠)
    (U : T → Set X) (many : ∀ i, 𝔠 ≤ #(U i)) :
    ∃ f : T → X, Function.Injective f ∧ ∀ i, f i ∈ U i := by
  classical
  obtain ⟨r,hr⟩ := continuum_schedule T w
  have pick (i : CIndex) (p : Iio i → X) : ∃ x ∈ U (r i), x ∉ range p := by
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    exact not_subset.mp fun h => (lt_irrefl _) ((many (r i)).trans_lt
      ((mk_le_mk_of_subset h).trans_lt (mk_range_le.trans_lt hi)))
  let b : CIndex → X := wellFounded_lt.fix fun i v =>
    (pick i (fun j => v j.val j.property)).choose
  have spec (i : CIndex) : b i ∈ U (r i) ∧ b i ∉ range (fun j : Iio i => b j.val) := by
    have h : b i = (pick i (fun j => b j.val)).choose := WellFounded.fix_eq _ _ _
    rw [h]
    exact (pick i (fun j => b j.val)).choose_spec
  have inj : Function.Injective b := by
    intro i j he
    rcases lt_trichotomy i j with l|e|l
    · exact ((spec j).2 ⟨⟨i,l⟩,he⟩).elim
    · exact e
    exact ((spec i).2 ⟨⟨j,l⟩,he.symm⟩).elim
  choose u hu using hr
  refine ⟨b ∘ u,inj.comp (show Function.Injective u from fun _ _ h => by simpa only [hu] using congrArg r h),?_⟩
  intro i
  simpa only [Function.comp_apply,hu] using (spec (u i)).1

variable {A : Set (Set ℕ)}

/-- The old rows that meet the test infinitely. -/
def support (A : Set (Set ℕ)) (s : Set ℕ) := {a : A | (s ∩ a.val).Infinite}

/-- A pair of heavy tests must meet one and the same new row infinitely. -/
def Meets (A B : Set (Set ℕ)) :=
  ∀ s t : Set ℕ, 𝔠 ≤ #(support A s) → 𝔠 ≤ #(support A t) →
    ∃ b ∈ B, (s ∩ b).Infinite ∧ (t ∩ b).Infinite

abbrev Tests := Set ℕ × Set ℕ

/-- A single grouping works for all tests at once. -/
theorem binary_matching :
    ∃ q : A → Tests ⊕ A, Binary q ∧ Meets A (family q) := by
  classical
  by_cases large : 𝔠 ≤ #A
  · let src (s : Set ℕ) : Set A := if 𝔠 ≤ #(support A s) then support A s else univ
    have many (s) : 𝔠 ≤ #(src s) := by
      unfold src
      split
      · assumption
      simpa only [mk_univ] using large
    let U (i : Tests × Bool) := src (if i.2 then i.1.2 else i.1.1)
    have wc : #(Tests × Bool) ≤ 𝔠 := by
      have e : #Tests = 𝔠 := by
        rw [Tests,mk_prod,mk_set_nat,lift_id,mul_eq_self aleph0_le_continuum]
      simp only [mk_prod,e,mk_bool,lift_id,mul_two,add_eq_self aleph0_le_continuum,le_refl]
    obtain ⟨v,iv,hv⟩ := representatives wc U (fun i => many _)
    let q : A → Tests ⊕ A := fun x => if h : x ∈ range v then .inl h.choose.1 else .inr x
    have tag (k) : q (v k) = .inl k.1 := by
      have m : v k ∈ range v := mem_range_self _
      simp only [q,dif_pos m,iv m.choose_spec]
    have l (p : Tests) (x : A) (e : q x = .inl p) :
        x = v (p,false) ∨ x = v (p,true) := by
      by_cases h : x ∈ range v
      · obtain ⟨⟨i,b⟩,rfl⟩ := h
        have h' := Sum.inl.inj ((tag (i,b)).symm.trans e)
        change i = p at h'
        subst i
        cases b <;> simp
      unfold q at e
      rw [dif_neg h] at e
      contradiction
    have r (a x : A) (e : q x = .inr a) : x = a := by
      by_cases h : x ∈ range v
      · obtain ⟨i,rfl⟩ := h
        cases (tag i).symm.trans e
      simpa only [q,dif_neg h,Sum.inr.injEq] using e
    refine ⟨q,?_,?_⟩
    · rintro (p|a) x hx
      · rcases l p x hx with e | e
        · exact ⟨v (p,true),fun w hw => (l p w hw).imp_left fun hw' => hw'.trans e.symm⟩
        exact ⟨v (p,false),fun w hw => (l p w hw).symm.imp_left fun hw' => hw'.trans e.symm⟩
      exact ⟨x,fun w hw => Or.inl ((r a w hw).trans (r a x hx).symm)⟩
    intro s t hs ht
    let x := v ((s,t),false)
    let y := v ((s,t),true)
    have ex : q x = q y := (tag ((s,t),false)).trans (tag ((s,t),true)).symm
    have hy : y.val ⊆ block q (q x) := by rw [ex]; exact row_subset q y
    have hx : x ∈ support A s := by simpa [U,src,hs,x] using (hv ((s,t),false))
    have hp : y ∈ support A t := by simpa [U,src,ht,y] using (hv ((s,t),true))
    exact ⟨_,(parent q x).property,Set.Infinite.mono (inter_subset_inter Subset.rfl
      (row_subset q x)) hx,Set.Infinite.mono (inter_subset_inter Subset.rfl hy) hp⟩
  refine ⟨Sum.inr,?_,?_⟩
  · rintro _ a rfl
    exact ⟨a,fun w e => Or.inl (Sum.inr.inj e)⟩
  intro s _ hs
  exact (large (hs.trans (mk_set_le _))).elim

end InfinitaryCombinatorics.MADTheory.Grouping
