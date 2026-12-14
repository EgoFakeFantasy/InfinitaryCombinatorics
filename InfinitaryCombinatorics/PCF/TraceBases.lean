import InfinitaryCombinatorics.PCF.ClubGuess
import InfinitaryCombinatorics.PCF.Covering
import InfinitaryCombinatorics.Forcing.ChainCondition

/-!
# Small bases for traces of principal filters

Abraham–Magidor, Cardinal Arithmetic, Definition 8.24 and Lemma 8.28.
The precise closure property used from an elementary chain is isolated
as a property of sets of Boolean elements.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {D : Set B} {σ θ : Cardinal.{u}}

/-- Every principal filter, traced on D, has a downward cofinal
subfamily of size at most θ. The trace may be empty. -/
def TraceBasis (D : Set B) (θ : Cardinal.{u}) : Prop :=
  ∀ x : B, ∃ F : Set B, #F ≤ θ ∧ F ⊆ D ∧ (∀ a ∈ F, x ≤ a) ∧
    ∀ d ∈ D, x ≤ d → ∃ a ∈ F, a ≤ d

/-- A σ-subset of D has a σ-subset all of whose submeets belong to D. -/
def MeetRich (D : Set B) (σ : Cardinal.{u}) : Prop :=
  ∀ A ⊆ D, #A = σ → ∃ P ⊆ A, #P = σ ∧ ∀ T ⊆ P, sInf T ∈ D

theorem MeetRich.trace (hd : MeetRich D σ) (hcc : ChainCondition σ B)
    (hθ : ∀ κ < σ, 2 ^ κ ≤ θ) : TraceBasis D θ := by
  classical
  intro x
  by_contra hn
  let V := {d : B // d ∈ D ∧ x ≤ d}
  have step (i : Point σ) (v : Iio i → V) :
      ∃ a : V, ∀ T ⊆ range (fun t => (v t).val), sInf T ∈ D → ¬ sInf T ≤ a.val := by
    by_contra bad
    let A := range (fun t => (v t).val)
    let F := (sInf '' 𝒫 A) ∩ D
    have hA : #A < σ := mk_range_le.trans_lt (initial_small i)
    refine hn ⟨F,(mk_le_mk_of_subset inter_subset_left).trans (mk_image_le.trans
      ((mk_powerset A).trans_le (hθ _ hA))),inter_subset_right,?_,?_⟩
    · rintro _ ⟨⟨T,hT,rfl⟩,_⟩
      refine le_sInf fun d hd => ?_
      obtain ⟨t,rfl⟩ := (show T ⊆ A from hT) hd
      exact (v t).property.2
    · intro d hd hx
      by_contra hb
      exact bad ⟨⟨d,hd,hx⟩,fun T ht hm he => hb ⟨_,⟨mem_image_of_mem sInf ht,hm⟩,he⟩⟩
  let a : Point σ → V := wellFounded_lt.fix fun i v => (step i (fun j => v j.val j.property)).choose
  let f (i : Point σ) := (a i).val
  have hstep (i : Point σ) (T : Set B) (ht : T ⊆ f '' Iio i) (hd : sInf T ∈ D) :
      ¬ sInf T ≤ f i := by
    have he : a i = (step i (fun j => a j.val)).choose := WellFounded.fix_eq _ _ _
    unfold f
    rw [he]
    refine (step _ _).choose_spec T ?_ hd
    intro u hu
    obtain ⟨j,hj,rfl⟩ := ht hu
    exact ⟨⟨j,hj⟩,rfl⟩
  have hne {i j} (h : i < j) : f i ≠ f j := by
    have h := hstep j {f i} (singleton_subset_iff.mpr (mem_image_of_mem f h))
      (by rw [sInf_singleton]; exact (a i).property.1)
    rw [sInf_singleton] at h
    exact fun e => h e.le
  have hi : Function.Injective f := fun i j h => le_antisymm
    (le_of_not_gt fun h' => hne h' h.symm) (le_of_not_gt fun h' => hne h' h)
  obtain ⟨P,hp,hP,hc⟩ := hd (range f) (forall_mem_range.mpr fun i => (a i).property.1)
    ((mk_range_eq _ hi).trans (mk_ord_toType _))
  let J := f ⁻¹' P
  have hj : #J = σ := by
    rw [← mk_image_eq hi, image_preimage_eq_of_subset hp,hP]
  let T (i : J) := P ∩ f '' Iio i.val
  let d (i : J) := sInf (T i) ⊓ (f i.val)ᶜ
  have hnz (i : J) : d i ≠ ⊥ := fun h => hstep i.val (T i) inter_subset_right
    (hc _ inter_subset_left) (disjoint_compl_right_iff.mp (disjoint_iff.mpr h))
  have hdis (i j : J) (h : i < j) : d i ⊓ d j = ⊥ := by
    have hle : d j ≤ f i.val := inf_le_left.trans (sInf_le
      (show f i.val ∈ T j from ⟨i.property,mem_image_of_mem f h⟩))
    exact disjoint_iff.mp (disjoint_compl_left.mono inf_le_right hle)
  exact (hcc.indexed hnz (fun i j h => (lt_or_gt_of_ne h).elim
    (hdis i j) fun h' => (inf_comm _ _).trans (hdis j i h'))).ne hj

theorem TraceBasis.iUnion (ht : ℵ₀ ≤ θ) {F : I → Set B} (hi : #I ≤ θ)
    (h : ∀ i, TraceBasis (F i) θ) : TraceBasis (⋃ i, F i) θ := by
  intro x
  choose P hp hs hu he using fun i => h i x
  refine ⟨⋃ i, P i,?_,iUnion_mono hs,?_,?_⟩
  · rw [← sUnion_range]
    apply sUnion_size ht (mk_range_le.trans hi)
    exact forall_mem_range.mpr hp
  · intro d hd
    obtain ⟨i,hi⟩ := mem_iUnion.mp hd
    exact hu i d hi
  intro d hd hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hd
  obtain ⟨p,hp,hpd⟩ := he i d hi hx
  exact ⟨p,mem_iUnion.mpr ⟨i,hp⟩,hpd⟩

variable [LinearOrder I] {F : I → Set B}

theorem MeetRich.iUnion (hm : Monotone F) (hi : σ < Order.cof I)
    (h : ∀ i, MeetRich (F i) σ) : MeetRich (⋃ i, F i) σ := by
  intro A hA ha
  choose f hf using fun x : A => mem_iUnion.mp (hA x.property)
  have hn : ¬ IsCofinal (range f) := fun hc => hi.not_ge
    ((Order.cof_le hc).trans (mk_range_le.trans_eq ha))
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  refine (h i) A (fun x hx => hm (hi _ (mem_range_self ⟨x,hx⟩)).le (hf ⟨x,hx⟩)) ha
    |>.imp fun P hp => ⟨hp.1,hp.2.1,fun T ht => mem_iUnion.mpr ⟨i,hp.2.2 T ht⟩⟩

/-- No restriction on the cofinality of the chain. For a short
cofinal subsequence use all its bases; otherwise bound each σ-set. -/
theorem trace_of_chain (hm : Monotone F) (h : ∀ i, MeetRich (F i) σ)
    (hcc : ChainCondition σ B) (hs : ℵ₀ ≤ σ) (ht : σ ≤ θ) (hθ : ∀ κ < σ, 2 ^ κ ≤ θ) :
    TraceBasis (⋃ i, F i) θ := by
  rcases le_or_gt (Order.cof I) σ with hle|hlt
  · obtain ⟨C,hC,hc⟩ := Order.exists_cof_eq I
    have he : (⋃ i, F i) = ⋃ i : C, F i.val := by
      refine Subset.antisymm ?_ (iUnion_subset fun i => subset_iUnion F i.val)
      refine iUnion_subset fun i => ?_
      obtain ⟨t,ht,hlt⟩ := hC i
      exact (hm hlt).trans (subset_iUnion (fun j : C => F j.val) ⟨t,ht⟩)
    rw [he]
    exact TraceBasis.iUnion (hs.trans ht) (hc.trans_le (hle.trans ht))
      (fun i => (h i.val).trace hcc hθ)
  exact (MeetRich.iUnion hm hlt h).trace hcc hθ

end InfinitaryCombinatorics.PCF
