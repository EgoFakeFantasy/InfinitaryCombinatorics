import InfinitaryCombinatorics.MAD.ModuloSupportBorel
import InfinitaryCombinatorics.Invariants.Category

/-! A countable family of possible supports gives local finite bounds
on a dense open set. The exceptional set is meagre without any Baire
assumption. The last theorem shows why local constancy can fail. -/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal TopologicalSpace
universe u
variable {P : Type u} [TopologicalSpace P] {d : P → ℕ → Bool}
  {J : SetIdeal ℕ} {A D : Set (Set ℕ)} {U : Set P}

/-- Points admitting one finite bound throughout a neighborhood. -/
def finiteSupportRegion (J : SetIdeal ℕ) (A D : Set (Set ℕ)) (d : P → ℕ → Bool) : Set P :=
  {p | ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ D ∧
    ∀ q ∈ V, supportMod J A {n | d q n = true} ⊆ F}

theorem isOpen_finiteSupportRegion : IsOpen (finiteSupportRegion J A D d) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨V,ho,hp,h⟩
  exact ⟨V,fun _ hq => ⟨V,ho,hq,h⟩,ho,hp⟩

private theorem closed_boundary_meagre {C : Set P} (hc : IsClosed C) :
    IsMeagre (C ∩ (interior C)ᶜ) := by
  apply IsNowhereDense.isMeagre
  have op : IsOpen (C ∩ (interior C)ᶜ)ᶜ :=
    (hc.inter isOpen_interior.isClosed_compl).isOpen_compl
  have dense : Dense (C ∩ (interior C)ᶜ)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro V hop hne
    by_cases sub : V ⊆ C
    · obtain ⟨p,hp⟩ := hne
      exact ⟨p,hp,fun h => h.2 (interior_maximal sub hop hp)⟩
    · obtain ⟨p,hp,out⟩ := not_subset.mp sub
      exact ⟨p,hp,fun h => out h.1⟩
  exact (isClosed_isNowhereDense_iff_compl.mpr ⟨op,dense⟩).2

/-- Every generated-small value whose support lies in D is covered by
one of countably many closed sets. On the interior of such a set its
finite support bound works uniformly, including for nearby parameters. -/
theorem ADMod.supportMod_exceptional_isMeagre (ha : ADMod J A) (hj : FSigma J)
    (hd : Continuous d) (hc : D.Countable) (hDA : D ⊆ A) :
    IsMeagre {p | (generatedMod J A).Small (fun n => d p n = true) ∧
      supportMod J A {n | d p n = true} ⊆ D ∧ p ∉ finiteSupportRegion J A D d} := by
  let I := {F : Set (Set ℕ) | F.Finite ∧ F ⊆ D}
  let _ : Countable I := (countable_ofPred_finite_subset hc).to_subtype
  choose C closed eq using fun F : I => small_trace_isFσ hj hd (⋃₀ F.val)ᶜ
  have small : IsMeagre (⋃ F : I, ⋃ k, C F k ∩ (interior (C F k))ᶜ) :=
    isMeagre_iUnion fun F => isMeagre_iUnion fun k => closed_boundary_meagre (closed F k)
  apply IsMeagre.mono _ small
  rintro p ⟨hp,sub,bad⟩
  let F : I := ⟨supportMod J A {n | d p n = true},
    ha.supportMod_finite (s := {n | d p n = true}) hp,sub⟩
  have mem : p ∈ ⋃ k, C F k := by
    rw [← eq]
    exact ha.supportMod_covers (s := {n | d p n = true}) hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp mem
  refine mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨k,hk,fun hi => bad ?_⟩⟩
  refine ⟨interior (C F k),isOpen_interior,hi,F.val,F.property.1,F.property.2,fun q hq => ?_⟩
  apply ha.supportMod_subset_of_small F.property.1 (F.property.2.trans hDA)
  have mq : q ∈ ⋃ k, C F k := mem_iUnion.mpr ⟨k,interior_subset hq⟩
  rw [← eq] at mq
  exact mq

section Baire
variable [BaireSpace P]

/-- The countable bound and the smallness assumption need only hold on
the prescribed open set. The whole AD family may be uncountable. -/
theorem ADMod.exists_open_finite_support (ha : ADMod J A) (hj : FSigma J)
    (hd : Continuous d) (ho : IsOpen U) (hne : U.Nonempty)
    (hs : ∀ p ∈ U, (generatedMod J A).Small (fun n => d p n = true))
    (hc : D.Countable) (hDA : D ⊆ A)
    (hb : ∀ p ∈ U, supportMod J A {n | d p n = true} ⊆ D) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ D ∧
      ∀ p ∈ V, supportMod J A {n | d p n = true} ⊆ F := by
  by_contra bad
  apply not_isMeagre_of_isOpen ho hne
  apply IsMeagre.mono _ (ha.supportMod_exceptional_isMeagre hj hd hc hDA)
  intro p hp
  refine ⟨hs p hp,hb p hp,?_⟩
  rintro ⟨V,hv,hm,F,hf,sub,bd⟩
  exact bad ⟨U ∩ V,inter_subset_left,ho.inter hv,⟨p,hp,hm⟩,
    F,hf,sub,fun q hq => bd q hq.2⟩

theorem ADMod.dense_finiteSupportRegion (ha : ADMod J A) (hj : FSigma J)
    (hd : Continuous d) (hs : ∀ p, (generatedMod J A).Small (fun n => d p n = true))
    (hc : D.Countable) (hDA : D ⊆ A)
    (hb : ∀ p, supportMod J A {n | d p n = true} ⊆ D) :
    Dense (finiteSupportRegion J A D d) := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨V,sub,hv,⟨p,hp⟩,bound⟩ := ha.exists_open_finite_support hj hd ho hne
    (fun p _ => hs p) hc hDA (fun p _ => hb p)
  exact ⟨p,sub hp,V,hv,hp,bound⟩

/-- If every nonempty open subpiece sees infinitely many members, the
union of supports on the original open set must be uncountable. -/
theorem ADMod.uncountable_supportMod_of_no_finite_bound (ha : ADMod J A) (hj : FSigma J)
    (hd : Continuous d) (ho : IsOpen U) (hne : U.Nonempty)
    (hs : ∀ p ∈ U, (generatedMod J A).Small (fun n => d p n = true))
    (big : ∀ V ⊆ U, IsOpen V → V.Nonempty →
      (⋃ p ∈ V, supportMod J A {n | d p n = true}).Infinite) :
    ¬ (⋃ p ∈ U, supportMod J A {n | d p n = true}).Countable := by
  intro hc
  have sub : (⋃ p ∈ U, supportMod J A {n | d p n = true}) ⊆ A := by
    intro a ha'
    obtain ⟨_,_,hit⟩ := mem_iUnion₂.mp ha'
    exact hit.1
  obtain ⟨V,hvu,hv,ne,F,hf,_,bd⟩ := ha.exists_open_finite_support hj hd ho hne hs hc sub
    (fun p hp _ hit => mem_iUnion₂.mpr ⟨p,hp,hit⟩)
  apply big V hvu hv ne
  apply hf.subset
  intro a hm
  obtain ⟨p,hp,hit⟩ := mem_iUnion₂.mp hm
  exact bd p hp hit

end Baire

/-- The hit test for one member may fail to be locally constant.
Intersect the input with a fixed member. Every
cylinder admits both an eventually false and an eventually true input. -/
theorem ADMod.supportMod_nowhere_constant_example (ha : ADMod J A)
    (hj : Admissible J) {a : Set ℕ} (hm : a ∈ A) :
    ∃ f : (ℕ → Bool) → ℕ → Bool, Continuous f ∧
      (∀ p, (generatedMod J A).Small (fun n => f p n = true)) ∧
      (∀ p, supportMod J A {n | f p n = true} ⊆ {a}) ∧
      ∀ V : Set (ℕ → Bool), IsOpen V → V.Nonempty →
        ∃ p ∈ V, ∃ q ∈ V, supportMod J A {n | f p n = true} ≠
          supportMod J A {n | f q n = true} := by
  classical
  let f (p : ℕ → Bool) (n : ℕ) := if n ∈ a then p n else false
  have sub (p) : {n | f p n = true} ⊆ a := by
    intro n hn
    by_contra h
    have eq : f p n = true := hn
    simp [f,h] at eq
  refine ⟨f,?_,fun p => ?_,fun p => ?_,fun V ho hne => ?_⟩
  · apply continuous_pi
    intro n
    by_cases hn : n ∈ a
    · simp only [f,ite_eq_left hn]
      exact continuous_apply n
    · simp only [f,ite_eq_right hn]
      exact continuous_const
  · exact (generatedMod J A).subset_small (generatedMod_mem J hm) fun _ h => sub p h
  · apply ha.supportMod_subset_of_small (finite_singleton a) (singleton_subset_iff.mpr hm)
    exact J.subset_small J.empty_small fun _ h => h.2 ⟨a,mem_singleton a,sub p h.1⟩
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨k,hk⟩ := Invariants.Cichon.cylinder_inside ho hx
    let fill (b : Bool) (n : ℕ) := if n < k then x n else b
    have mem (b) : fill b ∈ V := hk fun _ hn => ite_eq_left hn
    have small : J.Small (· ∈ ({n | f (fill false) n = true} ∩ a : Set ℕ)) := by
      apply hj.finite_small
      apply (finite_lt_nat k).subset
      rintro n ⟨he,hn⟩
      change n < k
      by_contra h
      have eq : f (fill false) n = true := he
      simp [f,fill,hn,h] at eq
    have hit : a ∈ supportMod J A {n | f (fill true) n = true} := by
      refine ⟨hm,fun hs => ha.1 _ hm ?_⟩
      apply J.subset_small (J.union_small (hj.finite_small (finite_lt_nat k)) hs)
      intro n hn
      by_cases l : n < k
      · exact Or.inl l
      exact Or.inr ⟨by simp [f,fill,hn,not_lt.mp l],hn⟩
    refine ⟨_,mem false,_,mem true,fun eq => ?_⟩
    rw [← eq] at hit
    exact hit.2 small

end InfinitaryCombinatorics.MADTheory
