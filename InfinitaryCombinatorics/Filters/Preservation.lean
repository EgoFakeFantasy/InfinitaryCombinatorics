import InfinitaryCombinatorics.Filters.Operations

/-! Preservation under reductions and a separation on the Fubini square. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set
universe u
variable {X Y : Type u} {J : SetIdeal X} {K : SetIdeal Y}

theorem RudinKeisler.pFilter (h : RudinKeisler J K) (hp : PFilter (dual K)) :
    PFilter (dual J) := by
  obtain ⟨f,rfl⟩ := h
  intro s hs
  obtain ⟨a,ha,he⟩ := hp (fun i => f ⁻¹' s i) hs
  refine ⟨f '' a,show f ⁻¹' (f '' a) ∈ dual K from
    Filter.mem_of_superset ha (subset_preimage_image f a),fun i => ?_⟩
  apply ((he i).image f).subset
  rintro _ ⟨⟨y,hy,rfl⟩,hn⟩
  exact ⟨y,⟨hy,hn⟩,rfl⟩

theorem RudinKeisler.pIdeal (h : RudinKeisler J K) (hp : PIdeal K) :
    PIdeal J := (pIdeal_iff _).mpr (h.pFilter ((pIdeal_iff _).mp hp))

theorem RudinBlass.qFilter {A B : SetIdeal ℕ} (h : RudinBlass A B)
    (hq : QFilter (dual B)) : QFilter (dual A) := by
  obtain ⟨f,hf,rfl⟩ := h
  intro g hg
  obtain ⟨a,ha,hi⟩ := hq (g ∘ f) (hg.comp hf)
  refine ⟨f '' a,show f ⁻¹' (f '' a) ∈ dual B from
    Filter.mem_of_superset ha (subset_preimage_image f a),?_⟩
  rintro _ ⟨i,hi',rfl⟩ _ ⟨j,hj,rfl⟩ he
  exact congrArg f (hi hi' hj he)

theorem RudinKeisler.selective {A B : SetIdeal ℕ} (h : RudinKeisler A B)
    (hp : Selective (dual B)) : Selective (dual A) := by
  obtain ⟨f,rfl⟩ := h
  intro g
  obtain ⟨a,ha,he⟩ := hp (g ∘ f)
  refine ⟨f '' a,show f ⁻¹' (f '' a) ∈ dual B from
    Filter.mem_of_superset ha (subset_preimage_image f a),?_⟩
  rcases he with ⟨n,hn⟩|hi
  · exact Or.inl ⟨n,forall_mem_image.mpr hn⟩
  · right
    rintro _ ⟨i,hi',rfl⟩ _ ⟨j,hj,rfl⟩ he
    exact congrArg f (hi hi' hj he)

open PcfProject.Ideal

theorem finite_pIdeal : PIdeal (finiteSet X) := by
  intro s hs
  exact ⟨∅,finite_empty,fun i => (show (s i).Finite from hs i).subset diff_subset⟩

theorem finiteSquare_tall : Tall (product (finiteSet X) (finiteSet Y)) := by
  intro s hs
  by_cases h : ∀ x, {y | (x,y) ∈ s}.Finite
  · refine ⟨s,Subset.rfl,hs,?_⟩
    rw [product_small]
    exact finite_empty.subset fun x hx => hx (h x)
  · push Not at h
    obtain ⟨x,hx⟩ := h
    let a := {y | (x,y) ∈ s}
    have hi : Function.Injective (Prod.mk x : Y → X × Y) :=
      fun _ _ e => congrArg Prod.snd e
    refine ⟨Prod.mk x '' a,image_subset_iff.mpr (Subset.rfl),hx.image hi.injOn,?_⟩
    rw [product_small]
    apply (finite_singleton x).subset
    intro z hz
    by_contra hn
    apply hz
    apply finite_empty.subset
    rintro y ⟨w,hw,hwe⟩
    exact hn (congrArg Prod.fst hwe.symm)

/-- All rows are small. An almost upper bound for them would have a
cofinite section on every row. This works for any admissible factors. -/
theorem product_not_pIdeal {A B : SetIdeal ℕ} (ha : Admissible A) (hb : Admissible B) :
    ¬ PIdeal (product A B) := by
  intro hp
  let row (i : ℕ) := {p : ℕ × ℕ | p.1 = i}
  have small (i) : (product A B).Small (· ∈ row i) := by
    rw [product_small]
    apply A.subset_small (ha.2 i)
    intro x hx
    by_contra hn
    exact hx (B.subset_small B.empty_small (fun _ h => hn h))
  obtain ⟨s,hs,he⟩ := hp row small
  rw [product_small] at hs
  apply ha.1
  apply A.subset_small hs
  intro i _ hi
  have hf : {y | (i,y) ∉ s}.Finite := by
    apply ((he i).image Prod.snd).subset
    exact fun y hy => ⟨(i,y),⟨rfl,hy⟩,rfl⟩
  exact hb.1 (B.subset_small (B.union_small hi (hb.finite_small hf))
    (fun y _ => em ((i,y) ∈ s)))

theorem finiteSquare_not_pIdeal : ¬ PIdeal (product (finiteSet ℕ) (finiteSet ℕ)) := by
  have h : Admissible (finiteSet ℕ) := ⟨finiteSet_isProper,fun _ => finite_singleton _⟩
  exact product_not_pIdeal h h

end InfinitaryCombinatorics.SetIdeal
