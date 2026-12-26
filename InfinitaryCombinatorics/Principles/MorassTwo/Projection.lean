import InfinitaryCombinatorics.Principles.MorassTwo.Stages

/-! # The diagram of level coordinates

The successor covering law for the projection follows from the left
and right branches. It is not an additional covering assumption at a
nonlimit stage. The normalization of the first level is kept explicit.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal Embedding
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b : X}

theorem Amalgamation.has_left [WellFoundedLT X]
    {F : Set (Embedding M a b)} (h : Amalgamation F) (n : (M.L b).Nonempty) :
    ∃ f ∈ F, Embedding.FixedBelow f a := by
  obtain ⟨y,hy⟩ := n
  obtain ⟨x,_,_,t,ht,_⟩ := M.ancestor h.grows hy
  let e := Arrow.ofMap h.grows ht
  exact ⟨_,h.left ⟨⟨e,rfl,rfl⟩,rfl⟩,left_fixed _ _ _⟩

namespace Stages
variable (S : Stages M A)
variable [WellFoundedLT X]

/-- The upper diagram, forgetting the point and arrow actions but
keeping the same family witnesses. -/
def projection (rows : ∀ j, (M.L (S.θ j)).Nonempty) : MorassDiagram A X where
  L i := Iio (S.θ i)
  F i j := {l | i < j ∧ ∃ f ∈ S.F i j, Embedding.level f = l}
  maps := by
    rintro i j _ ⟨_,f,_,rfl⟩ x hx
    exact f.lt hx
  strict := by
    rintro i j _ ⟨_,f,_,rfl⟩
    exact f.strict.mono Iio_subset_Iic_self
  compose := by
    rintro i j k _ _ ij jk ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
    exact ⟨_,⟨ij.trans jk,_,S.compose ij jk hf hg,rfl⟩,fun _ h => then_level _ _ (le_of_lt h)⟩
  factor := by
    rintro i j k _ ij jk ⟨_,h,hh,rfl⟩
    obtain ⟨f,hf,g,hg,rfl⟩ := S.factor ij jk hh
    exact ⟨_,⟨ij,f,hf,rfl⟩,_,⟨jk,g,hg,rfl⟩,fun _ t => then_level _ _ (le_of_lt t)⟩
  successor := by
    intro i j ij
    obtain ⟨f,d,hf,e⟩ := S.successor ij
    refine ⟨f.level,⟨ij.1,f,e.symm ▸ mem_insert f _,rfl⟩,?_,?_⟩
    · intro x hx
      rcases lt_or_ge x d with l|m
      · exact .inl (hf.fixed.level x l)
      exact .inr (not_lt.mpr (hf.monotone_tail m (le_of_lt hx)))
    rintro _ ⟨_,g,hg,rfl⟩
    rw [e] at hg
    rcases mem_insert_iff.mp hg with rfl|⟨t,rfl⟩
    · exact .inr (fun _ _ => rfl)
    exact .inl (fun _ h => (left_fixed _ _ _).level _ h)
  directed := by
    rintro i k _ _ ik l ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
    obtain ⟨j,ij,jk,u,hu,p,hp,q,hq,rfl,rfl⟩ := S.directed ik l hf hg
    exact ⟨j,ij,jk,_,⟨jk,u,hu,rfl⟩,_,⟨ij,p,hp,rfl⟩,_,⟨ij,q,hq,rfl⟩,
      fun _ h => then_level _ _ (le_of_lt h),fun _ h => then_level _ _ (le_of_lt h)⟩
  cover := by
    intro i j y ij hy
    by_cases l : ∃ k, LastBefore k j
    · obtain ⟨k,kj⟩ := l
      have t := S.successor kj
      rcases lt_or_ge y (S.θ k) with u|u
      · obtain ⟨f,hf,e⟩ := t.has_left (rows _)
        exact ⟨k,kj.1,_,⟨kj.1,f,hf,rfl⟩,y,u,e.level _ u⟩
      obtain ⟨r,⟨hr,d,q⟩,_⟩ := t.unique_right
      obtain ⟨x,_,hx,e⟩ := q.preimage u hy
      exact ⟨k,kj.1,_,⟨kj.1,r,hr,rfl⟩,x,hx,e⟩
    obtain ⟨k,kj,f,hf,x,hx,e⟩ := S.level_cover ij l y hy
    exact ⟨k,kj,_,⟨kj,f,hf,rfl⟩,x,hx,e⟩

theorem projection_small (rows : ∀ j, (M.L (S.θ j)).Nonempty) (i j : A) :
    #((S.projection rows).restrictions i j) ≤ #(S.F i j) := by
  let g := fun t : S.F i j => fun x : Iio (S.θ i) => t.val.level x.val
  have sub : (S.projection rows).restrictions i j ⊆ range g := by
    rintro _ ⟨_,⟨_,f,hf,rfl⟩,rfl⟩
    exact ⟨⟨f,hf⟩,rfl⟩
  exact (mk_le_mk_of_subset sub).trans mk_range_le

variable [WellFoundedLT A] [WellFoundedLT Y] [OrderBot X] [OrderTop X] [OrderTop A]
variable {S} {κ : Cardinal.{u}}

namespace Simplified

theorem rows (h : S.Simplified κ) (i : X) : (M.L i).Nonempty := by
  rcases (le_top (a := i)).eq_or_lt with e|l
  · subst i
    have m : #(M.L ⊤) = Order.succ (Order.succ κ) :=
      (congrArg Ordinal.card h.lower.terminal).trans (card_ord _)
    exact nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      (ne_of_gt ((bot_lt_of_lt (Order.lt_succ (Order.succ κ))).trans_eq m.symm)))
  exact (h.lower.narrow i l).1

theorem positive (h : S.Simplified κ) (i : A) : (Iio (S.θ i)).Nonempty := by
  rcases (le_top (a := i)).eq_or_lt with e|l
  · rw [e,h.top]
    have m : #(Iio (⊤ : X)) = Order.succ κ :=
      (congrArg Ordinal.card h.lower.height).trans (card_ord _)
    exact nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      (ne_of_gt ((bot_lt_of_lt (Order.lt_succ κ)).trans_eq m.symm)))
  exact (h.narrow i l).1

theorem ancestor (h : S.Simplified κ) {i j : A} (ij : i < j) {x : X} (hx : x < S.θ j) :
    ∃ f ∈ S.F i j, ∃ y < S.θ i, Embedding.level f y = x := by
  obtain ⟨y,_,hy,_,⟨_,f,hf,rfl⟩,e⟩ :=
    (S.projection (fun k => h.rows _)).ancestor ij (show x ∈ Iio (S.θ j) from hx)
  exact ⟨f,hf,y,hy,e⟩

theorem nonempty (h : S.Simplified κ) {i j : A} (ij : i < j) : (S.F i j).Nonempty := by
  obtain ⟨x,hx⟩ := h.positive j
  obtain ⟨f,hf,_⟩ := h.ancestor ij hx
  exact ⟨f,hf⟩

/-- A singleton first level gives the precise existing gap-one interface. -/
theorem projection_simplified [OrderBot A] (h : S.Simplified κ)
    (root : ∃ x, Iio (S.θ ⊥) = {x}) :
    (S.projection (fun _ => h.rows _)).Simplified κ := by
  refine ⟨h.regular,h.uncountable,h.height,fun i => IsLowerSet.Iio (S.θ i),root,
    h.terminal.1,h.narrow,fun i j ij hj => (S.projection_small _ i j).trans_lt
      (h.small i j ij hj),?_⟩
  intro i j step
  have u := S.successor step
  obtain ⟨f,hf,fix⟩ := u.has_left (h.rows _)
  obtain ⟨r,⟨hr,d,q⟩,_⟩ := u.unique_right
  refine ⟨⟨f.level,⟨step.1,f,hf,rfl⟩,fun _ hx => fix.level _ hx⟩,
    r.level,⟨step.1,r,hr,rfl⟩,d,q.lt,fun _ hx => q.fixed.level _ hx,?_⟩
  exact not_lt.mpr q.jump.ge

end Simplified
end Stages
end InfinitaryCombinatorics.MorassTwo
