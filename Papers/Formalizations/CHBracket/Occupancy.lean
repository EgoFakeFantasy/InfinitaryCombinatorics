import Formalizations.CHBracket.Varying

/-!
# Making eventual use of each coordinate a clopen decision

An address at which a coordinate never appears may be a limit of
addresses at which it begins to appear quite late. A preliminary
fusion removes this issue for both coordinates and collapse slots.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

open Plan
variable [OrderBot Λ] [WellFoundedLT Λ]

theorem thin_open {I : Type} [Countable I] (p : Full D) (U : I → Set (A Λ))
    (op : ∀ i, IsOpen (U i)) :
    ∃ q, ∃ l : q ≤ p, ∀ i, Flat (fun x => pull l x ∈ U i) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let R (n : ℕ) (r : Full D) := ∀ i, f i = n → ∀ x y, r.f x ∈ U i ↔ r.f y ∈ U i
  have down (n r t) (k : t ≤ r) (h : R n r) : R n t := by
    intro i e x y
    simpa only [apply_pull] using h i e (pull k x) (pull k y)
  have dense (n r) (_ : r ≤ (⊤ : Full D)) : ∃ t ≤ r, R n t := by
    by_cases e : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := e
      by_cases some : ∃ x, r.f x ∈ U i
      · obtain ⟨x,h⟩ := some
        obtain ⟨t,k,v⟩ := cell_inside ((op i).mem_nhds h)
        exact ⟨t,k,fun j e x y => by rw [hf e]; exact iff_of_true (v x) (v y)⟩
      push Not at some
      exact ⟨r,le_rfl,fun j e x y => by rw [hf e]; exact iff_of_false (some x) (some y)⟩
    exact ⟨r,le_rfl,fun i eq => (e ⟨i,eq⟩).elim⟩
  obtain ⟨r,_,S,_,h⟩ := continuous_decisions ⊤ R down dense
  let l := p.refine_le r.small (fun _ _ => WithTop.coe_lt_top _) r.chart r.fixed
  have eq (x) : pull l x = r.f x := p.chart.inj (apply_pull l x)
  refine ⟨_,l,fun i x => ?_⟩
  filter_upwards [cell_flat r (S (f i)) (f i) x] with y e
  have k := h (f i) x i rfl (untag (S (f i)) (f i) y) (untag (S (f i)) (f i) x)
  rw [cell_center] at k
  rw [← e,cell_center] at k
  rw [eq,eq]
  exact propext k

theorem thin_union {I J : Type} [Countable I] (p : Full D) (f : I → A Λ → Set J)
    (h : ∀ i, Flat (f i)) (ct : ∀ i x, (f i x).Countable) :
    ∃ q, ∃ l : q ≤ p, ∀ j, Flat (fun x => ∃ i, j ∈ f i (pull l x)) := by
  let W := ⋃ i, ⋃ x, f i x
  have small : W.Countable := countable_iUnion fun i => (h i).countable_union (ct i)
  have : Countable W := small.to_subtype
  let U (j : W) := {x | ∃ i, j.val ∈ f i x}
  have op (j) : IsOpen (U j) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨i,e⟩
    exact (h i x).mono fun y eq => ⟨i,eq.symm ▸ e⟩
  obtain ⟨q,l,u⟩ := thin_open p U op
  refine ⟨q,l,fun j => ?_⟩
  by_cases t : j ∈ W
  · exact u ⟨j,t⟩
  have miss (x) : ¬ ∃ i, j ∈ f i x := by
    rintro ⟨i,k⟩
    exact t (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨x,k⟩⟩)
  exact fun x => Eventually.of_forall fun y => propext (iff_of_false (miss _) (miss _))

theorem stabilize {I : Type} [Countable I] (p : Full D) {F : I → A Λ → Full E}
    (h : ∀ i, Varying (F i)) :
    ∃ q, ∃ l : q ≤ p,
      (∀ v, Flat (fun x => ∃ i, v ∈ (F i (pull l x)).supp)) ∧
      ∀ j, Flat (fun x => ∃ i, j ∈ (F i (pull l x)).dom) := by
  obtain ⟨r,u,a⟩ := thin_union p (fun i x => (F i x).supp)
    (fun i => (h i).supp) (fun _ _ => Plan.small _)
  obtain ⟨q,k,b⟩ := thin_union r (fun i x => (F i (pull u x)).dom)
    (fun i => (h i).dom.comp (tri_pull u).cont) (fun _ _ => Plan.count _)
  refine ⟨q,k.trans u,?_⟩
  simp only [pull_comp k u]
  exact ⟨fun v => (a v).comp (tri_pull k).cont,b⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
