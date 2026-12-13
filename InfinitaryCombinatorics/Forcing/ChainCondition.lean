import InfinitaryCombinatorics.Forcing.Names

/-! Chain conditions on preorders and on Boolean names.
All elements of a forcing preorder are conditions. In a Boolean algebra
only nonzero elements are conditions. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P : Type u} [Preorder P]

def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q
def Centered (A : Set P) : Prop := ∀ F : Finset P, (F : Set P) ⊆ A → ∃ r, ∀ p ∈ F, r ≤ p
def Linked (A : Set P) : Prop := A.Pairwise Compatible

def SigmaCentered (P : Type u) [Preorder P] : Prop :=
  ∃ A : ℕ → Set P, (∀ n, Centered (A n)) ∧ ∀ p, ∃ n, p ∈ A n
def SigmaLinked (P : Type u) [Preorder P] : Prop :=
  ∃ A : ℕ → Set P, (∀ n, Linked (A n)) ∧ ∀ p, ∃ n, p ∈ A n
def Knaster (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, ¬ A.Countable → ∃ D ⊆ A, ¬ D.Countable ∧ Linked D
def CCC (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, A.Pairwise (fun p q => ¬ Compatible p q) → A.Countable

theorem Centered.linked {A : Set P} (h : Centered A) : Linked A := by
  classical
  intro p hp q hq _
  obtain ⟨r,hr⟩ := h {p,q} (by
    intro x hx
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq)
  exact ⟨r,hr p (by simp),hr q (by simp)⟩

theorem SigmaCentered.sigmaLinked (h : SigmaCentered P) : SigmaLinked P := by
  obtain ⟨A,ha,cov⟩ := h
  exact ⟨A,fun n => (ha n).linked,cov⟩

theorem SigmaLinked.knaster (h : SigmaLinked P) : Knaster P := by
  obtain ⟨A,ha,cov⟩ := h
  intro T ht
  have ex : ∃ n, ¬ (T ∩ A n).Countable := by
    by_contra! hn
    apply ht
    refine (countable_iUnion hn).mono (fun p hp => ?_)
    obtain ⟨n,hp'⟩ := cov p
    exact mem_iUnion.mpr ⟨n,hp,hp'⟩
  obtain ⟨n,hn⟩ := ex
  exact ⟨_,inter_subset_left,hn,(ha n).mono inter_subset_right⟩

theorem Knaster.ccc (h : Knaster P) : CCC P := by
  intro A anti
  by_contra n
  obtain ⟨D,sub,big,link⟩ := h A n
  refine big (Set.Subsingleton.countable (fun x hx y hy => ?_))
  exact Classical.byContradiction fun ne => anti (sub hx) (sub hy) ne (link hx hy ne)

variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- Any indexed antichain of positive elements has size below κ. -/
def ChainCondition (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ A : Set B, (∀ b ∈ A, b ≠ ⊥) → A.Pairwise (fun a b => a ⊓ b = ⊥) → #A < κ

theorem ChainCondition.indexed (h : ChainCondition κ B) {J : Type u} {v : J → B}
    (nz : ∀ j, v j ≠ ⊥) (dis : ∀ i j, i ≠ j → v i ⊓ v j = ⊥) : #J < κ := by
  have inj : Function.Injective v := by
    intro i j e
    by_contra n
    have := dis i j n
    rw [e,inf_idem] at this
    exact nz j this
  have eq : #(range v) = #J := by simpa only [lift_id] using mk_range_eq_of_injective inj
  rw [← eq]
  refine h _ (forall_mem_range.mpr nz) ?_
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  exact dis i j (fun e => ne (congrArg v e))

/-- Transfer ccc along a monotone map with positive dense range.
No order reflection is needed for this direction. -/
theorem CCC.transfer (h : CCC P) {e : P → B} (mono : Monotone e)
    (dense : DenseBasis (range e)) : ChainCondition ℵ₁ B := by
  intro A pos anti
  choose f hf using fun a : A => show ∃ p, e p ≤ a.val from by
    obtain ⟨_,⟨p,rfl⟩,l⟩ := dense.2 a.val (pos _ a.property)
    exact ⟨p,l⟩
  have incompatible (a b : A) (hab : a ≠ b) : ¬ Compatible (f a) (f b) := by
    rintro ⟨r,ra,rb⟩
    have l := le_inf ((mono ra).trans (hf a)) ((mono rb).trans (hf b))
    rw [anti a.property b.property (fun e => hab (Subtype.ext e))] at l
    exact dense.1 _ (mem_range_self r) (bot_unique l)
  have inj : Function.Injective f := fun a b e => Classical.byContradiction fun n =>
    incompatible a b n ⟨f a,le_rfl,e.le⟩
  have cnt : (range f).Countable := by
    apply h
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    exact incompatible a b (fun e => ne (congrArg f e))
  have eq : #(range f) = #A := by simpa only [lift_id] using mk_range_eq_of_injective inj
  exact eq.symm.trans_lt (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr cnt))

end InfinitaryCombinatorics.Forcing
