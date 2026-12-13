import InfinitaryCombinatorics.Forcing.Goodness

/-! Boolean names for elements of a product of ground sets. Rows are
partitions of unity, with zero entries allowed. Density is always below
nonzero conditions, ordered with stronger conditions smaller. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {P : Set B} {θ : Cardinal.{u}}

def DenseBasis (P : Set B) : Prop :=
  (∀ p ∈ P, p ≠ ⊥) ∧ ∀ b : B, b ≠ ⊥ → ∃ p ∈ P, p ≤ b

theorem DenseBasis.inhabited [Nontrivial B] (h : DenseBasis P) : P.Nonempty :=
  (h.2 ⊤ top_ne_bot).imp fun _ hp => hp.1

theorem DenseBasis.detect (h : DenseBasis P) {b : B}
    (test : ∀ p ∈ P, ¬ p ≤ b) : b = ⊥ := by
  by_contra n
  obtain ⟨p,hp,l⟩ := h.2 _ n
  exact test p hp l

theorem positive_join {ι : Sort*} {v : ι → B} (h : (⨆ i, v i) ≠ ⊥) :
    ∃ i, v i ≠ ⊥ := by
  by_contra! n
  exact h (iSup_eq_bot.mpr n)

theorem compatible_piece {ι : Sort*} {p : B} {v : ι → B} (hp : p ≠ ⊥)
    (h : p ≤ ⨆ i, v i) : ∃ i, p ⊓ v i ≠ ⊥ := by
  apply positive_join
  rwa [← inf_iSup_eq,inf_eq_left.mpr h]

variable {I : Type*} {A : I → Type u}

/-- A function name is represented by its Boolean values of equality at
each coordinate. No default value is assigned to an undecided coordinate. -/
def PartitionName (v : ∀ i, A i → B) : Prop :=
  (∀ i, (⨆ a, v i a) = ⊤) ∧ ∀ i a b, a ≠ b → v i a ⊓ v i b = ⊥

theorem PartitionName.possible {v : ∀ i, A i → B} (h : PartitionName v)
    {p : B} (hp : p ≠ ⊥) (i : I) : ∃ a, p ⊓ v i a ≠ ⊥ :=
  compatible_piece hp (by rw [h.1]; exact le_top)

noncomputable def event {α : Type u} (v : α → B) (T : α → Prop) : B :=
  ⨆ a, ⨆ _ : T a, v a

theorem event_of_compatible {v : ∀ i, A i → B} (h : PartitionName v)
    {p : B} {i : I} {a : A i} {T : A i → Prop} (ha : p ⊓ v i a ≠ ⊥)
    (hp : p ≤ event (v i) T) : T a := by
  by_contra n
  apply ha
  apply bot_unique
  refine (inf_le_inf_right _ hp).trans ?_
  rw [event,iSup_inf_eq]
  refine iSup_le fun b => ?_
  rw [iSup_inf_eq]
  exact iSup_le fun hb => (h.2 i b a (fun eq => n (eq ▸ hb))).le

variable {X : Type u} {D : ℕ → Type u}

/-- A countable union of coordinatewise closed conditions. The first
parameter k chooses a clause, the second the tested coordinate. -/
def ByRows (T : ℕ → X → ∀ n, D n → Prop) (x : X) (y : ∀ n, D n) : Prop :=
  ∃ k, ∀ n, T k x n (y n)

noncomputable def rowsValue (T : ℕ → X → ∀ n, D n → Prop) (v : ∀ n, D n → B)
    (x : X) : B := ⨆ k, ⨅ n, event (v n) (T k x n)

/-- One candidate per dense condition suffices, independently of the
clause and the ground challenge. No regularity of θ is needed. -/
theorem DenseBasis.good_rows [Nontrivial B] (h : DenseBasis P) (small : #P < θ)
    (T : ℕ → X → ∀ n, D n → Prop) {v : ∀ n, D n → B} (hv : PartitionName v) :
    GoodAt (ByRows T) θ (rowsValue T v) := by
  choose y hy using fun (p : P) (n : ℕ) => hv.possible (h.1 _ p.property) n
  haveI : Nonempty P := h.inhabited.to_subtype
  refine GoodAt.iff_cover.mpr ⟨range y,range_nonempty _,mk_range_le.trans_lt small,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := positive_join (v := fun k => ⨅ n, event (v n) (T k x n)) hx
  obtain ⟨p,hp,l⟩ := h.2 _ hk
  exact ⟨_,mem_range_self (f := y) ⟨p,hp⟩,k,fun n =>
    event_of_compatible hv (hy ⟨p,hp⟩ n) (l.trans (iInf_le _ n))⟩

/-- A constant ground response as a partition name. -/
noncomputable def checkName (B : Type u) [CompleteBooleanAlgebra B] (a : ∀ i, A i)
    (i : I) (b : A i) : B := by
  classical
  exact if a i = b then ⊤ else ⊥

theorem check_partition (a : ∀ i, A i) : PartitionName (checkName B a) := by
  classical
  constructor
  · exact fun i => top_unique (le_iSup_of_le (a i) (by simp [checkName]))
  intro i x y n
  by_cases h : a i = x
  · simp [checkName,h,n]
  · simp [checkName,h]

theorem check_rows (T : ℕ → X → ∀ n, D n → Prop) (x : X) (y : ∀ n, D n) :
    rowsValue T (checkName B y) x = ⊤ ↔ (ByRows T x y ∨ (⊤ : B) = ⊥) := by
  classical
  constructor
  · intro h
    by_cases n : (⊤ : B) = ⊥
    · exact Or.inr n
    left
    have ne : rowsValue T (checkName B y) x ≠ ⊥ := fun e => n (h.symm.trans e)
    obtain ⟨k,hk⟩ := positive_join
      (v := fun k => ⨅ i, event (checkName B y i) (T k x i)) ne
    refine ⟨k,fun i => event_of_compatible (check_partition y) (p := ⨅ j,
      event (checkName B y j) (T k x j)) (a := y i) ?_ (iInf_le _ i)⟩
    simpa [checkName] using hk
  · rintro (⟨k,hk⟩ | n)
    · apply top_unique
      refine le_iSup_of_le k (le_iInf fun i => ?_)
      exact le_iSup_of_le (y i) (le_iSup_of_le (hk i) (by simp [checkName]))
    exact top_unique (n.le.trans bot_le)

end InfinitaryCombinatorics.Forcing
