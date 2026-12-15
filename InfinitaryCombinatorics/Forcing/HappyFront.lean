import InfinitaryCombinatorics.MAD.Galvin
import InfinitaryCombinatorics.Forcing.Mathias
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# Fronts and pure decision for the positive reservoirs of a happy family

Use the induced order on Mathias conditions with positive reservoir.
This is not the forcing with reservoirs in the dual filter. In particular
two conditions with the same stem can be incompatible. Compare Mathias,
*Happy families*, §2 (in particular Propositions 2.3 and 2.9, for Ramsey
ultrafilters). We use the already formalized coideal fusion and relative
Galvin lemma. A positive reservoir must work for **all** infinite subsets,
including small ones. No closure under intersections of positives is used.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal

/-- The order is inherited unchanged from ordinary Mathias forcing. -/
abbrev Condition (J : SetIdeal ℕ) := {p : Mathias.Poset // J.Positive p.pool}

variable {J : SetIdeal ℕ} {D : Set (Condition J)} {s : Finset ℕ} {x y : Set ℕ}

/-- The reservoir may be smaller than the one in the witnessing condition. -/
def Covered (D : Set (Condition J)) (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ∃ q ∈ D, q.val.stem = s ∧ x ⊆ q.val.pool

theorem Covered.thin (h : Covered D s x) (sub : y ⊆ x) : Covered D s y := by
  obtain ⟨q,hq,e,he⟩ := h
  exact ⟨q,hq,e,sub.trans he⟩

/-- Every branch has an initial witness with room for the *entire*
remaining reservoir, not only for the rest of that branch. -/
def Front (D : Set (Condition J)) (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ∀ z ⊆ x, z.Infinite → ∃ t : Finset ℕ, SetIdeal.Prefix t z ∧
    Covered D (s ∪ t) (after x t)

theorem Front.thin (h : Front D s x) (sub : y ⊆ x) : Front D s y := by
  intro z hz hi
  obtain ⟨t,ht,ht'⟩ := h z (hz.trans sub) hi
  exact ⟨t,ht,ht'.thin fun _ hn => ⟨sub hn.1,hn.2⟩⟩

/-- No positive condition with this possible stem and a reservoir
below the available tail lies in D. -/
def Void (D : Set (Condition J)) (s : Finset ℕ) (x : Set ℕ) : Prop :=
  ∀ t : Finset ℕ, ↑t ⊆ x → ∀ u ⊆ after x t, J.Positive u → ¬ Covered D (s ∪ t) u

private theorem alternatives (D : Set (Condition J)) (s : Finset ℕ) :
    J.DenseThin (fun x => Covered D s x ∨
      ∀ y ⊆ x, J.Positive y → ¬ Covered D s y) := by
  constructor
  · intro x y e
    exact Or.imp (fun a => a.thin e) (fun h z sub => h z (sub.trans e))
  · intro x hx
    by_cases h : ∃ y ⊆ x, J.Positive y ∧ Covered D s y
    · obtain ⟨y,hy,hp,hd⟩ := h
      exact ⟨y,hy,hp,.inl hd⟩
    exact ⟨x,Subset.rfl,hx,.inr fun y hy hp hd => h ⟨y,hy,hp,hd⟩⟩

theorem front_or_void (hh : J.Happy) (D : Set (Condition J)) (s : Finset ℕ)
    (hx : J.Positive x) : ∃ y ⊆ x, J.Positive y ∧ (Front D s y ∨ Void D s y) := by
  obtain ⟨u,hu,up,choose⟩ := hh.fusion hx (fun t _ => alternatives D (s ∪ t))
  let R := {t : Finset ℕ | Covered D (s ∪ t) (after u t)}
  obtain ⟨y,hy,yp,hno | hall⟩ := hh.galvin up R
  · refine ⟨y,hy.trans hu,yp,.inr ?_⟩
    intro t ht a ha hp
    have h := (choose t (ht.trans hy) 0 (Nat.zero_le _)).resolve_left (hno t ht)
    exact h a (fun n hn => ⟨hy (ha hn).1,(ha hn).2⟩) hp
  · refine ⟨y,hy.trans hu,yp,.inl ?_⟩
    intro z hz hi
    obtain ⟨t,ht,(hd : Covered D (s ∪ t) (after u t))⟩ := hall z hz hi
    exact ⟨t,ht,hd.thin fun _ hn => ⟨hy hn.1,hn.2⟩⟩

/-- For the neighbourhood determined by p, the void case excludes
even extensions changing the stem. -/
theorem Void.excludes {p : Condition J} (h : Void D p.val.stem p.val.pool)
    {q : Condition J} (l : q ≤ p) : q ∉ D := by
  intro hq
  let t := q.val.stem \ p.val.stem
  have he : p.val.stem ∪ t = q.val.stem := by
    ext i
    simp only [Finset.mem_union,t,Finset.mem_sdiff]
    exact ⟨fun z => z.elim (fun a => l.1 a) And.left,fun m =>
      or_iff_not_imp_left.mpr fun out => ⟨m,out⟩⟩
  apply h t (fun i hi => l.2.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
    q.val.pool (fun i hi => ⟨l.2.1 hi,fun j hj =>
      q.val.later _ (Finset.mem_sdiff.mp hj).1 i hi⟩) q.property
  exact ⟨q,hq,he.symm,Subset.rfl⟩

/-- A dense set yields a front for any given old stem; the ambient
reservoir need not initially lie above the stem. -/
theorem dense_front (hh : J.Happy) (hd : DenseInOrder D)
    (s : Finset ℕ) (hx : J.Positive x) :
    ∃ y ⊆ x, J.Positive y ∧ Front D s y := by
  obtain ⟨u,hu,up,h⟩ := front_or_void hh D s (hx.after hh.1 s)
  refine ⟨u,fun _ m => (hu m).1,up,h.resolve_right ?_⟩
  let p : Condition J := ⟨⟨s,u,up.infinite hh.1,fun i hi j hj => (hu hj).2 i hi⟩,up⟩
  obtain ⟨q,l,m⟩ := hd p
  exact fun hn => hn.excludes (p := p) l m

theorem fronts_dense (hh : J.Happy) (hd : DenseInOrder D)
    (T : Finset (Finset ℕ)) : J.DenseThin (fun u => ∀ s ∈ T, Front D s u) := by
  refine ⟨fun _ _ sub hit s m => (hit s m).thin sub,?_⟩
  intro v hv
  induction T using Finset.induction_on with
  | empty => exact ⟨v,Subset.rfl,hv,by simp⟩
  | @insert s t _ ih =>
    obtain ⟨y,hy,yp,g⟩ := ih
    obtain ⟨u,hu,up,h⟩ := dense_front hh hd s yp
    refine ⟨u,hu.trans hy,up,fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact h
    exact (g r hr).thin hu

/-- Exact capture in the sense of Mathias, Proposition 2.3. For a
downward closed set the actual tail (not a thinner one) can be used. -/
theorem captures (hh : J.Happy) (hd : DenseInOrder D) (closed : IsLowerSet D)
    (s : Finset ℕ) : ∃ x, J.Positive x ∧ (∀ i ∈ s, ∀ j ∈ x, i < j) ∧
      ∀ y ⊆ x, y.Infinite → ∃ t : Finset ℕ, SetIdeal.Prefix t y ∧
        ∃ p ∈ D, p.val.stem = s ∪ t ∧ p.val.pool = after x t := by
  have all : J.Positive univ := hh.1.1
  obtain ⟨x,hx,hp,f⟩ := dense_front hh hd s (all.after hh.1 s)
  refine ⟨x,hp,fun i hi j hj => (hx hj).2 i hi,?_⟩
  intro y hy inf
  obtain ⟨t,ht,q,hq,e,l⟩ := f y hy inf
  have pos := hp.after hh.1 t
  let p : Condition J := ⟨⟨q.val.stem,after x t,pos.infinite hh.1,
    fun i hi j hj => q.val.later i hi j (l hj)⟩,pos⟩
  have le : p ≤ q := ⟨Finset.Subset.refl _,l,fun _ m n => (n m).elim⟩
  exact ⟨t,ht,p,closed le hq,e,rfl⟩

/-- A branch above any stronger stem produces a compatible witness.
We only shorten the stronger reservoir by finitely many points. -/
theorem Front.predense (hj : J.Admissible) {p : Condition J}
    (h : Front D p.val.stem p.val.pool) {q : Condition J} (l : q ≤ p) :
    ∃ r ≤ q, ∃ d ∈ D, r ≤ d := by
  let z := ((q.val.stem : Set ℕ) \ p.val.stem) ∪ q.val.pool
  have hz : z ⊆ p.val.pool :=
    fun n hn => hn.elim (fun a => l.2.2 n a.1 a.2) (fun a => l.2.1 a)
  have zi : z.Infinite := q.val.inf.mono (fun _ m => Or.inr m)
  obtain ⟨t,ht,d,hd,e,pool⟩ := h z hz zi
  have hp := q.property.after hj t
  let r : Condition J :=
    ⟨⟨q.val.stem ∪ t,after q.val.pool t,hp.infinite hj,by
      intro i hi j hj'
      exact (Finset.mem_union.mp hi).elim
        (fun m => q.val.later i m j hj'.1) (fun m => hj'.2 i m)⟩,hp⟩
  refine ⟨r,⟨Finset.subset_union_left,fun _ a => a.1,?_⟩,d,hd,?_,?_,?_⟩
  · intro i hi hn
    have a : i ∈ t := (Finset.mem_union.mp hi).resolve_left hn
    exact (ht.1 a).resolve_left fun m => hn m.1
  · rw [e]
    exact Finset.union_subset_union l.1 (Finset.Subset.refl t)
  · exact fun i hi => pool ⟨l.2.1 hi.1,hi.2⟩
  · intro i hi hn
    rw [e] at hn
    have hno : i ∉ t := fun m => hn (Finset.mem_union_right _ m)
    have hiq : i ∈ q.val.stem := (Finset.mem_union.mp hi).resolve_right hno
    have hiz : i ∈ z := .inl ⟨hiq,fun m => hn (Finset.mem_union_left _ m)⟩
    exact pool ⟨hz hiz,fun j hj' => ht.2 j hj' i hiz hno⟩

/-- Pure decision in the actual regular-open completion. The returned
condition keeps the whole original stem, not merely its length. -/
theorem pure_decision (hh : J.Happy) (p : Condition J) (b : Completion (Condition J)) :
    ∃ q ≤ p, q.val.stem = p.val.stem ∧ (cone q ≤ b ∨ cone q ≤ bᶜ) := by
  let D := {r : Condition J | cone r ≤ b}
  obtain ⟨u,hu,hp,h⟩ := front_or_void hh D p.val.stem p.property
  let q : Condition J := ⟨⟨p.val.stem,u,hp.infinite hh.1,fun i hi j hj =>
    p.val.later i hi j (hu hj)⟩,hp⟩
  refine ⟨q,⟨Finset.Subset.refl _,hu,fun _ m n => (n m).elim⟩,rfl,?_⟩
  rcases h with h | h
  · left
    apply cone_le_of_dense
    intro r l
    obtain ⟨v,hv,d,hd,g⟩ := h.predense (p := q) hh.1 l
    exact ⟨v,hv,(cone_mono g).trans hd⟩
  · right
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra pos
    obtain ⟨_,⟨r,rfl⟩,e⟩ := cone_dense.2 _ pos
    have comp : cone r ⊓ cone q ≠ ⊥ := by
      exact fun f => cone_pos r ((inf_eq_left.mpr (e.trans inf_le_left)).symm.trans f)
    obtain ⟨v,hv,g⟩ := cone_compat.mp comp
    exact h.excludes (p := q) g ((cone_mono hv).trans (e.trans inf_le_right))

end InfinitaryCombinatorics.Forcing.HappyMathias
