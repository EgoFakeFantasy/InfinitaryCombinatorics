import InfinitaryCombinatorics.Forcing.TallIdealEscape

/-!
# The Sacks trace and the least new-real obstruction

Chodounský–Guzmán, Theorem 6(1). The exceptional set of a small trace
is the countable set of branches with infinitely many visits. Coding an
arbitrary countable carrier into the integers lets us reuse Sacks names
rather than formalizing a second copy of the finite-word argument.
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal

variable {B X : Type} [CompleteBooleanAlgebra B] {p : B}

/-- Exact transfer along an injective recoding, including the reverse
direction even when some target labels are unused. -/
theorem recode [Nonempty X] {I : SetIdeal X} {j : X → ℕ}
    (hj : Function.Injective j) : Destroyed (I.pushforward j) p ↔ Destroyed I p := by
  constructor
  · intro h
    apply h.of_katetov
    refine ⟨Function.invFun j,fun a ha => ?_⟩
    exact I.subset_small ha fun x hx => by
      change Function.invFun j (j x) ∈ a at hx
      rwa [Function.leftInverse_invFun hj x] at hx
  intro h
  exact h.of_katetov ⟨j,fun _ h => h⟩

theorem recode_admissible {I : SetIdeal X} (adm : Admissible I) {j : X → ℕ}
    (hj : Function.Injective j) : Admissible (I.pushforward j) :=
  ⟨adm.1.pushforward j,by
    intro n
    change I.Small (· ∈ (j ⁻¹' ({n} : Set ℕ)))
    by_cases h : ∃ x, j x = n
    · obtain ⟨x,rfl⟩ := h
      exact I.subset_small (adm.2 x) fun _ e => hj e
    exact I.subset_small I.empty_small fun x e => False.elim (h ⟨x,e⟩)⟩

end InfinitaryCombinatorics.Forcing.IdealEscape

namespace InfinitaryCombinatorics.Forcing.Sacks
open Set SetIdeal IdealEscape

variable {B : Type} [CompleteBooleanAlgebra B] {p : B}

theorem trace_tall : Tall trace := by
  intro s hs
  by_cases h : trace.Small (· ∈ s)
  · exact ⟨s,Subset.rfl,hs,h⟩
  obtain ⟨x,hx⟩ : (visits s).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun e => h (trace_small.mpr (by rw [e]; exact countable_empty)))
  let t := s ∩ range (PiNat.res x)
  refine ⟨t,inter_subset_left,?_,trace_small.mpr ((countable_singleton x).mono ?_)⟩
  · intro fin
    obtain ⟨m,hm⟩ := (fin.image List.length).bddAbove
    obtain ⟨n,l,hn⟩ := hx (m+1)
    exact Nat.not_succ_le_self _ (l.trans (hm ⟨_,⟨hn,n,rfl⟩,PiNat.res_length x n⟩))
  intro y hy
  change y = x
  funext i
  obtain ⟨n,l,_,k,e⟩ := hy (i+1)
  have eq := congrArg List.length e
  simp only [PiNat.res_length] at eq
  subst k
  exact (PiNat.res_eq_res.mp e l).symm

/-- The equivalence is local at p; on a mixed Boolean algebra the
behaviour on different parts need not be the same. -/
theorem sacks_trace_iff :
    Destroyed trace p ↔ ∃ v : ℕ → Bool → B, PartitionName v ∧ Fresh v p := by
  refine ⟨fun hd => hd.fresh trace_admissible trace_tall,?_⟩
  rintro ⟨v,hv,new⟩
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat (List Bool)
  apply (recode hj).mp
  have adm := recode_admissible trace_admissible hj
  exact (destroyed_iff adm).mpr (from_new_real adm ⟨j,fun _ h => h⟩ hv new)

/-- Destruction of *any* admissible tall ideal on a nonempty countable
carrier entails destruction of the Sacks trace on the same condition. -/
theorem trace_of_tall {X : Type} [Nonempty X] [Countable X] {I : SetIdeal X}
    (adm : Admissible I) (tall : Tall I) (hd : Destroyed I p) : Destroyed trace p :=
  sacks_trace_iff.mpr (hd.fresh adm tall)

/-- For an old MAD reduced to the Sacks trace, adding a new real
is both necessary and sufficient to destroy that very family. -/
theorem mad_destroyed_iff {A : Set (Set ℕ)} (ha : MAD A)
    (red : Katetov (generatedIdeal A) trace) :
    Destroys (generatedIdeal A) p ↔ ∃ v : ℕ → Bool → B, PartitionName v ∧ Fresh v p := by
  have adm := MADTheory.generated_admissible ha.1
  constructor
  · intro hd
    exact ((destroyed_iff adm).mpr hd).fresh adm ((MADTheory.mad_iff_tall ha.1).mp ha)
  rintro ⟨v,hv,fr⟩
  exact from_new_real adm red hv fr

end InfinitaryCombinatorics.Forcing.Sacks
