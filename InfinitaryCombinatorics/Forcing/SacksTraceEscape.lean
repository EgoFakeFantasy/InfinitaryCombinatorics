import InfinitaryCombinatorics.Forcing.SacksPerfectAvoidance

/-!
# Extracting an extension from trace avoidance

Brendle–Yatabe, Theorem 3.4.1, one-step combinatorics. We retain
*all* the nodes of a perfect family, making the pullback trace-positive,
but only finitely many nodes of each old pullback survive.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal Cardinal Invariants Invariants.Cichon MADTheory

theorem trace_of_finite {W : Set (List Bool)} (fin : W.Finite) : trace.Small (· ∈ W) := by
  obtain ⟨N,hN⟩ := (fin.image List.length).bddAbove
  refine trace_small.mpr (countable_empty.mono fun x hx => ?_)
  obtain ⟨n,r,m⟩ := hx (N + 1)
  have h := hN (mem_image_of_mem List.length m)
  rw [PiNat.res_length] at h
  exact False.elim ((Nat.not_succ_le_self N) (r.trans h))

theorem level_finite (n : ℕ) : (range (fun x : Space => PiNat.res x n)).Finite := by
  induction n with
  | zero =>
    apply (finite_singleton ([] : List Bool)).subset
    rintro _ ⟨x,rfl⟩
    exact PiNat.res_zero x
  | succ n ih =>
    apply (((finite_univ (α := Bool)).prod ih).image
      (fun p : Bool × List Bool => p.1 :: p.2)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(x n,PiNat.res x n),⟨mem_univ _,mem_range_self x⟩,(PiNat.res_succ x n).symm⟩

def nodes (g : Space → Space) : Set (List Bool) :=
  {u | ∃ x, PiNat.res (g x) u.length = u}

theorem nodes_positive {g : Space → Space} (hi : Function.Injective g) :
    Positive trace (nodes g) := by
  refine large (C := visits (nodes g)) (f := g) ?_ hi
  rintro _ ⟨x,rfl⟩ m
  exact ⟨m,le_rfl,x,by rw [PiNat.res_length]⟩

theorem nodes_finite_of_tail {g : Space → Space} {W : Set (List Bool)} {N : ℕ}
    (h : ∀ x : Space, ∀ n ≥ N, PiNat.res (g x) n ∉ W) :
    (nodes g ∩ W).Finite := by
  apply ((finite_lt_nat N).biUnion (fun n _ => level_finite n)).subset
  rintro u ⟨⟨x,hx⟩,hu⟩
  refine mem_iUnion₂.mpr ⟨u.length,?_,g x,hx⟩
  exact lt_of_not_ge fun hn => h x _ hn (by rw [hx]; exact hu)

theorem trace_escape {A : Set (Set ℕ)} (an : A.Nonempty) (size : #A < covering category)
    {f : List Bool → ℕ} (inj : Function.Injective f)
    (small : ∀ a ∈ A, trace.Small (· ∈ f ⁻¹' a)) :
    ∃ b : Set ℕ, b.Infinite ∧ b ∈ Orthogonal A ∧ Positive trace (f ⁻¹' b) := by
  letI : Nonempty A := an.to_subtype
  obtain ⟨g,hg,_,cut⟩ := perfect_tail_avoidance (fun a : A => f ⁻¹' a.val)
    (fun a => small a.val a.property) size
  have pos : Positive trace (f ⁻¹' (f '' nodes g)) :=
    fun hs => nodes_positive hg (trace.subset_small hs (fun _ hx => mem_image_of_mem f hx))
  refine ⟨f '' nodes g,fun fin => pos (trace_of_finite (fin.preimage inj.injOn)),?_,pos⟩
  intro a ha
  obtain ⟨N,hN⟩ := cut ⟨a,ha⟩
  apply ((nodes_finite_of_tail hN).image f).subset
  rintro _ ⟨⟨u,hu,rfl⟩,m⟩
  exact ⟨u,⟨hu,m⟩,rfl⟩

end InfinitaryCombinatorics.Forcing.Sacks
