import InfinitaryCombinatorics.PCF.SlalomCoupling

/-!
# A graph coupling when the first marginal is countably supported

Disjoint cofinal subtraces can be chosen at countably many sites.
This produces a height ultrafilter, not in general the one specified
in advance. Every original site test is then exactly recoverable
by projection from the heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {A : Set I} {H : I → Set ℕ}

/-- Assign disjoint witnesses without replacing any of the
prescribed cofinal sets by a common subsequence. -/
theorem countable_site_assignment (ha : A.Countable) (hne : A.Nonempty)
    (hh : ∀ i ∈ A, IsCofinal (H i)) :
    ∃ r : ℕ → I, ∀ i ∈ A, IsCofinal {n ∈ H i | r n = i} := by
  classical
  letI := ha.to_subtype
  letI := hne.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat (A × ℕ)
  choose v hv hl using fun (i : A) (m : ℕ) => hh i.val i.property m
  let g : ℕ → ℕ := Nat.rec (v (e 0).1 (e 0).2)
    (fun l a => v (e (l+1)).1 (max (e (l+1)).2 (a+1)))
  have hs : StrictMono g := strictMono_nat_of_lt_succ fun l =>
    (le_max_right _ (g l + 1)).trans (hl (e (l+1)).1 _)
  have hh' (l : ℕ) : g l ∈ H (e l).1.val ∧ (e l).2 ≤ g l := by
    cases l with
    | zero => exact ⟨hv _ _,hl _ _⟩
    | succ l => exact ⟨hv _ _,(le_max_left _ _).trans (hl _ _)⟩
  refine ⟨fun n => (e (Function.invFun g n)).1.val,fun i hi m => ?_⟩
  obtain ⟨l,hl'⟩ := he (⟨i,hi⟩,m)
  have h := hh' l
  rw [hl'] at h
  refine ⟨g l,⟨h.1,?_⟩,h.2⟩
  change (e (Function.invFun g (g l))).1.val = i
  rw [Function.leftInverse_invFun hs.injective l,hl']

/-- A countable large set is enough to produce a graph-supported
coupling within any prescribed trace whose sections are cofinal
at almost all sites. -/
theorem graph_coupling_of_countable (hu : U.IsUltrafilterDual)
    (ha : A.Countable) (he : U.Eventually A)
    (hh : U.Eventually fun i => IsCofinal (H i)) :
    ∃ (D : Ideal ℕ) (W : Ideal (I × ℕ)) (r : ℕ → I),
      SlalomCoupling U D W ∧ W.Eventually (fun z => z.2 ∈ H z.1 ∧ z.1 = r z.2) ∧
      D.pushforward r = U := by
  let T := {i ∈ A | IsCofinal (H i)}
  have ht : U.Eventually T := U.eventually_and he hh
  have hn : T.Nonempty := by
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (fun i hi => hn ⟨i,hi⟩) ht
  obtain ⟨r,hr⟩ := countable_site_assignment (ha.mono (show T ⊆ A from inter_subset_left)) hn
    (H := H) (fun _ h => h.2)
  let K (i : I) := {n ∈ H i | r n = i}
  let f (i : I) (n : ℕ) := (i,n)
  let J := rowTailIdeal U f K
  have hj : J.IsProper := rowTailIdeal_proper hu.1 (U.eventually_mono ht hr)
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have use {P : I × ℕ → Prop}
      (hp : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ K i → P (i,n)) :
      W.Eventually P := hle _ ((rowTailIdeal_eventually (q := f) (H := K) (P := P)).mpr hp)
  have hleft : W.pushforward Prod.fst = U := by
    apply coupling_marginal (hw.1.pushforward _) hu
    intro S hs
    have h : U.Eventually fun i => ¬ S i := U.subset_small hs fun _ hi => not_not.mp hi
    have h' : W.Eventually (fun z => ¬ S z.1) := use (U.eventually_mono h fun _ hi =>
      ⟨0,fun _ _ _ => hi⟩)
    exact W.subset_small h' fun _ hi hf => hf hi
  have hk : W.Eventually (fun z => z.2 ∈ H z.1 ∧ z.1 = r z.2) :=
    use (U.eventually_of_forall fun _ => ⟨0,fun _ _ hx => ⟨hx.1,hx.2.symm⟩⟩)
  refine ⟨W.pushforward Prod.snd,W,r,⟨hw,hleft,rfl,fun g => ?_⟩,hk,?_⟩
  · exact use (U.eventually_of_forall fun i => ⟨g i + 1,fun _ hn _ => hn⟩)
  apply coupling_marginal ((hw.1.pushforward _).pushforward _) hu
  intro S hs
  rw [← hleft] at hs
  apply W.subset_small (W.union_small hs hk)
  intro z hz
  by_cases heq : z.2 ∈ H z.1 ∧ z.1 = r z.2
  · exact Or.inl (show S z.1 by rw [heq.2]; exact hz)
  exact Or.inr heq

theorem SlalomCoupling.of_graph {D : Ideal ℕ} {W : Ideal (I × ℕ)}
    (h : SlalomCoupling U D W) {r : ℕ → I} (hr : W.Eventually (fun z => z.1 = r z.2)) :
    W = D.pushforward (fun n => (r n,n)) := by
  rw [← h.right]
  apply coupling_marginal h.ultra.1 ((h.ultra.pushforward _).pushforward _)
  intro S hs
  apply W.subset_small (W.union_small hs hr)
  rintro ⟨i,n⟩ hx
  by_cases he : i = r n
  · exact Or.inl (show S (r n,n) by rw [← he]; exact hx)
  exact Or.inr he

theorem countable_of_pushforward_nat {D : Ideal ℕ} {r : ℕ → I}
    (hr : D.pushforward r = U) : ∃ A : Set I, A.Countable ∧ U.Eventually A := by
  refine ⟨range r,countable_range _,?_⟩
  rw [← hr]
  exact D.eventually_of_forall fun n => mem_range_self n

end InfinitaryCombinatorics.PCF
