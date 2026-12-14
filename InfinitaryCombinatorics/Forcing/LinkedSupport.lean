import InfinitaryCombinatorics.Forcing.LinkedProduct
import InfinitaryCombinatorics.Partitions.RegularDelta

/-! Finite-support products of σ-Fréchet-linked orders. Repeated
conditions in a test sequence require a separate argument, since a
coordinate outside the root can then recur infinitely often. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Filter
namespace FSProduct
variable {I : Type}

abbrev Poset (P : I → Type) [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] :=
  {p : ∀ i, P i // {i | p i ≠ ⊤}.Finite}

variable {P : I → Type} [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]

noncomputable def support (p : Poset P) := p.property.toFinset

theorem mem_support {p : Poset P} {i} : i ∈ support p ↔ p.val i ≠ ⊤ :=
  p.property.mem_toFinset

theorem compatible {p q : Poset P} (h : ∀ i, Compatible (p.val i) (q.val i)) :
    Compatible p q := by
  classical
  choose a hp hq using h
  let s := {i | p.val i ≠ ⊤} ∪ {i | q.val i ≠ ⊤}
  let f (i) := if i ∈ s then a i else ⊤
  have fin : {i | f i ≠ ⊤}.Finite :=
    (p.property.union q.property).subset fun i hi => by
      by_contra out
      exact hi (if_neg out)
  refine ⟨⟨f,fin⟩,?_,?_⟩
  · change ∀ i, f i ≤ p.val i
    intro i
    by_cases hi : i ∈ s
    · exact (if_pos hi).le.trans (hp i)
    have eq : p.val i = ⊤ := not_not.mp fun ne => hi (Or.inl ne)
    exact le_top.trans_eq eq.symm
  change ∀ i, f i ≤ q.val i
  intro i
  by_cases hi : i ∈ s
  · exact (if_pos hi).le.trans (hq i)
  have eq : q.val i = ⊤ := not_not.mp fun ne => hi (Or.inr ne)
  exact le_top.trans_eq eq.symm

/-- An ultrafilter that concentrates on no single term ignores each
coordinate outside the root of the Δ-system. -/
private theorem off_root {T : Set (Poset P)} {s : Finset I}
    (delta : T.Pairwise fun p q => (support p : Set I) ∩ (support q : Set I) = ↑s)
    (D : Ultrafilter ℕ) (p : ℕ → Poset P) (hp : ∀ n, p n ∈ T)
    (rare : ∀ t, ¬ ∀ᶠ n in D, p n = t) (i : I) (out : i ∉ s) :
    ∀ᶠ n in D, (p n).val i = ⊤ := by
  by_cases used : ∃ n, i ∈ support (p n)
  · obtain ⟨n,hn⟩ := used
    have ev := (D.em (fun m => p m = p n)).resolve_left (rare _)
    refine ev.mono fun m ne => by
      by_contra diff
      apply out
      change i ∈ (s : Set I)
      rw [← delta (hp m) (hp n) ne]
      exact ⟨mem_support.mpr diff,hn⟩
  exact Eventually.of_forall fun n => not_not.mp fun ne => used ⟨n,mem_support.mpr ne⟩

theorem delta_linked {T : Set (Poset P)} {s : Finset I}
    (delta : T.Pairwise fun p q => (support p : Set I) ∩ (support q : Set I) = ↑s)
    (root : ∀ i ∈ s, UFLinked ((fun p : Poset P => p.val i) '' T)) : UFLinked T := by
  classical
  intro D free p hp
  by_cases repeatTerm : ∃ t, ∀ᶠ n in D, p n = t
  · obtain ⟨t,ht⟩ := repeatTerm
    refine ⟨t,fun q l => (ht.mono fun n e => ?_).frequently⟩
    exact ⟨q,le_rfl,l.trans_eq e.symm⟩
  have rare := not_exists.mp repeatTerm
  choose r hr using fun i : s => root i.val i.property D free
    (fun n => (p n).val i.val) (fun n => mem_image_of_mem _ (hp n))
  let f (i : I) := if hi : i ∈ s then r ⟨i,hi⟩ else ⊤
  have fin : {i | f i ≠ ⊤}.Finite :=
    s.finite_toSet.subset fun i hi => by
      by_contra out
      exact hi (dif_neg out)
  refine ⟨⟨f,fin⟩,fun q l => ?_⟩
  have ev (i : I) : ∀ᶠ n in D, Compatible (q.val i) ((p n).val i) := by
    by_cases hi : i ∈ s
    · have le : q.val i ≤ f i := l i
      exact (hr ⟨i,hi⟩ _ (le.trans_eq (dif_pos hi))).eventually
    exact (off_root delta D p hp rare i hi).mono fun n e =>
      ⟨q.val i,le_rfl,le_top.trans_eq e.symm⟩
  have all : ∀ᶠ n in D, ∀ i : support q, Compatible (q.val i.val) ((p n).val i.val) :=
    eventually_all.mpr fun i => ev i.val
  refine (all.mono fun n hn => compatible fun i => ?_).frequently
  by_cases hi : i ∈ support q
  · exact hn ⟨i,hi⟩
  have eq : q.val i = ⊤ := not_not.mp fun ne => hi (mem_support.mpr ne)
  exact ⟨_,le_top.trans_eq eq.symm,le_rfl⟩

private theorem thin {κ : Cardinal} (reg : κ.IsRegular) {T : Set (Poset P)} (h : ∀ i, FrechetKnaster κ (P i))
    (size : #T = κ) (s : Finset I) :
    ∃ U ⊆ T, #U = κ ∧ ∀ i ∈ s, FrechetLinked ((fun p : Poset P => p.val i) '' U) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,size,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,sub,big,link⟩ := ih
    obtain ⟨V,vsize,vl⟩ := (h i).indexed reg big (fun p : U => p.val.val i)
    let g (p : V) := p.val.val
    have inj : Function.Injective g := fun _ _ e => Subtype.ext (Subtype.ext e)
    have sub' : range g ⊆ U := range_subset_iff.mpr fun p => p.val.property
    refine ⟨range g,sub'.trans sub,?_,fun j hj => ?_⟩
    · simpa only [lift_id,vsize] using mk_range_eq_of_injective inj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply vl.mono
      rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    exact (link j hj).mono (image_mono sub')

/-- The index set may have any size. This is a finite-support product,
with the order on each coordinate fixed in advance. -/
theorem regular_frechetKnaster {κ : Cardinal} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (cc : ∀ i, CCC (P i)) (h : ∀ i, FrechetKnaster κ (P i)) :
    FrechetKnaster κ (Poset P) := by
  intro A size
  obtain ⟨T,sub,s,t,_,delta⟩ := regular_delta_system reg unc size support
  obtain ⟨U,sub',u,link⟩ := thin reg h t s
  exact ⟨U,sub'.trans sub,u,(delta_linked (delta.mono sub')
    (fun i hi => (cc i).uf_iff_frechet.mpr (link i hi))).frechet⟩

theorem frechetKnaster (h : ∀ i, FrechetKnaster ℵ₁ (P i)) :
    FrechetKnaster ℵ₁ (Poset P) :=
  regular_frechetKnaster isRegular_aleph_one aleph0_lt_aleph_one
    (fun i => (h i).knaster.ccc) h

theorem of_sigma {κ : Cardinal} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (h : ∀ i, SigmaFrechetLinked (P i)) : FrechetKnaster κ (Poset P) :=
  regular_frechetKnaster reg unc
    (fun i => ((h i).knaster_at isRegular_aleph_one aleph0_lt_aleph_one).knaster.ccc)
    (fun i => (h i).knaster_at reg unc)

theorem ccc (h : ∀ i, SigmaFrechetLinked (P i)) : CCC (Poset P) :=
  (of_sigma isRegular_aleph_one aleph0_lt_aleph_one h).knaster.ccc

end FSProduct

end InfinitaryCombinatorics.Forcing
