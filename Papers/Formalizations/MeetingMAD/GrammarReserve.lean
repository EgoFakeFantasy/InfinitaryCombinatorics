import Formalizations.MeetingMAD.PrefixCoordinate

namespace Formalizations.MeetingMAD

open Set

/-- A deterministic complete-prefix grammar. The precise finite numerical
conditions proved necessary for universal downward consistency are built
into its data; no ideal law or escape theorem is assumed. -/
structure PrefixGrammar where
  r : ℕ → List ℕ
  e : ℕ → List ℕ
  sameLength : ∀ k, (r k).length = (e k).length
  arityPositive : ∀ k a, a ∈ r k → 0 < a
  rmono : ∀ k h, k ≤ h → SignatureLE (r k) (r h)
  emono : ∀ k h, k ≤ h → SignatureLE (e k) (e h)

def GrammarLevel (g : PrefixGrammar) (height : ℕ → ℕ) (n k : ℕ)
    (A : Set BoxTuple) : Prop :=
  k ≤ height n ∧ PrefixLevel (g.r k) (g.e k) A

def GrammarPositive (g : PrefixGrammar) (height : ℕ → ℕ) (A : Bank BoxTuple) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, ∃ k > K, GrammarLevel g height n k (A n)

def GrammarSmall (g : PrefixGrammar) (height : ℕ → ℕ) (A : Bank BoxTuple) : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ k > K, ¬GrammarLevel g height n k (A n)

theorem GrammarLevel.downward {g : PrefixGrammar} {height n k h A}
    (hle : k ≤ h) (hh : GrammarLevel g height n h A) : GrammarLevel g height n k A :=
  ⟨hle.trans hh.1,prefixLevel_downward (g.rmono k h hle) (g.emono k h hle)
    (g.sameLength k) (g.sameLength h) hh.2⟩

theorem finite_values_cover (X : Finset ℕ) (M : ℕ) (hX : X.card ≤ M) :
    ∃ f : Fin M → ℕ, ∀ x ∈ X, ∃ j, f j = x := by
  classical
  let e := X.orderEmbOfFin rfl
  let f : Fin M → ℕ := fun j => if h : j.val < X.card then e ⟨j.val,h⟩ else 0
  refine ⟨f,?_⟩
  intro x hx
  have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨j,rfl⟩ := hr
  exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hX⟩,by simp [f,j.isLt]⟩

/-- On a complete prefix witness, the first physical point of a
nontrivial active coordinate lies in a window of exactly excess+1
possible values. -/
theorem level_first_window {g : PrefixGrammar} {k i : ℕ}
    (hi : i < (g.r k).length) {pools t leaf : BoxTuple}
    (hp : PartsSizes (widths (g.r k) (g.e k)) pools)
    (ht : BoxMember (g.r k) pools t) (hm : PrefixMatch t leaf) :
    ∃ x ∈ takePart (partAt pools i) (natAt (g.e k) i+1), FirstAt leaf i x := by
  have hr : 0 < natAt (g.r k) i := by
    have hmem : natAt (g.r k) i ∈ g.r k := by
      unfold natAt
      rw [List.getElem?_eq_getElem hi]
      exact List.getElem_mem _
    exact g.arityPositive k _ hmem
  have htc := ht.1.card_at i hi
  have hp' := hp.card_at i (by rw [widths_length (g.sameLength k)]; exact hi)
  rw [widths_at (g.sameLength k) i hi] at hp'
  obtain ⟨x,hfirst⟩ := FirstValue.of_nonempty
    (Finset.card_pos.mp (show 0 < (partAt t i).card by omega))
  have htilen : i < t.length := by rw [← ht.1.length_eq]; exact hi
  exact ⟨x,first_in_prefix_window hr htc hp' (ht.2.part_at i) hfirst,
    hfirst.initial_transfer (hm.part_at i htilen)⟩

/-- Sharp obstruction to idealhood in the bounded-positive-excess case.
The counterexample is a finite family of bounded-rank arrays, each formed
by choosing one actual early vertex in one essential coordinate, with a
positive union. Global high-level attainment is the only source premise. -/
theorem bounded_positive_excess_obstruction (g : PrefixGrammar) (height : ℕ → ℕ)
    (D : Bank BoxTuple) (hD : GrammarPositive g height D)
    (i k₀ M : ℕ) (hi : i < (g.r k₀).length) (he : 0 < natAt (g.e k₀) i)
    (hbound : ∀ k ≥ k₀, natAt (g.e k) i ≤ M) :
    ∃ C : Fin (M+1) → Bank BoxTuple,
      (∀ j n, C j n ⊆ D n) ∧ (∀ j, GrammarSmall g height (C j)) ∧
        GrammarPositive g height (fun n => ⋃ j, C j n) := by
  classical
  choose row hrow m hm hlevel using hD
  let bound : ℕ → ℕ := fun j => max k₀ j
  let idx : ℕ → ℕ := Nat.rec (row (bound 0) 0) (fun j v => row (bound (j+1)) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | l+1 => idx l+1
  have hidx (j : ℕ) : idx j = row (bound j) (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  let k := fun j => m (bound j) (arg j)
  have hk (j : ℕ) : max k₀ j < k j := hm _ _
  have hlev (j : ℕ) : GrammarLevel g height (idx j) (k j) (D (idx j)) := by
    rw [hidx]
    exact hlevel _ _
  choose pools hp hcl using (fun j => (hlev j).2)
  have hactive (j : ℕ) : i < (g.r (k j)).length :=
    lt_of_lt_of_le hi ((g.rmono k₀ (k j) (by have := hk j; omega)).take_length)
  let win : ℕ → Finset ℕ := fun j => takePart (partAt (pools j) i) (natAt (g.e (k j)) i+1)
  have hwin (j : ℕ) : (win j).card ≤ M+1 := by
    have hp' := (hp j).card_at i (by rw [widths_length (g.sameLength _)]; exact hactive j)
    rw [widths_at (g.sameLength _) i (hactive j)] at hp'
    have hr : 0 < natAt (g.r (k j)) i := by
      apply g.arityPositive
      unfold natAt
      rw [List.getElem?_eq_getElem (hactive j)]
      exact List.getElem_mem _
    have hcap := hbound (k j) (by have := hk j; omega)
    have heq := (takePart_spec (partAt (pools j) i) (natAt (g.e (k j)) i+1) (by omega)).2
    change (takePart (partAt (pools j) i) (natAt (g.e (k j)) i+1)).card ≤ M+1
    omega
  choose f hf using (fun j => finite_values_cover (win j) (M+1) (hwin j))
  let C : Fin (M+1) → Bank BoxTuple := fun l n =>
    {leaf ∈ D n | ∃ j, idx j = n ∧ FirstAt leaf i (f j l)}
  refine ⟨C,fun _ _ _ hl => hl.1,?_,?_⟩
  · intro l
    refine ⟨k₀,0,fun n hn k' hk' h => ?_⟩
    obtain ⟨P,hP,hCl⟩ := h.2
    obtain ⟨t,ht⟩ := (PartsSizes.fits_widths (g.sameLength k') hP).exists_tuple
    obtain ⟨leaf,hleaf,hm⟩ := hCl t ht
    obtain ⟨hl,j,hidxj,hfirst⟩ := hleaf
    have hactive' : i < (g.r k').length :=
      hi.trans_le (g.rmono k₀ k' (by omega)).take_length
    have hposr : 0 < natAt (g.r k') i := by
      apply g.arityPositive
      unfold natAt
      rw [List.getElem?_eq_getElem hactive']
      exact List.getElem_mem _
    have hpose : 0 < natAt (g.e k') i := lt_of_lt_of_le he
      ((g.emono k₀ k' (by omega)).at_le i (by rw [← g.sameLength k₀]; exact hi))
    apply prefixLevel_no_fixed_first (g.sameLength k') hactive' hposr hpose
      (A := C l n) (x := f j l) ?_ h.2
    intro leaf' hl'
    obtain ⟨_,j',hj',hf'⟩ := hl'
    have hj : j' = j := hstrict.injective (hj'.trans hidxj.symm)
    simpa [hj] using hf'
  · intro K N
    let j := max K N
    refine ⟨idx j,(le_max_right _ _).trans (hstrict.id_le j),k j,by have := hk j; dsimp [j] at *; omega,
      (hlev j).1,pools j,hp j,?_⟩
    intro t ht
    obtain ⟨leaf,hleaf,hm⟩ := hcl j t ht
    obtain ⟨x,hx,hfirst⟩ := level_first_window (hactive j) (hp j) ht hm
    obtain ⟨l,hl⟩ := hf j x hx
    exact ⟨leaf,Set.mem_iUnion.mpr ⟨l,hleaf,j,rfl,hl.symm ▸ hfirst⟩,hm⟩

end Formalizations.MeetingMAD