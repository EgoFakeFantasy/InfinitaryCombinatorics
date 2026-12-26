import Formalizations.CHBracket.Pruning

/-!
# Finite configurations on arbitrary countable covers

A pair of paths is encoded by its first different *coordinate*, with
`none` for equality. Thus a finite table of cuts suffices even when a
common prefix has infinite order type.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set
noncomputable section
variable {I : Type} [LinearOrder I] {π : ℕ → I}

/-- Duplicate the list over the old prefix, changing the next common digit
and preserving all previously required equalities between its entries. -/
def CanSplit (π : ℕ → I) (H : Set X) : Prop :=
  ∀ (A : Type) [Finite A] [Nonempty A] (y : A → X) (i : I) (n : ℕ),
    (∀ a, y a ∈ H) → (∀ a b, Through π i (y a) (y b)) →
    ∃ v : A → X, (∀ a, v a ∈ H ∧ Agree n (y a) (v a) ∧
      Before π i (y a) (v a) ∧ digit π i (y a) ≠ digit π i (v a)) ∧
      ∀ a b j, Through π j (y a) (y b) → Through π j (v a) (v b)

namespace Config

def Keep (π : ℕ → I) : Option I → X → X → Prop
  | none => Eq
  | some i => Before π i

variable [WellFoundedLT I]

theorem code_pair (π : ℕ → I) (x y : X) :
    ∃ o : Option I, Keep π o x y ∧
      ∀ u v, Keep π o u v → ∀ i, Through π i x y → Through π i u v := by
  by_cases h : x = y
  · exact ⟨none,h,fun _ _ e _ _ m _ => congrFun (show _ = _ from e) m⟩
  let s := {i | ∃ m, π m = i ∧ x m ≠ y m}
  obtain ⟨m,hm⟩ := Function.ne_iff.mp h
  obtain ⟨i,⟨j,hj,d⟩,least⟩ :=
    wellFounded_lt.has_min s (show s.Nonempty from ⟨π m,m,rfl,hm⟩)
  refine ⟨some i,fun k hk => not_not.mp fun ne => least _ ⟨k,rfl,ne⟩ hk,?_⟩
  intro u v e l hl k hk
  have lt : l < i := lt_of_not_ge fun le => d (hl _ (hj.le.trans le))
  exact e k (hk.trans_lt lt)

abbrev Table (I : Type) := Σ k : ℕ, Σ n : ℕ, (Fin k → Word n) × (Fin k → Fin k → Option I)

def Answers (π : ℕ → I) (i : I) (t : X) (s : Table I) (H : Set X) : Set X :=
  {d | ∃ y : Fin s.1 → X,
    (∀ a, y a ∈ H ∧ stem π i (y a) = t ∧ digit π i (y a) = d ∧
      clip s.2.1 (y a) = s.2.2.1 a) ∧
    ∀ a b, Keep π (s.2.2.2 a b) (y a) (y b)}

omit [WellFoundedLT I] in
theorem answers_mono (π : ℕ → I) (i : I) (t : X) (s : Table I) :
    Monotone (Answers π i t s) := by
  rintro _ _ sub _ ⟨y,hy,hk⟩
  exact ⟨y,fun a => ⟨sub (hy a).1,(hy a).2⟩,hk⟩

theorem duplicate {H : Set X}
    (rich : ∀ y ∈ H, ∀ i s, digit π i y ∈ Answers π i (stem π i y) s H →
      ¬ (Answers π i (stem π i y) s H).Countable)
    {k : ℕ} (a₀ : Fin k) (y : Fin k → X) (i : I) (n : ℕ) (hy : ∀ a, y a ∈ H)
    (e : ∀ a b, Through π i (y a) (y b)) :
    ∃ v : Fin k → X, (∀ a, v a ∈ H ∧ Agree n (y a) (v a) ∧
      Before π i (y a) (v a) ∧ digit π i (y a) ≠ digit π i (v a)) ∧
      ∀ a b j, Through π j (y a) (y b) → Through π j (v a) (v b) := by
  choose tab keeps recovers using fun a b => code_pair π (y a) (y b)
  let s : Table I := ⟨k,n,fun a => clip n (y a),tab⟩
  have hs (a) : stem π i (y a) = stem π i (y a₀) :=
    stem_eq.mpr fun m hm => e a a₀ m hm.le
  have hd (a) : digit π i (y a) = digit π i (y a₀) :=
    digit_eq.mpr fun m hm => e a a₀ m hm.le
  have large := rich (y a₀) (hy a₀) i s
    ⟨y,fun a => ⟨hy a,hs a,hd a,rfl⟩,keeps⟩
  obtain ⟨d,⟨v,hv,hk⟩,ne⟩ := not_subset.mp (show
      ¬ Answers π i (stem π i (y a₀)) s H ⊆ {digit π i (y a₀)} from
    fun sub => large ((countable_singleton _).mono sub))
  refine ⟨v,fun a => ⟨(hv a).1,Agree.of_clip (hv a).2.2.2.symm,
    stem_eq.mp ((hs a).trans (hv a).2.1.symm),?_⟩,
      fun a b => recovers a b (v a) (v b) (hk a b)⟩
  exact fun eq => ne (((hv a).2.2.1.symm.trans eq.symm).trans (hd a))

theorem split_of_rich {H : Set X}
    (rich : ∀ y ∈ H, ∀ i s, digit π i y ∈ Answers π i (stem π i y) s H →
      ¬ (Answers π i (stem π i y) s H).Countable) : CanSplit π H := by
  intro A _ _ y i n hy e
  let := Fintype.ofFinite A
  let q := Fintype.equivFin A
  obtain ⟨v,hv,hk⟩ := duplicate rich (q (Classical.arbitrary A)) (fun j => y (q.symm j))
    i n (fun _ => hy _) (fun _ _ => e _ _)
  refine ⟨v ∘ q, fun a => ?_, fun a b j h => ?_⟩
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hv (q a)
  exact hk (q a) (q b) j (by simpa only [Equiv.symm_apply_apply] using h)

end Config

/-- Lemma 6.1 with the complete finite list, at every tail coordinate.
The covering sets need have no regularity. -/
theorem finite_config [WellFoundedLT I] [Countable I] (fair : Fair π) {C : Type} [Countable C]
    (cell : C → Set X) (cover : ∀ x, ∃ c, x ∈ cell c) :
    ∃ c, ∃ H ⊆ cell c, H.Nonempty ∧ CanSplit π H := by
  let P (i : I) (t : X) (s : C × Config.Table I) (A : Set X) :=
    Config.Answers π i t s.2 (A ∩ cell s.1)
  have mono (i : I) (t : X) (s : C × Config.Table I) : Monotone (P i t s) :=
    fun _ _ h => Config.answers_mono _ _ _ _ (inter_subset_inter h Subset.rfl)
  obtain ⟨A,⟨x,hx⟩,rich⟩ := Prune.simultaneous fair P mono
  obtain ⟨c,hc⟩ := cover x
  exact ⟨c,A ∩ cell c,inter_subset_right,⟨x,hx,hc⟩,Config.split_of_rich
    (fun y hy i s => rich y hy.1 i (c,s))⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket
