import InfinitaryCombinatorics.PCF.PacketSiteClub

/-!
# A coupling criterion for cofinal traces

There is only one ultrafilter on the pairs in each coupling. It has
the two prescribed marginals and lies above every graph from the
first coordinate to the second. This is weaker than requiring the
horizontal Fubini product with the given ultrafilter on the heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)}
  {P : I → ℕ → Prop}

/-- A joint law at arbitrarily late levels, even relative to
the horizontal coordinate. -/
structure SlalomCoupling (U : Ideal I) (D : Ideal ℕ) (W : Ideal (I × ℕ)) : Prop where
  ultra : W.IsUltrafilterDual
  left : W.pushforward Prod.fst = U
  right : W.pushforward Prod.snd = D
  above : ∀ g : I → ℕ, W.Eventually fun z => g z.1 < z.2

/-- A test on a prescribed set of heights is allowed to succeed
at a different set of sites for each such test. -/
def RecurrentAlong (U : Ideal I) (D : Ideal ℕ) (P : I → ℕ → Prop) : Prop :=
  ∀ S : Set ℕ, D.Eventually S →
    U.Eventually fun i => IsCofinal {n ∈ S | P i n}

theorem SlalomCoupling.slalom (h : SlalomCoupling U D W)
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, P i n) :
    W.Eventually fun z => P z.1 z.2 := by
  classical
  choose! g hg using fun i (hi : ∃ m : ℕ, ∀ n ≥ m, P i n) => hi
  rw [← h.left] at he
  apply W.eventually_mono (W.eventually_and he (h.above g))
  exact fun z hz => hg _ hz.1 _ hz.2.le

theorem SlalomCoupling.recurrent (h : SlalomCoupling U D W)
    (hp : W.Eventually fun z => P z.1 z.2) : RecurrentAlong U D P := by
  intro S hs
  have hu : U.IsUltrafilterDual := h.left ▸ h.ultra.pushforward Prod.fst
  by_contra hn
  have hb := (hu.small_or_compl_small
    (fun i => IsCofinal {n ∈ S | P i n})).resolve_right hn
  have he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ (n ∈ S ∧ P i n) := by
    apply U.subset_small hb
    intro i hi m
    by_contra hc
    exact hi ⟨m,fun n hl hz => hc ⟨n,hz,hl⟩⟩
  have hf := h.slalom (P := fun i n => ¬ (n ∈ S ∧ P i n)) he
  rw [← h.right] at hs
  exact h.ultra.1.not_eventually_of_forall_not (fun _ hx => hx.1 hx.2)
    (W.eventually_and hf (W.eventually_and hs hp))

theorem coupling_marginal {X : Type u} {V J : Ideal X} (hv : V.IsProper)
    (hu : J.IsUltrafilterDual) (hle : J.Le V) : V = J := by
  apply Ideal.ext
  intro P
  refine ⟨fun h => ?_,hle _⟩
  by_contra hn
  have hc := hle _ ((hu.small_or_compl_small P).resolve_left hn)
  exact hv (V.subset_small (V.union_small h hc) fun i _ => Classical.em (P i))

/-- Arbitrary predicate, with no restriction on its vertical
sections: the recurrence criterion is both necessary and sufficient. -/
theorem recurrentAlong_iff (hu : U.IsUltrafilterDual) (hd : D.IsUltrafilterDual) :
    RecurrentAlong U D P ↔
      ∃ W, SlalomCoupling U D W ∧ W.Eventually fun z => P z.1 z.2 := by
  refine ⟨fun h => ?_,fun ⟨_,hw,he⟩ => hw.recurrent he⟩
  let J : Ideal (I × ℕ) := {
    Small := fun A => ∃ S : Set ℕ, D.Eventually S ∧ U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ S → P i n → ¬ A (i,n)
    empty_small := ⟨univ,D.eventually_of_forall fun _ => trivial,
      U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ h => h⟩⟩
    subset_small := by
      rintro A B ⟨S,hs,he⟩ hb
      refine ⟨S,hs,U.eventually_mono he ?_⟩
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hl hn hp hz => hm n hl hn hp (hb _ hz)⟩
    union_small := by
      rintro A B ⟨S,hs,he⟩ ⟨T,ht,hf⟩
      refine ⟨S ∩ T,D.eventually_and hs ht,U.eventually_mono (U.eventually_and he hf) ?_⟩
      rintro i ⟨⟨m,hm⟩,l,hl⟩
      exact ⟨max m l,fun n hn hu hp hab =>
        hab.elim (hm n ((le_max_left _ _).trans hn) hu.1 hp)
          (hl n ((le_max_right _ _).trans hn) hu.2 hp)⟩ }
  have hj : J.IsProper := by
    rintro ⟨S,hs,he⟩
    apply hu.1.not_eventually_false
    apply U.eventually_mono (U.eventually_and he (h S hs))
    rintro i ⟨⟨m,hm⟩,hi⟩
    obtain ⟨n,⟨hs',hp⟩,hn⟩ := hi m
    exact hm n hn hs' hp trivial
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have hall : D.Eventually (univ : Set ℕ) := D.eventually_of_forall fun _ => trivial
  refine ⟨W,⟨hw,coupling_marginal (hw.1.pushforward _) hu ?_,
    coupling_marginal (hw.1.pushforward _) hd ?_,fun g => ?_⟩,?_⟩
  · intro S hs
    have he : U.Eventually fun i => ¬ S i := U.subset_small hs fun _ hi => not_not.mp hi
    exact hle (fun z => S z.1) ⟨univ,hall,U.eventually_mono he fun i hi =>
      ⟨0,fun _ _ _ _ => hi⟩⟩
  · intro S hs
    have he : D.Eventually fun n => ¬ S n := D.subset_small hs fun _ hi => not_not.mp hi
    exact hle (fun z => S z.2) ⟨{n | ¬ S n},he,U.eventually_of_forall fun _ =>
      ⟨0,fun _ _ hn _ => hn⟩⟩
  · exact hle _ ⟨univ,hall,U.eventually_of_forall fun i =>
      ⟨g i + 1,fun _ hn _ _ hh => hh hn⟩⟩
  exact hle _ ⟨univ,hall,U.eventually_of_forall fun _ =>
    ⟨0,fun _ _ _ hp hn => hn hp⟩⟩

end InfinitaryCombinatorics.PCF
