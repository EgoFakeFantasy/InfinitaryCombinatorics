import Formalizations.MeetingMAD.GrammarReserve
import Formalizations.MeetingMAD.FixedSlots

namespace Formalizations.MeetingMAD

open Set

/-- A coordinate either carries a single fixed prefix at every level,
or its excess tends to infinity. This numerical property is detected
in the grammar itself, not an additional smallness law. -/
def GrammarReserve (g : PrefixGrammar) : Prop :=
  ∀ i : ℕ, (∀ k, natAt (g.e k) i = 0) ∨ ∀ M, ∃ k, M ≤ natAt (g.e k) i

def Essential (g : PrefixGrammar) (i : ℕ) : Prop := ∃ k, 0 < natAt (g.e k) i

noncomputable def grammarSlots (g : PrefixGrammar) (k : ℕ) : List BoxSlot := by
  classical
  exact List.ofFn (fun i : Fin (g.r k).length =>
    ⟨natAt (g.r k) i,natAt (g.r k) i + natAt (g.e k) i,decide (Essential g i)⟩)

theorem grammarSlots_length (g : PrefixGrammar) (k : ℕ) :
    (grammarSlots g k).length = (g.r k).length := by simp [grammarSlots]

theorem grammarSlots_at (g : PrefixGrammar) (k i : ℕ) (hi : i < (grammarSlots g k).length) :
    (grammarSlots g k)[i].arity = natAt (g.r k) i ∧
    (grammarSlots g k)[i].width = natAt (g.r k) i + natAt (g.e k) i ∧
    ((grammarSlots g k)[i].free = true ↔ Essential g i) := by
  classical
  simp [grammarSlots]

theorem grammarSlots_arities (g : PrefixGrammar) (k : ℕ) :
    slotArities (grammarSlots g k) = g.r k := by
  apply List.ext_getElem
  · simp [slotArities,grammarSlots_length]
  · intro i h₁ h₂
    have hi : i < (grammarSlots g k).length := by rw [grammarSlots_length]; exact h₂
    rw [show (slotArities (grammarSlots g k))[i] = (grammarSlots g k)[i].arity from List.getElem_map _]
    rw [(grammarSlots_at g k i hi).1]
    simp [natAt,List.getElem?_eq_getElem h₂]

theorem grammarSlots_widths (g : PrefixGrammar) (k : ℕ) :
    slotWidths (grammarSlots g k) = widths (g.r k) (g.e k) := by
  apply List.ext_getElem
  · simp [slotWidths,grammarSlots_length,widths_length (g.sameLength k)]
  · intro i h₁ h₂
    have hi : i < (g.r k).length := by rw [← widths_length (g.sameLength k)]; exact h₂
    have hs : i < (grammarSlots g k).length := by rw [grammarSlots_length]; exact hi
    rw [show (slotWidths (grammarSlots g k))[i] = (grammarSlots g k)[i].width from List.getElem_map _]
    rw [(grammarSlots_at g k i hs).2.1,← widths_at (g.sameLength k) i hi]
    simp [natAt,List.getElem?_eq_getElem h₂]

theorem grammarSlots_law (g : PrefixGrammar) (k : ℕ) : SlotLaw (grammarSlots g k) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have hi' : i < (g.r k).length := by rw [← grammarSlots_length]; exact hi
  have h := grammarSlots_at g k i hi
  have hr : 0 < natAt (g.r k) i := by
    apply g.arityPositive k
    unfold natAt
    rw [List.getElem?_eq_getElem hi']
    exact List.getElem_mem _
  refine ⟨by rw [h.1]; exact hr,by rw [h.1,h.2.1]; omega,fun hf => ?_⟩
  have hz : natAt (g.e k) i = 0 := by
    by_contra! hpos
    have ht := h.2.2.mpr ⟨k,Nat.pos_of_ne_zero hpos⟩
    simp [hf] at ht
  rw [h.1,h.2.1,hz,Nat.add_zero]

theorem GrammarReserve.eventually (g : PrefixGrammar) (res : GrammarReserve g)
    {i : ℕ} (he : Essential g i) (M : ℕ) :
    ∃ N, ∀ n ≥ N, M ≤ natAt (g.e n) i := by
  obtain ⟨k,hk⟩ := he
  have hi : i < (g.e k).length := by
    by_contra! h
    simp [natAt,List.getElem?_eq_none h] at hk
  rcases res i with hzero | hbig
  · exact False.elim (by have := hzero k; omega)
  · obtain ⟨l,hl⟩ := hbig M
    have hml : M ≤ natAt (g.e (max k l)) i := by
      by_cases hli : i < (g.e l).length
      · exact hl.trans ((g.emono l _ (le_max_right _ _)).at_le i hli)
      · simp [natAt,List.getElem?_eq_none (le_of_not_gt hli)] at hl
        omega
    have hactive : i < (g.e (max k l)).length :=
      hi.trans_le (g.emono k _ (le_max_left _ _)).take_length
    exact ⟨max k l,fun n hn => hml.trans ((g.emono _ _ hn).at_le i hactive)⟩

theorem SlotsReady.of_at {N : ℕ} {slots : List BoxSlot} {pools : BoxTuple}
    (hlen : slots.length = pools.length)
    (h : ∀ i (hi : i < slots.length),
      if slots[i].free then N ≤ (partAt pools i).card
      else (partAt pools i).card = slots[i].arity) : SlotsReady N slots pools := by
  induction slots generalizing pools with
  | nil => cases pools <;> simp [SlotsReady] at *
  | cons s ss ih =>
    cases pools with
    | nil => simp at hlen
    | cons X ps =>
      refine ⟨h 0 (by simp),ih (by simpa using hlen) (fun i hi => ?_)⟩
      exact h (i+1) (by simpa using hi)

/-- At all sufficiently high levels, projecting a high witness onto a
fixed lower signature supplies large free pools, and exactly the unique
fixed pool in every inessential coordinate. -/
theorem grammar_project_slots (g : PrefixGrammar) (res : GrammarReserve g) (k N : ℕ) :
    ∃ H ≥ k, ∀ h ≥ H, ∀ pools, PartsSizes (widths (g.r h) (g.e h)) pools →
      SlotsReady N (grammarSlots g k) (projectedPools (g.r k) (g.r h) pools) := by
  classical
  have hlocal (i : ℕ) : ∃ M, ∀ n ≥ M, Essential g i → N ≤ natAt (g.e n) i := by
    by_cases he : Essential g i
    · obtain ⟨M,hM⟩ := res.eventually g he N
      exact ⟨M,fun n hn _ => hM n hn⟩
    · exact ⟨0,fun n hn h => (he h).elim⟩
  obtain ⟨M,hM⟩ := finite_tail_bounds _ hlocal (g.r k).length
  refine ⟨max k M,le_max_left _ _,fun h hh pools hp => ?_⟩
  have hkh : k ≤ h := (le_max_left _ _).trans hh
  have hproj := projectedPools_sizes (g.rmono k h hkh) (g.sameLength h) hp
  have hlenR : (g.r k).length ≤ (g.e h).length :=
    (g.rmono k h hkh).take_length.trans (Nat.le_of_eq (g.sameLength h))
  have hlen : (widths (g.r k) (g.e h)).length = (g.r k).length := by
    simp [widths,List.length_zipWith,min_eq_left hlenR]
  apply SlotsReady.of_at (by rw [grammarSlots_length,← hproj.length_eq,hlen])
  intro i hi
  have hi' : i < (g.r k).length := by rw [← grammarSlots_length]; exact hi
  have hc := hproj.card_at i (by rw [hlen]; exact hi')
  have hwidth : natAt (widths (g.r k) (g.e h)) i = natAt (g.r k) i + natAt (g.e h) i := by
    unfold natAt widths
    have hiE : i < (g.e h).length := hi'.trans_le hlenR
    simp only [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hiE]
    rw [List.getElem?_eq_getElem (by change i < (widths (g.r k) (g.e h)).length; rw [hlen]; exact hi'),List.getElem_zipWith]
    rfl
  rw [hc,hwidth]
  have hslot := grammarSlots_at g k i hi
  by_cases hfree : (grammarSlots g k)[i].free = true
  · simp only [hfree,ite_true]
    exact (hM h ((le_max_right _ _).trans hh) i (le_of_lt hi') (hslot.2.2.mp hfree)).trans
      (Nat.le_add_left _ _)
  · rw [show (grammarSlots g k)[i].free = false from Bool.eq_false_iff.mpr hfree]
    simp only [Bool.false_eq_true,ite_false]
    have hz : natAt (g.e h) i = 0 := by
      by_contra! hpos
      exact hfree (hslot.2.2.mpr ⟨h,Nat.pos_of_ne_zero hpos⟩)
    rw [hz,Nat.add_zero,hslot.1]

/-- A high full level cannot be colored by two bounded-rank families:
finite Ramsey on the essential coordinates, and literal fixed tuples
on all other coordinates, gives a full lower witness in one side. -/
theorem grammar_two_color (g : PrefixGrammar) (res : GrammarReserve g) (k : ℕ) :
    ∃ H ≥ k, ∀ h ≥ H, ∀ A B : Set BoxTuple, PrefixLevel (g.r h) (g.e h) (A ∪ B) →
      PrefixLevel (g.r k) (g.e k) A ∨ PrefixLevel (g.r k) (g.e k) B := by
  classical
  obtain ⟨N,hN⟩ := finite_box_ramsey_fixed (γ := Bool) (grammarSlots g k) (grammarSlots_law g k)
  obtain ⟨H,hH,hready⟩ := grammar_project_slots g res k N
  refine ⟨H,hH,fun h hh A B hlev => ?_⟩
  obtain ⟨P,hP,hcl⟩ := hlev
  let Q := projectedPools (g.r k) (g.r h) P
  have hkh := hH.trans hh
  have hpr (t : BoxTuple) (ht : BoxMember (g.r k) Q t) : ∃ leaf ∈ A ∪ B, PrefixMatch t leaf := by
    obtain ⟨u,hu,hum⟩ := (prefixBox_projection (g.rmono k h hkh)
      (PartsSizes.fits_widths (g.sameLength h) hP) ht.1).1 ht.2
    obtain ⟨leaf,hl,hm⟩ := hcl u hu
    exact ⟨leaf,hl,hum.trans hm⟩
  let c : BoxTuple → Bool := fun t => decide (∃ leaf ∈ A, PrefixMatch t leaf)
  obtain ⟨U,hU,hsub,b,hb⟩ := hN Q (hready h hh P hP) c
  rw [grammarSlots_widths] at hU
  have hb' (t : BoxTuple) (ht : BoxMember (g.r k) U t) : c t = b := by
    apply hb
    rwa [grammarSlots_arities]
  cases b with
  | true =>
    left
    refine ⟨U,hU,fun t ht => ?_⟩
    exact of_decide_eq_true (hb' t ht)
  | false =>
    right
    refine ⟨U,hU,fun t ht => ?_⟩
    obtain ⟨leaf,hleaf,hm⟩ := hpr t ⟨ht.1,ht.2.trans hsub⟩
    rcases hleaf with hla | hlb
    · have htrue : c t = true := decide_eq_true ⟨leaf,hla,hm⟩
      exact False.elim (Bool.noConfusion (htrue.symm.trans (hb' t ht)))
    · exact ⟨leaf,hlb,hm⟩

theorem grammarSmall_mono {g : PrefixGrammar} {height : ℕ → ℕ} {A B : Bank BoxTuple}
    (hsub : TailSubset A B) (hB : GrammarSmall g height B) : GrammarSmall g height A := by
  obtain ⟨K,N,hN⟩ := hB
  obtain ⟨L,hL⟩ := hsub
  exact ⟨K,max N L,fun n hn k hk h => hN n (by omega) k hk
    ⟨h.1,h.2.mono (hL n (by omega))⟩⟩

theorem grammarSmall_union (g : PrefixGrammar) (res : GrammarReserve g) (height : ℕ → ℕ)
    (A B : Bank BoxTuple) (ha : GrammarSmall g height A) (hb : GrammarSmall g height B) :
    GrammarSmall g height (fun n => A n ∪ B n) := by
  obtain ⟨KA,NA,hA⟩ := ha
  obtain ⟨KB,NB,hB⟩ := hb
  let k := max KA KB + 1
  obtain ⟨H,hH,hc⟩ := grammar_two_color g res k
  refine ⟨H,max NA NB,fun n hn h hh hlev => ?_⟩
  rcases hc h (le_of_lt hh) (A n) (B n) hlev.2 with hla | hlb
  · exact hA n (by omega) k (by dsimp [k]; omega) ⟨hH.trans ((le_of_lt hh).trans hlev.1),hla⟩
  · exact hB n (by omega) k (by dsimp [k]; omega) ⟨hH.trans ((le_of_lt hh).trans hlev.1),hlb⟩

/-- The numerical reserve condition is necessary for finite union
closure whenever the full actual carrier attains arbitrarily high levels. -/
theorem grammarReserve_of_union (g : PrefixGrammar) (height : ℕ → ℕ)
    (D : Bank BoxTuple) (hD : GrammarPositive g height D)
    (hunion : ∀ A B : Bank BoxTuple, (∀ n, A n ⊆ D n) → (∀ n, B n ⊆ D n) →
      GrammarSmall g height A → GrammarSmall g height B → GrammarSmall g height (fun n => A n ∪ B n)) :
    GrammarReserve g := by
  classical
  intro i
  by_cases hz : ∀ k, natAt (g.e k) i = 0
  · exact Or.inl hz
  · right
    by_contra! hbound
    obtain ⟨M,hM⟩ := hbound
    push Not at hz
    obtain ⟨k,hk⟩ := hz
    have hi : i < (g.r k).length := by
      by_contra! h
      have hi' : (g.e k).length ≤ i := by rw [← g.sameLength k]; exact h
      simp [natAt,List.getElem?_eq_none hi'] at hk
    obtain ⟨C,hC,hs,hpos⟩ := bounded_positive_excess_obstruction g height D hD i k M hi
      (Nat.pos_of_ne_zero hk) (fun l _ => (hM l).le)
    let U : Finset (Fin (M+1)) → Bank BoxTuple := fun E n => ⋃ j ∈ (↑E : Set (Fin (M+1))), C j n
    have hU (E : Finset (Fin (M+1))) : ∀ n, U E n ⊆ D n := by
      intro n x hx
      obtain ⟨j,hj,hx'⟩ := Set.mem_iUnion₂.mp hx
      exact hC j n hx'
    have hempty : GrammarSmall g height (U ∅) := by
      refine ⟨0,0,fun n _ k _ h => ?_⟩
      obtain ⟨pools,hP,hcl⟩ := h.2
      obtain ⟨t,ht⟩ := (PartsSizes.fits_widths (g.sameLength k) hP).exists_tuple
      obtain ⟨leaf,hl,_⟩ := hcl t ht
      simp [U] at hl
    have hUs (E : Finset (Fin (M+1))) : GrammarSmall g height (U E) := by
      induction E using Finset.induction_on with
      | empty => exact hempty
      | @insert j E hn ih =>
        apply grammarSmall_mono ⟨0,fun n _ => ?_⟩ (hunion (C j) (U E) (hC j) (hU E) (hs j) ih)
        intro x hx
        obtain ⟨l,hl,hx'⟩ := Set.mem_iUnion₂.mp hx
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact Or.inl hx'
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨l,hl,hx'⟩)
    obtain ⟨K,N,hKN⟩ := hUs Finset.univ
    obtain ⟨n,hn,k,hk,h⟩ := hpos K N
    apply hKN n hn k hk
    refine ⟨h.1,h.2.mono ?_⟩
    intro x hx
    obtain ⟨j,hx'⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hx'⟩

end Formalizations.MeetingMAD