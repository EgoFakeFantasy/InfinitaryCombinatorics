import Formalizations.MeetingMAD.GrammarEncoding

namespace Formalizations.MeetingMAD

open Set

noncomputable local instance (g : PrefixGrammar) (i : ℕ) : Decidable (Essential g i) := Classical.propDecidable _

/-- A numerical level fits into a physical square row if every one of
its finitely many active coordinate arities fits. -/
def LevelFit (g : PrefixGrammar) (k n : ℕ) : Prop :=
  (g.r k).length ≤ n ∧ ∀ i < (g.r k).length, natAt (g.r k) i ≤ n

theorem SlotsReady.length_eq {N : ℕ} {slots : List BoxSlot} {pools : BoxTuple}
    (h : SlotsReady N slots pools) : slots.length = pools.length := by
  induction slots generalizing pools with
  | nil => cases pools <;> simp [SlotsReady] at *
  | cons s ss ih => cases pools with
    | nil => exact False.elim h
    | cons X P => simpa using ih h.2

theorem SlotsReady.at {N : ℕ} {slots : List BoxSlot} {pools : BoxTuple}
    (h : SlotsReady N slots pools) (i : ℕ) (hi : i < slots.length) :
    if slots[i].free then N ≤ (partAt pools i).card
      else (partAt pools i).card = slots[i].arity := by
  induction i generalizing slots pools with
  | zero =>
    cases slots with
    | nil => simp at hi
    | cons s ss => cases pools with
      | nil => exact False.elim h
      | cons X P => exact h.1
  | succ i ih =>
    cases slots with
    | nil => simp at hi
    | cons s ss => cases pools with
      | nil => exact False.elim h
      | cons X P => exact ih h.2 (by simpa using hi)

structure GrammarEncoding (g : PrefixGrammar) (k n : ℕ) (Q : BoxTuple) where
  fit : LevelFit g k n
  ready : SlotsReady (2*n) (grammarSlots g k) Q
  maps : ℕ → ℕ ↪ ℕ
  strict : ∀ i, StrictMono (maps i)
  into : ∀ i < (g.r k).length, Essential g i → ∀ x ∈ Finset.range (2*n), maps i x ∈ partAt Q i

theorem exists_grammar_encoding (g : PrefixGrammar) (k n : ℕ) (Q : BoxTuple)
    (fit : LevelFit g k n) (ready : SlotsReady (2*n) (grammarSlots g k) Q) :
    Nonempty (GrammarEncoding g k n Q) := by
  classical
  have hl (i : ℕ) : ∃ f : ℕ ↪ ℕ, StrictMono f ∧
      (i < (g.r k).length → Essential g i → ∀ x ∈ Finset.range (2*n), f x ∈ partAt Q i) := by
    by_cases hi : i < (g.r k).length
    · by_cases he : Essential g i
      · have hi' : i < (grammarSlots g k).length := by rw [grammarSlots_length]; exact hi
        have hr := ready.at i hi'
        rw [(grammarSlots_at g k i hi').2.2.mpr he] at hr
        obtain ⟨f,hf,hm⟩ := ordered_range_embedding (2*n) (partAt Q i) hr
        exact ⟨f,hf,fun _ _ => hm⟩
      · exact ⟨Function.Embedding.refl _,strictMono_id,fun _ h => (he h).elim⟩
    · exact ⟨Function.Embedding.refl _,strictMono_id,fun h => (hi h).elim⟩
  choose f hf hm using hl
  exact ⟨⟨fit,ready,f,hf,hm⟩⟩

theorem GrammarEncoding.fixed_card {g k n Q} (E : GrammarEncoding g k n Q)
    (i : ℕ) (hi : i < (g.r k).length) (he : ¬Essential g i) :
    (partAt Q i).card = natAt (g.r k) i := by
  have hi' : i < (grammarSlots g k).length := by rw [grammarSlots_length]; exact hi
  have h := E.ready.at i hi'
  have hs := grammarSlots_at g k i hi'
  have hz : (grammarSlots g k)[i].free = false := Bool.eq_false_iff.mpr (fun h => he (hs.2.2.mp h))
  simp only [hz,Bool.false_eq_true,ite_false] at h
  exact h.trans hs.1

noncomputable def GrammarEncoding.encode {g k n Q} (E : GrammarEncoding g k n Q)
    (A : BoxTuple) : BoxTuple := by
  classical
  exact List.ofFn (fun i : Fin (g.r k).length =>
    if Essential g i then (takePart (partAt A i) (natAt (g.r k) i)).map (E.maps i)
    else partAt Q i)

theorem GrammarEncoding.encode_at {g k n Q} (E : GrammarEncoding g k n Q)
    (A : BoxTuple) (i : ℕ) (hi : i < (g.r k).length) :
    partAt (E.encode A) i = if Essential g i then (takePart (partAt A i) (natAt (g.r k) i)).map (E.maps i)
    else partAt Q i := by
  classical
  exact partAt_ofFn _ i hi

theorem GrammarEncoding.encode_length {g k n Q} (E : GrammarEncoding g k n Q) (A : BoxTuple) :
    (E.encode A).length = (g.r k).length := by simp [GrammarEncoding.encode]

theorem GrammarEncoding.member {g k n Q} (E : GrammarEncoding g k n Q)
    {A : BoxTuple} (hA : A ∈ SquareDomain n) : BoxMember (g.r k) Q (E.encode A) := by
  classical
  have hQlen : Q.length = (g.r k).length := E.ready.length_eq.symm.trans (grammarSlots_length g k)
  refine ⟨PartsSizes.of_at (E.encode_length A).symm ?_,PartsSubset.of_at ((E.encode_length A).trans hQlen.symm) ?_⟩
  · intro i hi
    rw [E.encode_at A i hi]
    by_cases he : Essential g i
    · rw [ite_eq_left he,Finset.card_map]
      exact (takePart_spec _ _ ((E.fit.2 i hi).trans_eq (partAt_square_card hA i (hi.trans_le E.fit.1)).symm)).2
    · rw [ite_eq_right he]
      exact E.fixed_card i hi he
  · intro i hi
    have hi' : i < (g.r k).length := by rwa [← E.encode_length A]
    rw [E.encode_at A i hi']
    by_cases he : Essential g i
    · rw [ite_eq_left he]
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact E.into i hi' he x (partAt_square_subset hA i (hi'.trans_le E.fit.1) (takePart_subset _ _ hx))
    · rw [ite_eq_right he]

/-- Low-prefix complete witness form of a square level. -/
theorem square_level_prefix_witness {n t : ℕ} {R : Set BoxTuple} (ht : 0 < t)
    (h : HasSquare n t R) : ∃ V : BoxTuple,
      PartsSizes (List.replicate t (2*t)) V ∧
      (∀ i < t, partAt V i ⊆ Finset.range (2*n)) ∧
      ∀ v, BoxMember (List.replicate t t) V v → ∃ leaf ∈ R ∩ SquareDomain n, PrefixMatch v leaf := by
  obtain ⟨htn,V,hV,hcl⟩ := h
  refine ⟨V,by simpa using hV,?_,fun v hv => prefixImage_match hv.1 htn (hcl v hv)⟩
  have hVV : PartsSubset V (List.replicate t (Finset.range (2*n))) := by
    apply complete_pools_subset (l := t) (a := t) (b := 2*t) (pools := V) (U := List.replicate t (Finset.range (2*n))) ht (by omega) (by simpa using hV) (by simp)
    intro v hv
    obtain ⟨a,ha,hm⟩ := prefixImage_match hv.1 htn (hcl v hv)
    have hlen : v.length = t := by simpa using hv.1.length_eq.symm
    apply PartsSubset.of_at (by simp [hlen])
    intro i hi
    have hit : i < t := by rwa [← hlen]
    have heq : partAt (List.replicate t (Finset.range (2*n))) i = Finset.range (2*n) := by
      simp [partAt,List.getElem?_eq_getElem (show i < (List.replicate t (Finset.range (2*n))).length by simpa using hit)]
    rw [heq]
    exact (hm.part_at i hi).1.trans (partAt_square_subset ha.2 i (hit.trans_le htn))
  intro i hi
  have heq : partAt (List.replicate t (Finset.range (2*n))) i = Finset.range (2*n) := by
    simp [partAt,List.getElem?_eq_getElem (show i < (List.replicate t (Finset.range (2*n))).length by simpa using hi)]
  simpa only [heq] using hVV.part_at i

end Formalizations.MeetingMAD