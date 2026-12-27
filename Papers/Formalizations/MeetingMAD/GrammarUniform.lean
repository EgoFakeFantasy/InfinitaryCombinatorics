import Formalizations.MeetingMAD.GrammarUniformPrep

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics

structure GrammarUniformEntry (g : PrefixGrammar) (height height' : ℕ → ℕ)
    (D D' : Bank BoxTuple) (n : ℕ) where
  m : ℕ
  hmn : n ≤ m
  target : GrammarMapEntry g height' D' m (height n)
  pad : ∀ A ∈ D n, padSquare m A ∈ SquareDomain m ∧ PrefixMatch A (padSquare m A)

theorem grammar_uniform_entry (g : PrefixGrammar) (height height' : ℕ → ℕ)
    (D D' : Bank BoxTuple) (hfin : ∀ n, (D n).Finite)
    (res : GrammarReserve g) (hD' : GrammarPositive g height' D') (n : ℕ) :
    Nonempty (GrammarUniformEntry g height height' D D' n) := by
  obtain ⟨m,hm,hfit,hpad⟩ := finite_row_padding g height D hfin n
  obtain ⟨E⟩ := grammar_map_entry g height' D' res hD' m (height n) hfit
  exact ⟨⟨m,hm,E,hpad⟩⟩

/-- Any finite tagged carrier in a fixed grammar embeds, rank-preservingly,
into every proper carrier of that grammar. In particular, the map's
physical target row is never earlier than its source row. -/
theorem grammar_uniform_map (g : PrefixGrammar) (height height' : ℕ → ℕ)
    (D D' : Bank BoxTuple) (hfin : ∀ n, (D n).Finite)
    (res : GrammarReserve g) (hD' : GrammarPositive g height' D') :
    ∃ f : Tagged D → Tagged D', (∀ p, p.val.1 ≤ (f p).val.1) ∧
      ∀ U : Set (Tagged D'), (grammarIdeal g height' D' res).Small (· ∈ U) →
        (grammarIdeal g height D res).Small (· ∈ f ⁻¹' U) := by
  classical
  let E : (n : ℕ) → GrammarUniformEntry g height height' D D' n :=
    fun n => Classical.choice (grammar_uniform_entry g height height' D D' hfin res hD' n)
  let f : Tagged D → Tagged D' := fun p => (E p.val.1).target.point (padSquare (E p.val.1).m p.val.2)
  refine ⟨f,fun p => ?_,fun U hU => ?_⟩
  · have h := ((E p.val.1).target.actual _ ((E p.val.1).pad p.val.2 p.property).1).1
    change p.val.1 ≤ (f p).val.1
    change (f p).val.1 = _ at h
    rw [h]
    exact (E p.val.1).hmn.trans (E p.val.1).target.late
  · change GrammarSmall g height' (trace D' U) at hU
    obtain ⟨K,N,hKN⟩ := hU
    refine ⟨K,N,fun n hn k hk hlev => ?_⟩
    let R := trace D (f ⁻¹' U) n
    let V := padSquare (E n).m '' R
    have hVdom : V ⊆ SquareDomain (E n).m := by
      rintro a ⟨b,hb,rfl⟩
      exact ((E n).pad b hb.choose).1
    have hV : PrefixLevel (g.r k) (g.e k) V := by
      obtain ⟨P,hP,hcl⟩ := hlev.2
      refine ⟨P,hP,fun t ht => ?_⟩
      obtain ⟨a,ha,hm⟩ := hcl t ht
      exact ⟨padSquare (E n).m a,⟨a,ha,rfl⟩,hm.trans ((E n).pad a ha.choose).2⟩
    have henc := (E n).target.enc.preserves_prefix_level hlev.1 hVdom hV
    obtain ⟨P,hP,hpc⟩ := henc
    apply hKN (E n).target.row (hn.trans ((E n).hmn.trans (E n).target.late)) k hk
    refine ⟨hlev.1.trans (E n).target.height_le,P,hP,fun t ht => ?_⟩
    obtain ⟨u,hu,hm⟩ := hpc t ht
    obtain ⟨v,hv,rfl⟩ := hu
    obtain ⟨a,ha,rfl⟩ := hv
    obtain ⟨hd,hs⟩ := ha
    let p : Tagged D := ⟨(n,a),hd⟩
    have hfa : f p ∈ U := hs
    have hf : f p = (E n).target.point (padSquare (E n).m a) := rfl
    obtain ⟨hr,hpre⟩ := (E n).target.actual _ ((E n).pad a hd).1
    have heq : (f p).val.1 = (E n).target.row := hf ▸ hr
    have hlegal : (f p).val.2 ∈ D' (E n).target.row := by simpa only [heq] using (f p).property
    refine ⟨(f p).val.2,⟨hlegal,?_⟩,?_⟩
    · have htag : (⟨((E n).target.row,(f p).val.2),hlegal⟩ : Tagged D') = f p :=
        Subtype.ext (Prod.ext heq.symm rfl)
      rw [htag]
      exact hfa
    · rw [hf]
      exact hm.trans hpre

theorem grammarIdeal_Kuniform (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (Q : Set (Tagged D))
    (hQ : (grammarIdeal g height D res).Positive Q) :
    ∃ f : Tagged D → Tagged D, (∀ p, f p ∈ Q) ∧
      (∀ U : Set (Tagged D), U.Finite → (f ⁻¹' U).Finite) ∧
      ∀ U : Set (Tagged D), (grammarIdeal g height D res).Small (· ∈ U) →
        (grammarIdeal g height D res).Small (· ∈ f ⁻¹' U) := by
  classical
  let D' := trace D Q
  have hD' : GrammarPositive g height D' := (grammarPositive_iff_not_small _ _ _).2 hQ
  obtain ⟨h,hl,hr⟩ := grammar_uniform_map g height height D D' hfin res hD'
  let inc : Tagged D' → Tagged D := fun p => ⟨p.val,p.property.choose⟩
  let f := inc ∘ h
  have hlate (p : Tagged D) : p.val.1 ≤ (f p).val.1 := hl p
  refine ⟨f,fun p => (h p).property.choose_spec,fun U hU => ?_,fun U hU => ?_⟩
  · obtain ⟨M,hM⟩ := (hU.image (fun p : Tagged D => p.val.1)).bddAbove
    exact (finite_tag_prefix hfin (M+1)).subset (fun p hp => by
      have h : (f p).val.1 ≤ M := hM ⟨f p,hp,rfl⟩
      have hp' := hlate p
      change p.val.1 < M+1
      omega)
  · apply hr (inc ⁻¹' U)
    change GrammarSmall g height (trace D' (inc ⁻¹' U))
    apply grammarSmall_mono ⟨0,fun n _ a ha => ?_⟩ hU
    obtain ⟨hd,hu⟩ := ha
    exact ⟨hd.choose,hu⟩

/-- Every proper finite tagged grammar ideal has positive
pseudointersections, with literal finite-error comparison. -/
theorem grammarIdeal_positive_diagonal (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g)
    (A : ℕ → Set (Tagged D)) (hp : ∀ n, (grammarIdeal g height D res).Positive (A n))
    (hsub : ∀ i j, i ≤ j → (A j \ A i).Finite) :
    ∃ T ⊆ A 0, (grammarIdeal g height D res).Positive T ∧ ∀ n, (T \ A n).Finite := by
  have htr : ∀ i j, i ≤ j → TailSubset (trace D (A j)) (trace D (A i)) :=
    fun i j hij => (tailSubset_trace_iff hfin _ _).2 (hsub i j hij)
  let good : ℕ → ℕ → Set BoxTuple → Prop := fun K n R => ∃ k > K, GrammarLevel g height n k R
  obtain ⟨T,hT,hpT,hsubT⟩ := rowPositive_diagonal good
    (fun K L n R h => fun ⟨k,hk,hlev⟩ => ⟨k,lt_of_le_of_lt h hk,hlev⟩)
    (fun n => trace D (A n)) (fun j => (grammarPositive_iff_not_small _ _ _).2 (hp j)) htr
  let S := assemble D T
  have hEq : trace D S = T := trace_assemble
    (fun n => (hT n).trans (trace_admissible D (A 0) n))
  refine ⟨S,?_,?_,fun n => ?_⟩
  · intro p hp
    exact (hT p.val.1 hp).choose_spec
  · change ¬GrammarSmall g height (trace D S)
    rw [hEq]
    exact (grammarPositive_iff_not_small _ _ _).1 hpT
  · apply (tailSubset_trace_iff hfin S (A n)).1
    rw [hEq]
    exact hsubT n

end Formalizations.MeetingMAD