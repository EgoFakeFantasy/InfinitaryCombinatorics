import Formalizations.MeetingMAD.GrammarUniform

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics

/-- Every bounded-width one-leaf-per-row bank is grammar-small as soon
as some fixed coordinate ever has positive excess. -/
theorem grammar_single_leaf_small (g : PrefixGrammar) (height : ℕ → ℕ)
    (R : Bank BoxTuple) (hR : ∀ n, (R n).Subsingleton)
    (i : ℕ) (he : Essential g i) : GrammarSmall g height R := by
  obtain ⟨k₀,hk₀⟩ := he
  have hi₀ : i < (g.r k₀).length := by
    by_contra! hn
    have hn' : (g.e k₀).length ≤ i := by rw [← g.sameLength k₀]; exact hn
    simp [natAt,List.getElem?_eq_none hn'] at hk₀
  refine ⟨k₀,0,fun n _ k hk hlev => ?_⟩
  have hi : i < (g.r k).length := hi₀.trans_le (g.rmono k₀ k hk.le).take_length
  have he' : 0 < natAt (g.e k) i := hk₀.trans_le
    ((g.emono k₀ k hk.le).at_le i (by rw [← g.sameLength k₀]; exact hi₀))
  have hr : 0 < natAt (g.r k) i := by
    apply g.arityPositive k
    unfold natAt
    rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem _
  obtain ⟨P,hP,hcl⟩ := hlev.2
  obtain ⟨t,ht⟩ := (PartsSizes.fits_widths (g.sameLength k) hP).exists_tuple
  obtain ⟨a,ha,hm⟩ := hcl t ht
  obtain ⟨x,_,hf⟩ := level_first_window hi hP ht hm
  exact prefixLevel_no_fixed_first (g.sameLength k) hi hr he'
    (fun a' ha' => (hR n ha' ha).symm ▸ hf) hlev.2

theorem grammarIdeal_tall_of_essential (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (i : ℕ) (he : Essential g i) :
    SetIdeal.Tall (grammarIdeal g height D res) := by
  classical
  intro S hS
  have hex (N : ℕ) : ∃ p ∈ S, N ≤ p.val.1 := by
    by_contra! h
    exact hS ((finite_tag_prefix hfin N).subset (fun p hp => h p hp))
  choose p hp hrow using hex
  let a : ℕ → Tagged D := Nat.rec (p 0) (fun _ q => p (q.val.1+1))
  have hstrict : StrictMono (fun j => (a j).val.1) :=
    strictMono_nat_of_lt_succ (fun j => lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _))
  have ha (j : ℕ) : a j ∈ S := by cases j <;> exact hp _
  let T := Set.range a
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hx
    rw [← hj]
    exact ha j
  · exact Set.infinite_range_of_injective
      (fun j k h => hstrict.injective (congrArg (fun p : Tagged D => p.val.1) h))
  · change GrammarSmall g height (trace D T)
    apply grammar_single_leaf_small g height _ ?_ i he
    intro n u hu v hv
    obtain ⟨hdu,hmu⟩ := hu
    obtain ⟨hdv,hmv⟩ := hv
    change ∃ j, a j = (⟨(n,u),hdu⟩ : Tagged D) at hmu
    change ∃ k, a k = (⟨(n,v),hdv⟩ : Tagged D) at hmv
    obtain ⟨j,hj⟩ := hmu
    obtain ⟨k,hk⟩ := hmv
    have hEq : j = k := hstrict.injective ((congrArg (fun p : Tagged D => p.val.1) hj).trans
      (congrArg (fun p : Tagged D => p.val.1) hk).symm)
    subst k
    exact congrArg (fun p : Tagged D => p.val.2) (hj.symm.trans hk)

/-- If every coordinate is permanently trivial, each high witness
contains one single physical leaf that already witnesses its level. -/
theorem grammar_trivial_single_witness (g : PrefixGrammar) (hkzero : ∀ i, ¬Essential g i)
    {k : ℕ} {A : Set BoxTuple} (h : PrefixLevel (g.r k) (g.e k) A) :
    ∃ a ∈ A, PrefixLevel (g.r k) (g.e k) {a} := by
  obtain ⟨P,hP,hcl⟩ := h
  have hzero (i : ℕ) : natAt (g.e k) i = 0 := by
    by_contra hn
    exact hkzero i ⟨k,Nat.pos_of_ne_zero hn⟩
  have hPr : PartsSizes (g.r k) P := by
    apply PartsSizes.of_at ((widths_length (g.sameLength k)).symm.trans hP.length_eq)
    intro i hi
    rw [hP.card_at i (by rw [widths_length (g.sameLength k)]; exact hi),widths_at (g.sameLength k) i hi,hzero i,Nat.add_zero]
  obtain ⟨leaf,hl,hm⟩ := hcl P ⟨hPr,PartsSubset.refl _⟩
  refine ⟨leaf,hl,P,hP,fun t ht => ?_⟩
  have he : t = P := by
    apply List.ext_getElem (ht.1.length_eq.symm.trans hPr.length_eq)
    intro i hi hj
    have hi' : i < (g.r k).length := by rwa [ht.1.length_eq]
    have hEq : partAt t i = partAt P i := Finset.eq_of_subset_of_card_le (ht.2.part_at i)
      (by rw [ht.1.card_at i hi',hPr.card_at i hi'])
    simpa [partAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using hEq
  exact ⟨leaf,rfl,he.symm ▸ hm⟩

theorem grammarIdeal_not_tall_of_trivial (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D)
    (hz : ∀ i, ¬Essential g i) : ¬SetIdeal.Tall (grammarIdeal g height D res) := by
  classical
  choose row hrow lev hlev hL using hD
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with | 0 => 0 | l+1 => idx l+1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by rw [hidx (j+1)]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  let k := fun j => lev j (arg j)
  have hk (j : ℕ) : j < k j := hlev _ _
  have hlevel (j : ℕ) : GrammarLevel g height (idx j) (k j) (D (idx j)) := by rw [hidx]; exact hL _ _
  choose a ha hsingle using (fun j => grammar_trivial_single_witness g hz (hlevel j).2)
  let p : ℕ → Tagged D := fun j => ⟨(idx j,a j),ha j⟩
  have hinj : Function.Injective p := fun j l h => hstrict.injective (congrArg (fun x : Tagged D => x.val.1) h)
  intro tall
  obtain ⟨T,hT,hTi,hTs⟩ := tall (range p) (infinite_range_of_injective hinj)
  change GrammarSmall g height (trace D T) at hTs
  obtain ⟨K,N,hKN⟩ := hTs
  have hbig : ∃ j ≥ max K N, p j ∈ T := by
    by_contra! h
    apply hTi
    apply ((finite_Iio (max K N)).image p).subset
    intro x hx
    obtain ⟨j,rfl⟩ := hT hx
    exact ⟨j,lt_of_not_ge (fun hj => h j hj hx),rfl⟩
  obtain ⟨j,hj,ht⟩ := hbig
  apply hKN (idx j) ((le_max_right _ _).trans (hj.trans (hstrict.id_le j))) (k j)
    (lt_of_le_of_lt ((le_max_left _ _).trans hj) (hk j))
  refine ⟨(hlevel j).1,(hsingle j).mono ?_⟩
  rintro a' (rfl : a' = a j)
  exact ⟨ha j,ht⟩

theorem grammarIdeal_tall_iff_essential (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (hD : GrammarPositive g height D) :
    SetIdeal.Tall (grammarIdeal g height D res) ↔ ∃ i, Essential g i := by
  constructor
  · intro h
    by_contra! hn
    exact grammarIdeal_not_tall_of_trivial g height D res hD hn h
  · rintro ⟨i,hi⟩
    exact grammarIdeal_tall_of_essential g height D hfin res i hi

end Formalizations.MeetingMAD