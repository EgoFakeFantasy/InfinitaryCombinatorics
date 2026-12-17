import InfinitaryCombinatorics.Forcing.Boolean.PredictorCode

/-! Prediction uses the actual initial segment of the input function.
The Boolean evaluation ranges over all ground words of each length
after fullness, including nonconstant mixtures in the quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]


section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Prefix_d / prefix_m (w n s f) in M using I :=
  ⟪∀ i ∈ n, ∀ a ∈ w, Formula.satisfies_orderedPairMem_iff(i,a,s) →
    Formula.satisfies_orderedPairMem_iff(i,a,f)⟫

set_predicate Miss_d / miss_m (w f d t n) in M using I :=
  ⟪n ∈ d ∧ ∃ s, Formula.satisfies_isFunctionFromTo_iff(s,n,w) ∧ prefix_sat_l(w,n,s,f) ∧
    ∃ a ∈ w, Formula.satisfies_orderedPairMem_iff(n,a,f) ∧
      ¬ Formula.satisfies_orderedPairMem_iff(s,a,t)⟫

set_predicate Predicts_d / predicts_m (w f p) in M using I :=
  ⟪∃ d t, OrderedPairConvention.Interpretation.satisfies_code_iff(p,d,t) ∧
    ¬ ∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ miss_sat_l(w,f,d,t,n)⟫

end

def prefixEvent (f n s : Name B) := value (((args s f).push n).push naturals)
  (prefix_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))

theorem prefix_reads (f n s : Name B) :
    Reads (prefixEvent f n s) (fun U =>
      Prefix_d U.pairs (U.proj naturals) (U.proj n) (U.proj s) (U.proj f)) := by
  intro V
  unfold prefixEvent
  rw [← V.truth,prefix_sat_l V.pairs]
  rfl

theorem prefix_eq (f : Name B) {n : ℕ} (s : Fin n → ℕ) :
    prefixEvent f (num n) (word s) = prefixValue (rows f) s := by
  apply le_antisymm
  · refine le_iInf fun i => le_of_points fun V hv => ?_
    exact (entry_reads _ _ _ V).mpr (((prefix_reads _ _ _ V).mp hv) _
      (V.lt_num i.isLt) _ (V.num_mem _) (V.word_entry s i))
  · refine le_of_points fun V hv => (prefix_reads _ _ _ V).mpr ?_
    intro b hb a _ h
    obtain ⟨i,rfl⟩ := (V.num_cases _ _).mp hb
    rw [(V.word_fn s).1.2 _ _ _ h (V.word_entry s i)]
    exact (entry_reads _ _ _ V).mp (V.mono hv (iInf_le (fun i : Fin n => rows f i.val (s i)) i))

def missEvent (f d t n : Name B) :=
  value ((((args t n).push d).push f).push naturals)
    (miss_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))

theorem miss_reads (f d t n : Name B) :
    Reads (missEvent f d t n) (fun U =>
      Miss_d U.pairs (U.proj naturals) (U.proj f) (U.proj d) (U.proj t) (U.proj n)) := by
  intro V
  unfold missEvent
  rw [← V.truth,miss_sat_l V.pairs V.extensional]
  rfl

theorem miss_eq (f d t : Name B) (n : ℕ) :
    missEvent f d t (num n) = ⨆ s : Fin n → ℕ, ⨆ a : ℕ,
      bits d n ⊓ prefixValue (rows f) s ⊓ rows f n a ⊓ (entry (word s) (num a) t)ᶜ := by
  let p (x : Name B) := prefixEvent f (num n) x ⊓
    ⨆ a : ℕ, entry (num n) (num a) f ⊓ (entry x (num a) t)ᶜ
  let R := fun (V : Point B) x =>
    Prefix_d V.pairs (V.proj naturals) (V.proj (num n)) x (V.proj f) ∧
    ∃ a, V.model.mem a (V.proj naturals) ∧
      V.model.PairMember V.pairs (V.proj (num n)) a (V.proj f) ∧
      ¬ V.model.PairMember V.pairs x a (V.proj t)
  have read (x : Name B) : Reads (p x) (fun V => R V (V.proj x)) :=
    (prefix_reads _ _ _).conj (Reads.someOf num
      (p := fun a => entry (num n) a f ⊓ (entry x a t)ᶜ)
      (R := fun V a => V.model.PairMember V.pairs (V.proj (num n)) a (V.proj f) ∧
        ¬ V.model.PairMember V.pairs (V.proj x) a (V.proj t))
      (fun a => (entry_reads _ _ _).conj (entry_reads _ _ _).neg))
  have eq (V : Point B) : V.holds (missEvent f d t (num n)) ↔
      V.holds (bits d n ⊓ ⨆ s : Fin n → ℕ, p (word s)) := by
    rw [miss_reads,V.inf,bits,← V.mem,Reads.someOf (@word B _ n) (p := p) (R := R) read V]
    apply and_congr_right
    intro _
    refine exists_congr fun x => and_congr ?_ Iff.rfl
    obtain ⟨x,rfl⟩ := V.onto x
    exact (V.mem_word_list x).symm
  have e := le_antisymm (le_of_points fun V => (eq V).mp) (le_of_points fun V => (eq V).mpr)
  rw [e]
  simp only [p,prefix_eq,inf_iSup_eq,inf_assoc,rows]

end InfinitaryCombinatorics.Forcing.Boolean
