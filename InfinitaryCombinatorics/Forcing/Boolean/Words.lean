import InfinitaryCombinatorics.Forcing.Boolean.FiniteReading

/-! Every internal word of checked finite length is in the mixing
closure of the ground words of that length. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

abbrev Word := Σ n : ℕ, Fin n → ℕ

def word {n : ℕ} (s : Fin n → ℕ) : Name B :=
  family fun i : Fin n => ordered (num i.val) (num (s i))
def words : Name B := family fun i : Word => word i.2

namespace Point
variable (U : Point B)

theorem same_function {f g A C : U.model.Domain}
    (hf : U.model.IsSetFunctionFromTo U.pairs f A C)
    (hg : U.model.IsSetFunctionFromTo U.pairs g A C)
    (incl : ∀ a b, U.model.PairMember U.pairs a b f → U.model.PairMember U.pairs a b g) :
    f = g := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff U.extensional hf.1.1 hg.1.1
  intro a b
  refine ⟨incl a b,fun hab => ?_⟩
  obtain ⟨c,_,hc⟩ := hf.2.2 a (hg.input_mem_of_pairMember hab)
  rw [hg.1.2 _ _ _ hab (incl a c hc)]
  exact hc

theorem enumerated_function {J : Type} (a b : J → Name B)
    (sep : ∀ V : Point B, Function.Injective (fun j => V.proj (a j)))
    (nat : ∀ V : Point B, ∀ j, V.model.mem (V.proj (b j)) (V.proj naturals)) :
    U.model.IsSetFunctionFromTo U.pairs
      (U.proj (family fun j => ordered (a j) (b j))) (U.proj (family a)) (U.proj naturals) := by
  obtain ⟨fn,_⟩ := U.graph_onto a b id sep Function.surjective_id
  refine ⟨fn.1,fn.2.1,?_⟩
  have r := Reads.allOf b (p := fun x => Name.mem x naturals)
    (R := fun V x => V.model.mem x (V.proj naturals)) (fun x => Reads.mem x _)
  have sub := (r U).mp (U.mono U.top (le_iInf fun j =>
    le_of_points fun V _ => (V.mem _ _).mp (nat V j)))
  intro x hx
  obtain ⟨y,hy,e⟩ := fn.2.2 x hx
  exact ⟨y,sub y hy,e⟩

theorem word_entry {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    U.model.PairMember U.pairs (U.proj (num i.val)) (U.proj (num (s i))) (U.proj (word s)) :=
  ⟨_,U.ordered_code _ _,U.in_family (fun j : Fin n => ordered (num j.val) (num (s j))) i⟩

theorem word_fn {n : ℕ} (s : Fin n → ℕ) :
    U.model.IsSetFunctionFromTo U.pairs (U.proj (word s)) (U.proj (num n)) (U.proj naturals) := by
  rw [U.num_as_family]
  exact U.enumerated_function (fun i : Fin n => num i.val) (fun i => num (s i))
    (fun V i j e => Fin.ext (V.num_injective e)) (fun V _ => V.num_mem _)

theorem word_injective : Function.Injective (fun i : Word => U.proj (word i.2)) := by
  rintro ⟨n,s⟩ ⟨m,t⟩ e
  change U.proj (word s) = U.proj (word t) at e
  have f := U.word_fn s
  rw [e] at f
  have len : n = m := U.num_injective
    (Structure.IsDomainOf.eq U.extensional f.2.1 (U.word_fn t).2.1)
  subst m
  have same : s = t := by
    funext i
    have hi := U.word_entry s i
    rw [e] at hi
    exact U.num_injective (f.1.2 _ _ _ hi (U.word_entry t i))
  rw [same]

def wordRegion (x y : Name B) := value ((args y naturals).push x)
  (Formula.isFunctionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2))

theorem word_reads (x y : Name B) :
    Reads (wordRegion x y) (fun V =>
      V.model.IsSetFunctionFromTo V.pairs (V.proj x) (V.proj y) (V.proj naturals)) := by
  intro V
  unfold wordRegion
  rw [← V.truth,Formula.satisfies_isFunctionFromTo_iff V.pairs V.extensional]
  rfl

theorem mem_word_list {n : ℕ} (x : Name B) :
    U.model.mem (U.proj x) (U.proj (family (@word B _ n))) ↔
      U.model.IsSetFunctionFromTo U.pairs (U.proj x) (U.proj (num n)) (U.proj naturals) := by
  rw [U.mem,mem_family]
  constructor
  · intro h
    apply (word_reads _ _ U).mp
    refine U.mono h (iSup_le fun s => le_of_points fun V he => ?_)
    apply (word_reads _ _ V).mpr
    rw [(V.eq _ _).mpr he]
    exact V.word_fn s
  · intro f
    let q (i : Fin n) (a : ℕ) := entry (num i.val) (num a) x
    have possible (i : Fin n) : U.holds (⨆ a, q i a) := by
      apply (Reads.someOf num (p := fun y => entry (num i.val) y x)
        (R := fun V y => V.model.PairMember V.pairs (V.proj (num i.val)) y (V.proj x))
        (fun y => entry_reads _ y _) U).mpr
      exact f.2.2 _ (U.lt_num i.isLt)
    apply U.mono ((U.inf _ _).mpr ⟨(word_reads _ _ U).mpr f,U.finite_choice q possible⟩)
    rw [inf_iSup_eq]
    refine iSup_le fun s => le_iSup_of_le s (le_of_points fun V hv => ?_)
    rw [V.inf,word_reads,V.finite_meet] at hv
    apply (V.eq _ _).mp
    refine V.same_function hv.1 (V.word_fn s) ?_
    intro a b h
    obtain ⟨i,rfl⟩ := (V.num_cases n _).mp (hv.1.input_mem_of_pairMember h)
    rw [hv.1.1.2 _ _ _ h ((entry_reads _ _ _ V).mp (hv.2 i))]
    exact V.word_entry s i

theorem mem_words (a : U.model.Domain) :
    U.model.mem a (U.proj words) ↔ ∃ n, U.model.mem n (U.proj naturals) ∧
      U.model.IsSetFunctionFromTo U.pairs a n (U.proj naturals) := by
  obtain ⟨x,rfl⟩ := U.onto a
  have r := Reads.someOf num (p := wordRegion x)
    (R := fun V n => V.model.IsSetFunctionFromTo V.pairs (V.proj x) n (V.proj naturals))
    (word_reads x)
  refine Iff.trans ?_ (r U)
  rw [U.mem,words,mem_family]
  have e (n : ℕ) : wordRegion x (num n) = ⨆ s : Fin n → ℕ, Name.eqv x (word s) := by
    have eq (V : Point B) : V.holds (⨆ s : Fin n → ℕ, Name.eqv x (word s)) ↔ V.holds (wordRegion x (num n)) := by
      have q := (V.mem_word_list (n := n) x).trans (word_reads x _ V).symm
      rw [V.mem,mem_family] at q
      exact q
    exact le_antisymm (le_of_points fun V => (eq V).mpr) (le_of_points fun V => (eq V).mp)
  simp only [e,iSup_sigma]

end Point
end InfinitaryCombinatorics.Forcing.Boolean
