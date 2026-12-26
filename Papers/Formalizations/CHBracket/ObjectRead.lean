import Formalizations.CHBracket.ObjectColor
import Formalizations.CHBracket.BooleanBracket

/-!
# Reading arbitrary internal colourings under a positive event

We complete a partial name to a partition on the whole algebra by
using colour zero off the event. The extension agrees with the internal
relation at each point containing the event.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

def sameSize (x y : Name B) : B := value (args x y)
  (Formula.equinumerous kpair_convention_l (.bound 0) (.bound 1))

theorem sameSize_read (x y : Name B) :
    Boolean.Reads (sameSize x y) (fun U => U.model.Equinumerous U.pairs (U.proj x) (U.proj y)) := by
  intro V
  rw [sameSize,← V.truth,Formula.satisfies_equinumerous_iff V.pairs V.extensional]
  rfl

def testsAll (R c : Name B) :=
  ⨅ A : Name B, (⨅ x, Name.mem x A ⇨ Name.mem x c) ⇨
    sameSize (ordName (ℵ₁ : Cardinal).ord) A ⇨ (⨅ n : ℕ, occurrence R A (num n))

theorem tests_read (R c : Name B) : Boolean.Reads (testsAll R c) (fun U =>
    ∀ A, U.model.MemberSubset A (U.proj c) →
      U.model.Equinumerous U.pairs (U.proj (ordName (ℵ₁ : Cardinal).ord)) A →
      ∀ n, U.model.mem n (U.proj naturals) → Hit_d U.pairs (U.proj R) A n) := by
  refine Reads.all (p := fun A => (⨅ x, Name.mem x A ⇨ Name.mem x c) ⇨
    sameSize (ordName (ℵ₁ : Cardinal).ord) A ⇨ (⨅ n : ℕ, occurrence R A (num n)))
    (R := fun U A => U.model.MemberSubset A (U.proj c) →
      U.model.Equinumerous U.pairs (U.proj (ordName (ℵ₁ : Cardinal).ord)) A →
      ∀ n, U.model.mem n (U.proj naturals) → Hit_d U.pairs (U.proj R) A n) (fun A => ?_)
  have r : Boolean.Reads (⨅ x, Name.mem x A ⇨ Name.mem x c)
      (fun V => V.model.MemberSubset (V.proj A) (V.proj c)) := fun V => (V.subset _ _).symm
  exact r.imp ((sameSize_read _ A).imp (all_hits R A))

def filled (a : I → Name B) (R : Name B) (b : B) (i j : I) (n : ℕ) :=
  (b ⊓ onEdge R (a i) (a j) (num n)) ⊔ if n = 0 then bᶜ else ⊥

variable {a : I → Name B} {R : Name B} {b : B}

theorem filled_read (U : Point B) (a : I → Name B) (R : Name B) (b : B)
    (i j : I) (n : ℕ) :
    U.holds (filled a R b i j n) ↔
      (U.holds b ∧ Edge_d U.pairs (U.proj R) (U.proj (a i)) (U.proj (a j)) (U.proj (num n))) ∨
      n = 0 ∧ ¬ U.holds b := by
  by_cases h : n = 0 <;> simp [filled,h,edge_read R (a i) (a j) _ U]

def completeColor (a : I → Name B) (R : Name B) (b : B)
    (le : b ≤ ⨅ i, ⨅ j, colorAt R (a i) (a j)) : ColorName I B ℕ where
  cell := filled a R b
  total i j := by
    refine top_unique (le_of_points fun U _ => ?_)
    by_cases hb : U.holds b
    · have sub := le.trans (iInf_le_of_le i (iInf_le_of_le j
        (show colorAt R (a i) (a j) ≤ ⨆ k, onEdge R (a i) (a j) (num k)
        from inf_le_left.trans inf_le_left)))
      apply U.mono hb
      calc b ≤ b ⊓ ⨆ k, onEdge R (a i) (a j) (num k) := le_inf le_rfl sub
           _ ≤ _ := by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_left
    exact U.mono ((filled_read U a R b i j 0).mpr (.inr ⟨rfl,hb⟩)) (le_iSup _ 0)
  disjoint i j n m ne := by
    refine bot_unique (le_of_points fun U h => ?_)
    rw [U.inf,filled_read,filled_read] at h
    rcases h with ⟨⟨hb,e⟩|⟨rfl,hb⟩,⟨hb',e'⟩|⟨rfl,hb'⟩⟩
    · have paint := (paint_read _ _ U).mp (U.mono hb le)
      have eq := (paint _ (U.in_family a i) _ (U.in_family a j)).2.2 _
        (U.num_mem n) _ (U.num_mem m) e e'
      exact (ne (U.num_injective eq)).elim
    · exact (hb' hb).elim
    · exact (hb hb').elim
    · exact (ne rfl).elim
  sym i j := by
    have step (i j : I) (n : ℕ) : filled a R b i j n ≤ filled a R b j i n := by
      refine le_of_points fun U h => (filled_read _ _ _ _ _ _ _).mpr ?_
      rcases (filled_read _ _ _ _ _ _ _).mp h with ⟨hb,e⟩|d
      · have paint := (paint_read _ _ U).mp (U.mono hb le)
        exact .inl ⟨hb,(paint _ (U.in_family a i) _ (U.in_family a j)).2.1 _ (U.num_mem n) e⟩
      exact .inr d
    exact funext fun n => le_antisymm (step i j n) (step j i n)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
