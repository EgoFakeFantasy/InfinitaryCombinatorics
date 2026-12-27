import Formalizations.CHBracket.TwoSentence

/-!
# Completing an internal finite colouring below its Boolean value

For a checked natural number the members are the actual smaller
numerals. Off the specified Boolean value we use colour zero.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

theorem in_num (U : Point B) {n : ℕ} (j : Fin n) :
    U.model.mem (U.proj (num j.val)) (U.proj (num n)) :=
  (U.num_cases _ _).mpr ⟨j,rfl⟩

def finiteColor (a : I → Name B) (R : Name B) (b : B) (n : ℕ) [NeZero n]
    (le : b ≤ paintValue (num n) (family a) R) : ColorName I B (Fin n) where
  cell i j k := filled a R b i j k.val
  total i j := by
    refine top_unique (le_of_points fun U _ => (U.finite_join _).mpr ?_)
    by_cases hb : U.holds b
    · have paint := (readPaint _ _ _ U).mp (U.mono hb le)
      obtain ⟨x,hx,e⟩ := (paint _ (U.in_family a i) _ (U.in_family a j)).1
      obtain ⟨k,rfl⟩ := (U.num_cases n _).mp hx
      exact ⟨k,(filled_read _ _ _ _ _ _ _).mpr (.inl ⟨hb,e⟩)⟩
    exact ⟨0,(filled_read _ _ _ _ _ _ _).mpr (.inr ⟨rfl,hb⟩)⟩
  disjoint i j k l ne := by
    refine bot_unique (le_of_points fun U h => ?_)
    rw [U.inf,filled_read,filled_read] at h
    rcases h with ⟨⟨hb,e⟩|⟨t,hb⟩,⟨hb',e'⟩|⟨u,hb'⟩⟩
    · have paint := (readPaint _ _ _ U).mp (U.mono hb le)
      have eq := (paint _ (U.in_family a i) _ (U.in_family a j)).2.2 _
        (in_num U k) _ (in_num U l) e e'
      exact (ne (Fin.ext (U.num_injective eq))).elim
    · exact (hb' hb).elim
    · exact (hb hb').elim
    · exact (ne (Fin.ext (t.trans u.symm))).elim
  sym i j := by
    have step (i j : I) (k : Fin n) : filled a R b i j k.val ≤ filled a R b j i k.val := by
      refine le_of_points fun U h => (filled_read _ _ _ _ _ _ _).mpr ?_
      rcases (filled_read _ _ _ _ _ _ _).mp h with ⟨hb,e⟩|d
      · have paint := (readPaint _ _ _ U).mp (U.mono hb le)
        exact .inl ⟨hb,(paint _ (U.in_family a i) _ (U.in_family a j)).2.1 _ (in_num U k) e⟩
      exact .inr d
    exact funext fun k => le_antisymm (step i j k) (step j i k)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
