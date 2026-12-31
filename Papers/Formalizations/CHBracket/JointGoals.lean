import Formalizations.CHBracket.ArbitraryGround
import Formalizations.CHBracket.JointModels

/-!
# The two targets in an arbitrary first-order model

Over ZFC the full negative theory requires only the prescribed continuum
and the finite partition assertion. This reduction also works with
nonstandard finite ordinals. The positive side uses the same continuum.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}

def both (s t : Sentence) : Sentence :=
  ⟨.conj s.formula t.formula,s.freeClosed,t.freeClosed⟩

theorem both_iff (s t : Sentence) :
    M.SatisfiesSentence (both s t) ↔ M.SatisfiesSentence s ∧ M.SatisfiesSentence t := by
  rw [at_env _ M.nonempty.some,at_env s M.nonempty.some,at_env t M.nonempty.some]
  exact Formula.satisfies_conj_iff _ _ _

def yesGoal := both continuumTwo Unordered.strong
def noGoal := both continuumTwo Unordered.finite

theorem setting_of (z : M.Models ZFC) (c : M.SatisfiesSentence continuumTwo) : Setting M :=
  setting (canonical (ZFC.models_zf_l z)) z
    ((continuumTwo_sat_l _ z.1 _).mp ((at_env _ M.nonempty.some).mp c))

theorem positive_iff :
    M.Models positive ↔ M.Models ZFC ∧ M.SatisfiesSentence yesGoal := by
  constructor
  · intro m
    exact ⟨⟨m.1,fun t h => m.2 t (.inr (.inr (.inr (.inl h))))⟩,
      (both_iff _ _).mpr ⟨m.2 _ (.inr (.inr (.inl rfl))),m.2 _ (.inr (.inl rfl))⟩⟩
  rintro ⟨z,t⟩
  obtain ⟨c,y⟩ := (both_iff _ _).mp t
  have q : M.SatisfiesSentence Unordered.question := (implication_at _ _).mpr fun _ => y
  exact insert_model (insert_model (insert_model (setting_of z c).native c) y) q

theorem negative_iff :
    M.Models negative ↔ M.Models ZFC ∧ M.SatisfiesSentence noGoal := by
  constructor
  · intro m
    have a : M.Models common :=
      ⟨m.1,fun t h => m.2 t (.inr (.inr (.inr (.inr (.inr h)))))⟩
    exact ⟨⟨m.1,fun t h => a.2 t (.inr (.inl h))⟩,
      (both_iff _ _).mpr ⟨a.2 _ (.inl rfl),m.2 _ (.inr (.inr (.inr (.inl rfl))))⟩⟩
  rintro ⟨z,t⟩
  obtain ⟨c,f⟩ := (both_iff _ _).mp t
  have b := setting_of z c
  have w := ZFC.models_zf_l z
  have g := Unordered.misses_at w f
  have p := (Unordered.binary_at w).mpr ((binary_at z).mpr b.larger)
  have n := Unordered.excludes_spectrum w g
  have q : ¬ M.SatisfiesSentence Unordered.question :=
    fun r => n ((implication_at _ _).mp r ((native_notCH_at w).mp b.larger))
  have neg := (neg_iff M.nonempty.some _).mpr n
  have nq := (neg_iff M.nonempty.some _).mpr q
  exact insert_model (insert_model (insert_model (insert_model
    (insert_model (insert_model b.native c) neg) f) p) g) nq

theorem separation {N : Structure.{1}} (m : M.Models positive) (n : N.Models negative) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  have p : M.Models common := ⟨m.1,fun t k => m.2 t (.inr (.inr k))⟩
  have q : N.Models common := ⟨n.1,fun t k => n.2 t (.inr (.inr (.inr (.inr (.inr k)))))⟩
  exact ⟨FirstOrderSemantics.consistent_l m, FirstOrderSemantics.consistent_l n,
    split_of_models p q (m.2 _ (.inr (.inl rfl))) ((neg_iff N.nonempty.some _).mp
      (n.2 _ (.inr (.inr (.inr (.inr (.inl rfl))))))),
    split_of_models (positive_iff.mp m).1 (negative_iff.mp n).1 (m.2 _ (.inl rfl))
      ((neg_iff N.nonempty.some _).mp (n.2 _ (.inl rfl)))⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
