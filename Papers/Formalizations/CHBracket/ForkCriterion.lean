import Formalizations.CHBracket.CohenEmpty
import Formalizations.CHBracket.StrongAlternatives

/-!
# Exactly when there is a common ground for the two answers

Over any theory extending ZFC, the consistency of the single negative
forcing prediction is necessary and sufficient for a countable common
ground. This criterion imposes no large cardinal requirement of its own.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

theorem forceable_iff_generic (z : M.Models ZFC) (count : Enumerated M) (t : Sentence) :
    M.SatisfiesSentence (forceable t) ↔
      ∃ N : Structure.{1}, GenericExtension M N ∧ N.Models ZFC ∧ N.SatisfiesSentence t := by
  refine ⟨realize z count,?_⟩
  rintro ⟨N,⟨h,B,R,g,O,gen,rfl⟩,_,u⟩
  obtain ⟨p,hp,f⟩ := (CountableModels.SetForcing.truth h O gen t).mpr u
  exact Cohen.below_condition z count O (gen.proper _ hp).1 f

theorem counter_equivalence :
    Derives ZFC (iffSentence (forceable noGoal) (forceable counterGoal)) := by
  apply derive_countable (.zf .extensionality)
  intro N z count
  rw [iff_at,forceable_iff_generic z count,forceable_iff_generic z count]
  refine ⟨?_,?_⟩
  · rintro ⟨Y,e,h,t⟩
    exact ⟨Y,e,h,(counter_iff.mp (negative_iff.mpr ⟨h,t⟩)).2⟩
  rintro ⟨Y,e,h,t⟩
  exact ⟨Y,e,h,(negative_iff.mp (counter_iff.mpr ⟨h,t⟩)).2⟩

theorem common_ground_iff (z : M.Models ZFC) (count : Enumerated M) :
    M.SatisfiesSentence (forceable noGoal) ↔
      ∃ Y N : Structure.{1}, GenericExtension M Y ∧ GenericExtension M N ∧
        Y.Models positive ∧ N.Models negative := by
  constructor
  · intro f
    obtain ⟨Y,e,m,s⟩ := realize z count (FirstOrderSemantics.sound_l z positive_in_zfc)
    obtain ⟨N,h,n,t⟩ := realize z count f
    exact ⟨Y,N,e,h,positive_iff.mpr ⟨m,s⟩,negative_iff.mpr ⟨n,t⟩⟩
  rintro ⟨_,N,_,h,_,n⟩
  exact (forceable_iff_generic z count noGoal).mpr ⟨N,h,negative_iff.mp n⟩

theorem fork_iff {T : YesMetaZFC.SetTheory.Theory} (inc : ∀ t, ZFC t → T t) :
    Fork T ↔ Consistent (add (forceable noGoal) T) := by
  constructor
  · rintro ⟨G,Y,N,c,m,z,e,h,p,n⟩
    exact FirstOrderSemantics.consistent_l
      (insert_model m ((common_ground_iff z c).mpr ⟨Y,N,e,h,p,n⟩))
  intro h
  obtain ⟨G,u,c⟩ := ground (.inr (inc _ (.zf .extensionality))) h
  have m : G.Models T := ⟨u.1,fun _ t => u.2 _ (.inr t)⟩
  have z : G.Models ZFC := ⟨m.1,fun _ t => m.2 _ (inc _ t)⟩
  obtain ⟨Y,N,e,f,p,n⟩ := (common_ground_iff z c).mp (u.2 _ (.inl rfl))
  exact ⟨G,Y,N,c,m,z,e,f,p,n⟩

theorem strong_fork_iff : Fork strongTheory ↔ Consistent strongTheory := by
  refine ⟨?_,fun h => (relative_fork h).2.1⟩
  rintro ⟨G,_,_,_,m,_⟩
  exact FirstOrderSemantics.consistent_l m


theorem forceable_of_true (t : Sentence) : Derives ZFC (implies t (forceable t)) := by
  apply derive_countable (.zf .extensionality)
  intro N z c
  apply (implication_at _ _).mpr
  intro h
  have u := ZFC.models_zf_l z
  obtain ⟨_,hw⟩ := ZF.exists_omega u
  obtain ⟨o,n,_⟩ := hw.1.1
  obtain ⟨B,R,s⟩ := cohen_spec_exists_l (pairing z) u o
  obtain ⟨_,_,O,⟨p,a,_⟩,_⟩ := cohen_spec_forcing_l N z s
  exact (forceable_iff _ z.1).mpr ⟨B,R,witness_of_all z c O ⟨p,a⟩
    fun _ g => (Cohen.empty_step z n s g t).mp h⟩

/-- This equivalence allows a trivial negative extension. The strongly Ramsey
construction above instead specifies the mixed iteration and its cardinal effects. -/
theorem zfc_fork_iff : Fork ZFC ↔ Consistent negative := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,n⟩
    exact FirstOrderSemantics.consistent_l n
  intro h
  obtain ⟨G,n,_⟩ := ground
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.zf .extensionality)))))))) h
  obtain ⟨z,t⟩ := negative_iff.mp n
  exact (fork_iff (fun _ a => a)).mpr (FirstOrderSemantics.consistent_l
    (insert_model z ((implication_at _ _).mp
      (FirstOrderSemantics.sound_l z (forceable_of_true noGoal)) t)))

theorem separation_iff : Separation ↔ Consistent negative := by
  refine ⟨fun h => h.2.1,fun h => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,p,n⟩ := zfc_fork_iff.mpr h
  exact separation p n

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
