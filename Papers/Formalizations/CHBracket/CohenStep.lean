import Formalizations.CHBracket.CohenPositive
import Formalizations.CHBracket.StrongRelative

/-!
# Switching the answer while preserving the continuum

The switch uses only the fixed-continuum background. It applies in
particular to the negative extension of an enumerated strong ground.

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

theorem square_forcing (z : M.Models ZFC) (u : M.SatisfiesSentence continuumTwo) :
    ∃ B R, Cond_order_d M B R B ∧ (∃ p, M.mem p B ∧ p ≠ B) ∧
      ∀ g, Generic_d M B R B g →
        (extension_l M (ZFC.models_zf_l z) B R B g).Models positive := by
  have w := ZFC.models_zf_l z
  obtain ⟨ω,k,c,P,a⟩ := (continuumTwo_sat_l (pairing z) z.1 _).mp
    ((at_env _ M.nonempty.some).mp u)
  obtain ⟨J,h⟩ := KP.kprod_exists_l (ZF.modelsKP w) c c
  obtain ⟨B,R,d⟩ := cohen_spec_exists_l (pairing z) w J
  obtain ⟨_,_,O,e,_⟩ := cohen_spec_forcing_l M z d
  exact ⟨B,R,O,e,fun _ => Cohen.all_positive z a h d⟩

theorem positive_prediction (z : M.Models ZFC) (u : M.SatisfiesSentence continuumTwo)
    (count : Enumerated M) : M.SatisfiesSentence (forceable yesGoal) := by
  obtain ⟨B,R,O,⟨p,h,_⟩,v⟩ := square_forcing z u
  exact (forceable_iff _ z.1).mpr ⟨B,R,witness_of_all z count O ⟨p,h⟩
    fun g gen => (positive_iff.mp (v g gen)).2⟩

theorem continuum_positive : Derives (add continuumTwo ZFC) (forceable yesGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  exact positive_prediction ⟨n.1,fun t h => n.2 t (.inr h)⟩ (n.2 _ (.inl rfl)) count

theorem negative_positive : Derives negative (forceable yesGoal) := by
  apply LargeModels.complete (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.zf .extensionality))))))))
  intro N n
  obtain ⟨z,h⟩ := negative_iff.mp n
  exact FirstOrderSemantics.sound_l (insert_model z ((both_iff _ _).mp h).1) continuum_positive

theorem enumerated_extension {N : Structure.{1}} (u : Enumerated M) (ext : GenericExtension M N) :
    Enumerated N := by
  obtain ⟨f,t⟩ := u
  obtain ⟨z,B,R,g,_,_,rfl⟩ := ext
  exact extension_countable_l (B := B) (R := R) (z := B) (G := g) z f t

theorem switch (n : M.Models negative) (u : Enumerated M) :
    ∃ Y : Structure.{1}, Enumerated Y ∧ GenericExtension M Y ∧ Y.Models positive := by
  obtain ⟨Y,e,z,t⟩ := realize (negative_iff.mp n).1 u (FirstOrderSemantics.sound_l n negative_positive)
  exact ⟨Y,enumerated_extension u e,e,positive_iff.mpr ⟨z,t⟩⟩

theorem relative_chain (h : Consistent strongTheory) :
    ∃ G N Y : Structure.{1}, Enumerated G ∧ Enumerated N ∧ Enumerated Y ∧
      G.Models strongTheory ∧ GenericExtension G N ∧ N.Models negative ∧
      GenericExtension N Y ∧ Y.Models positive := by
  obtain ⟨G,N,u,m,e,n⟩ := relative_extension h
  have v := enumerated_extension u e
  obtain ⟨Y,w,t,y⟩ := switch n v
  exact ⟨G,N,Y,u,v,w,m,e,n,t,y⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
