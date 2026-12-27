import Formalizations.CHBracket.StrongForcing

/-!
# Syntactic transfer from first-order forcing predictions

Haoxuan Ye

Countable completions can have nonstandard naturals. The only input
needed on the negative side is consistency with one existential
statement about a poset. With two predictions, the same enumerated
ground supplies both extensions. The implication true in the full
set universe is distinguished from a derivation in the ground theory.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}

abbrev Separation :=
  Consistent positive ∧ Consistent negative ∧
    Splits common Unordered.strong ∧ Splits ZFC Unordered.question

def Fork (T : YesMetaZFC.SetTheory.Theory) : Prop :=
  ∃ G Y N : Structure.{1}, Enumerated G ∧ G.Models T ∧ G.Models ZFC ∧
    GenericExtension G Y ∧ GenericExtension G N ∧ Y.Models positive ∧ N.Models negative

theorem fork {T : YesMetaZFC.SetTheory.Theory} (z : ∀ t, ZFC t → T t)
    (h : Consistent (add alternatives T)) : Fork T ∧ Separation := by
  obtain ⟨G,k,e⟩ := ground (.inr (z _ (.zf .extensionality))) h
  have m : G.Models T := ⟨k.1,fun t a => k.2 t (.inr a)⟩
  have n : G.Models ZFC := ⟨k.1,fun t a => m.2 t (z t a)⟩
  obtain ⟨p,q⟩ := (both_iff _ _).mp (k.2 alternatives (.inl rfl))
  obtain ⟨Y,i,u,v⟩ := realize n e p
  obtain ⟨N,j,s,t⟩ := realize n e q
  have y := positive_iff.mpr ⟨u,v⟩
  have a := negative_iff.mpr ⟨s,t⟩
  exact ⟨⟨G,Y,N,e,m,n,i,j,y,a⟩,separation y a⟩

theorem syntactic (h : Consistent (add (forceable noGoal) ZFC)) : Separation := by
  obtain ⟨G,k,e⟩ := ground (.inr (.zf .extensionality)) h
  have n : G.Models ZFC := ⟨k.1,fun t a => k.2 t (.inr a)⟩
  obtain ⟨N,_,s,t⟩ := realize n e (k.2 _ (.inl rfl))
  obtain ⟨_,y,_⟩ := positive_model_exists
  exact separation y (negative_iff.mpr ⟨s,t⟩)

theorem transfer_of_derivation {T : YesMetaZFC.SetTheory.Theory} (z : ∀ t, ZFC t → T t)
    (d : Derives T (forceable noGoal)) (h : Consistent T) : Separation := by
  obtain ⟨G,k,e⟩ := ground (z _ (.zf .extensionality)) h
  have n : G.Models ZFC := ⟨k.1,fun t a => k.2 t (z t a)⟩
  exact syntactic (FirstOrderSemantics.consistent_l
    (insert_model n (FirstOrderSemantics.sound_l k d)))

theorem strong_fork (h : IsStronglyRamsey κ) :
    Consistent (add alternatives strongTheory) ∧ Fork strongTheory ∧ Separation := by
  have k := insert_model (insert_model sets_zfc (Axiomatization.sentence.mpr ⟨κ,h⟩))
    (options_of_supply (stronglyRamsey_iff_supply.mp h))
  have a := FirstOrderSemantics.consistent_l k
  exact ⟨a,fork (fun _ h => .inr h) a⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
