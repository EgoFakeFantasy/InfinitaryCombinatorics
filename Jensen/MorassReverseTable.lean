import MorassRowCardinals

/-! # Closing hulls under the forward direction of label injections

The schedule already supplies inverse witnesses. Put the reversed
relations into one table so that the same operation recovers
forward function values.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Flips_d / flips_m (f g) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,f) ↔ rd_entry0_sat_l(y,x,g)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReverseTable_d / reverseTable_m (κ θ D) in M using I :=
  ⟪∀ t ∈ θ, ∀ f, Formula.satisfies_isInjectionFromTo_iff(f,t,κ) →
     (∃ g, rd_entry0_sat_l(g,f,D)) ∧
     ∀ g, rd_entry0_sat_l(g,f,D) → Flips_d(f,g)⟫

theoremₛ reverse_table (Z : M.Models ZF) (o : M.IsOrdinal θ) (κ : M.Domain) :
    ∃ D, ReverseTable_d (pairs Z) κ θ D := by
  let I := pairs Z
  obtainₛ P, p := ⟪θ × κ⟫ using I
  obtainₛ Q, q := ⟪κ × θ⟫ using I
  obtainₛ A, a := ⟪𝒫(P)⟫
  obtainₛ B, b := ⟪𝒫(Q)⟫
  obtainₛ C, c := ⟪B × A⟫ using I
  obtainₛ D, d := ⟪z ∈ C | ∃ f g, kpair_sat_l(z,g,f) ∧ Flips_d(f,g)⟫
  refine ⟨D,?_⟩
  intro t tt f inj
  constructor
  · have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
    have fa : M.mem f A := by
      apply (a _).mpr
      intro z m
      obtain ⟨x,xt,y,yk,k⟩ := fn.1 _ m
      exact (p _).mpr ⟨x,o.transitive _ tt _ xt,y,yk,k⟩
    obtainₛ g, r := ⟪z ∈ Q | ∃ x y, kpair_sat_l(z,y,x) ∧ rd_entry0_sat_l(x,y,f)⟫
    have gb := (b g).mpr fun z m => ((r z).mp m).1
    obtain ⟨z,k⟩ := I.total g f
    refine ⟨g,z,k,(d z).mpr ⟨(c z).mpr ⟨g,gb,f,fa,k⟩,f,g,k,?_⟩⟩
    intro x y
    constructor
    · intro e
      obtain ⟨xt,yk⟩ := fn.bound_l e
      obtain ⟨w,l⟩ := I.total y x
      exact ⟨w,l,(r w).mpr ⟨(q w).mpr ⟨y,yk,x,o.transitive _ tt _ xt,l⟩,x,y,l,e⟩⟩
    rintro ⟨w,l,m⟩
    obtain ⟨_,_,_,v,e⟩ := (r _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l v
    exact e
  rintro g ⟨z,k,m⟩
  obtain ⟨_,_,_,l,e⟩ := (d _).mp m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact e

end InfinitaryCombinatorics.Jensen.Morass
