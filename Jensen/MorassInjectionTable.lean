import MorassClubCharts

/-! # One relation coding injections for all labels below κ⁺

The same relation is a parameter in every hull. An inverse witness
for its β-fibre yields an injection of β into κ. An inverse witness
for that injection then recovers any requested earlier label.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate InjectionTable_d / injectionTable_m (κ θ G) in M using I :=
  ⟪∀ β ∈ θ, (∃ f, rd_entry0_sat_l(f,β,G)) ∧
    ∀ f, rd_entry0_sat_l(f,β,G) → Formula.satisfies_isInjectionFromTo_iff(f,β,κ)⟫

theoremₛ injection_table (Z : M.Models ZF) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ G, InjectionTable_d (pairs Z) κ θ G := by
  let I := pairs Z
  obtainₛ P, cart := ⟪θ × κ⟫ using I
  obtainₛ V, pow := ⟪𝒫(P)⟫
  obtainₛ T, prod := ⟪V × θ⟫ using I
  obtainₛ G, cut := ⟪z ∈ T | ∃ f β, kpair_sat_l(z,f,β) ∧ Formula.satisfies_isInjectionFromTo_iff(f,β,κ)⟫ using I
  refine ⟨G,?_⟩
  intro β bt
  constructor
  · obtain ⟨f,inj⟩ := (ht.2 β (ht.1.mem bt)).mp bt
    have fv : M.mem f V := by
      apply (pow f).mpr
      intro z m
      obtain ⟨x,y,k⟩ := inj.1.1.1 z m
      have e : M.PairMember I x y f := ⟨z,k,m⟩
      exact (cart z).mpr ⟨x,ht.1.transitive _ bt _ (inj.1.input_mem_of_pairMember e),
        y,inj.1.output_mem_of_pairMember e,k⟩
    obtain ⟨z,k⟩ := I.total f β
    exact ⟨f,z,k,(cut z).mpr ⟨(prod z).mpr ⟨f,fv,β,bt,k⟩,f,β,k,
      inj⟩⟩
  rintro f ⟨z,k,m⟩
  obtain ⟨_,_,_,a,g⟩ := (cut _).mp m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k a
  exact g

theoremₛ InjectionTable_d.recover (table : InjectionTable_d (pairs Z) κ θ G)
    (tr : M.TransitiveSet U) (read : Reads U E)
    (xu : M.MemberSubset X U) (cl : Shut_d E X)
    (gx : M.mem G X) (bt : M.mem β θ) (bx : M.mem β X) (ab : M.mem α β) :
    ∃ y, M.mem y κ ∧ ∀ Y, M.MemberSubset X Y → M.MemberSubset Y U →
      Shut_d E Y → M.mem y Y → M.mem α Y := by
  obtain ⟨f,e⟩ := (table β bt).1
  obtain ⟨g,m,a⟩ := read X xu cl G β gx bx ⟨f,(rd_entry_transitive_l tr (xu _ gx) e).1,e⟩
  have inj := (table β bt).2 _ a
  obtain ⟨y,yk,b⟩ := inj.1.2.2 _ ab
  refine ⟨y,yk,?_⟩
  intro Y xy yu c v
  obtain ⟨x,n,d⟩ := read Y yu c g y (xy _ m) v ⟨α,tr _ (xu _ bx) _ ab,b⟩
  exact inj.2 _ _ _ d b ▸ n

end InfinitaryCombinatorics.Jensen.Morass
