import MorassRejection
import MorassReverseTable
import MorassInjectionTable

/-! # The first injection in the constructible order

Only earlier candidates require a certificate. The certificates are
available through inverse entries, one lookup with the label and
another with the candidate.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FirstInjection_d / firstInjection_m (κ β T R f) in M using I :=
  ⟪f ∈ T ∧ Formula.satisfies_isInjectionFromTo_iff(f,β,κ) ∧
    ∀ r ∈ T, rd_entry0_sat_l(r,f,R) → ¬ Formula.satisfies_isInjectionFromTo_iff(r,β,κ)⟫

set_predicate Certified_d / certifiedGraph_m (κ β T R h) in M using I :=
  ⟪∃ f W, kpair_sat_l(h,f,W) ∧ FirstInjection_d(κ,β,T,R,f) ∧
    ∀ r ∈ T, rd_entry0_sat_l(r,f,R) →
      (∃ p, rd_entry0_sat_l(p,r,W)) ∧
      ∀ p, rd_entry0_sat_l(p,r,W) → Rejects_d(β,κ,r,p)⟫

set_predicate Catalog_d / catalog_m (κ θ T R C) in M using I :=
  ⟪∀ β ∈ θ, (∃ h, rd_entry0_sat_l(h,β,C)) ∧
    ∀ h, rd_entry0_sat_l(h,β,C) → Certified_d(κ,β,T,R,h)⟫

end

theoremₛ first_injection (Z : M.Models ZF) (o : Order R T) (m : M.mem f T)
    (inj : M.IsSetInjectionFromTo (pairs Z) f β κ) :
    ∃ g, FirstInjection_d (pairs Z) κ β T R g := by
  let I := pairs Z
  obtainₛ S, read := ⟪r ∈ T | Formula.satisfies_isInjectionFromTo_iff(r,β,κ)⟫ using I
  obtain ⟨g,gs,min⟩ := o.least S (fun r e => ((read r).mp e).1) ⟨f,(read f).mpr ⟨m,inj⟩⟩
  obtain ⟨gt,v⟩ := (read _).mp gs
  refine ⟨g,gt,v,?_⟩
  intro r rt rg a
  rcases min r ((read _).mpr ⟨rt,a⟩) with rfl|gr
  · exact o.irr _ rt rg
  exact o.asymm rt gt rg gr

theoremₛ catalog (Z : M.Models ZF) (ord : M.IsOrdinal θ) (o : Order R T) (tr : M.TransitiveSet T)
    (jt : M.mem J T) (table : InjectionTable_d (pairs Z) κ θ J) :
    ∃ C, Catalog_d (pairs Z) κ θ T R C := by
  let I := pairs Z
  obtainₛ A, a := ⟪T × T⟫ using I
  obtainₛ B, b := ⟪T ∪ θ⟫
  obtainₛ P, u := ⟪A ∪ B⟫
  obtainₛ D, d := ⟪P × T⟫ using I
  obtainₛ S, s := ⟪𝒫(D)⟫
  obtainₛ Y, y := ⟪T × S⟫ using I
  obtainₛ K, k := ⟪Y × θ⟫ using I
  obtainₛ C, read := ⟪z ∈ K | ∃ h β, kpair_sat_l(z,h,β) ∧ Certified_d(κ,β,T,R,h)⟫ using I
  refine ⟨C,?_⟩
  intro β bt
  constructor
  · obtain ⟨f,e⟩ := (table β bt).1
    obtain ⟨g,first⟩ := first_injection Z o (rd_entry_transitive_l tr jt e).1 ((table _ bt).2 f e)
    obtainₛ W, test := ⟪z ∈ D | ∃ p r, kpair_sat_l(z,p,r) ∧ Rejects_d(β,κ,r,p)⟫
    obtain ⟨h,hw⟩ := I.total g W
    obtain ⟨z,hz⟩ := I.total h β
    have ws := (s W).mpr (fun x m => ((test _).mp m).1)
    have hy := (y h).mpr ⟨g,first.1,W,ws,hw⟩
    refine ⟨h,z,hz,(read z).mpr ⟨(k _).mpr ⟨_,hy,_,bt,hz⟩,h,β,hz,g,W,hw,first,?_⟩⟩
    intro r rt rg
    constructor
    · obtain ⟨p,n⟩ := rejection Z (first.2.2 _ rt rg)
      have pp : M.mem p P := by
        apply (u _).mpr
        rcases n with ⟨m,_⟩|⟨m,_⟩|⟨q,m,t,v,l,_⟩
        · exact .inr ((b _).mpr (.inl (tr _ rt _ m)))
        · exact .inr ((b _).mpr (.inr (ord.transitive _ bt _ m)))
        exact .inl ((a _).mpr ⟨q,tr _ rt _ m,t,tr _ rt _ v,l⟩)
      obtain ⟨w,q⟩ := I.total p r
      exact ⟨p,w,q,(test _).mpr ⟨(d _).mpr ⟨p,pp,r,rt,q⟩,p,r,q,n⟩⟩
    rintro p ⟨w,q,m⟩
    obtain ⟨_,_,_,l,n⟩ := (test w).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M q l
    exact n
  rintro h ⟨z,l,m⟩
  obtain ⟨_,_,_,q,v⟩ := (read z).mp m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M l q
  exact v

end InfinitaryCombinatorics.Jensen.Morass
