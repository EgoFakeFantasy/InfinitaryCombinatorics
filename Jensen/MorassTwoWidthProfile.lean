import MorassTwoSiteLaw

/-! # The widths of a diagram as a discrete family of rows

Forgetting comparisons retains every row width. This lets the clock
and union lemmas for ordinary sites work on diagrams whose comparisons
are realized by more than one split. Comparisons of the original
diagram are handled separately on the common tower.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

structure WidthProfile (B R Λ : M.Domain) : Prop where
  rows : Morass.Table_d R Λ
  same : ∀ i, M.mem i Λ → ∀ σ, (∃ A, Cell_d R i σ A) ↔ ∃ A, Cell_d B i σ A
  discrete : ∀ i j f, M.mem j Λ → ¬ Map_d R i j f

theoremₛ width_profile (Z : M.Models ZF) (tab : Morass.Table_d B Λ) :
    ∃ R, WidthProfile B R Λ := by
  let I := pairs Z
  obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtainₛ Y, _y, R, fn, read := ⟪i ∈ Λ ↦ z | ∃ σ A,
    Cell_d(B,i,σ,A) ∧ kpair_sat_l(z,σ,e)⟫ using I
  case total =>
    intro i il
    obtain ⟨σ,A,c⟩ := tab.cell il
    obtain ⟨_,k⟩ := I.total σ e
    exact ⟨_,σ,A,c,k⟩
  case unique =>
    rintro i il _ _ ⟨_,_,c,k⟩ ⟨_,_,d,l⟩
    obtain ⟨rfl,_⟩ := tab.eq il c d
    exact kpair_unique_l M Z.1 k l
  have pull {i σ A} (c : Cell_d R i σ A) : A = e ∧ ∃ D, Cell_d B i σ D := by
    obtain ⟨_,m,k⟩ := c
    obtain ⟨_,_,_,d,l⟩ := (read _ _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
    exact ⟨rfl,_,d⟩
  have put {i σ A} (il : M.mem i Λ) (c : Cell_d B i σ A) : Cell_d R i σ e := by
    obtain ⟨_,k⟩ := I.total σ e
    exact ⟨_,(read _ _).mpr ⟨il,_,_,c,k⟩,k⟩
  refine ⟨R,⟨?_,?_⟩,?_,?_⟩
  · intro i il
    obtain ⟨_,_,c⟩ := tab.cell il
    exact ⟨_,_,put il c⟩
  · intro i il _ _ _ _ c d
    obtain ⟨rfl,_,p⟩ := pull c
    obtain ⟨rfl,_,q⟩ := pull d
    exact ⟨(tab.eq il p q).1,rfl⟩
  · intro i il σ
    exact ⟨fun ⟨_,c⟩ => (pull c).2,fun ⟨_,c⟩ => ⟨_,put il c⟩⟩
  rintro _ _ _ _ ⟨_,_,_,c,_,_,m⟩
  exact empty _ ((pull c).1 ▸ m)

theoremₛ SiteState_d.profile (s : SiteState_d (pairs Z) κ B h D U i x f)
    (wp : WidthProfile B R Λ) (hl : M.mem h Λ) : SiteState_d (pairs Z) κ R h D U i x f := by
  refine ⟨s.1,s.2.1,s.2.2.1,?_⟩
  intro σ A c
  obtain ⟨_,d⟩ := (wp.same _ hl _).mp ⟨_,c⟩
  exact s.2.2.2 _ _ d

end InfinitaryCombinatorics.Jensen.MorassTwo
