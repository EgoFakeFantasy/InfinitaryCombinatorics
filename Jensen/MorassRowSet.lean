import MorassRowComparison

/-! # Collecting all the ordinal labellings

The index is bounded by κ and every graph by κ × θ.
Separation gives one set of row charts without a choice of representatives.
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

set_predicate LabelSet_d / labelSet_m (θ κ U B E G R) in M :=
  ⟪∀ i F, rd_entry0_sat_l(i,F,R) ↔ i ∈ κ ∧
    ∃ β ∈ θ, ∃ u, LabelRow_d(θ,κ,U,B,E,G,β,i,u,F)⟫

theoremₛ label_set (Z : M.Models ZF) (ko : M.IsOrdinal κ) (θ U B E G : M.Domain) :
    ∃ R, LabelSet_d θ κ U B E G R := by
  let I := pairs Z
  obtainₛ C, cart := ⟪κ × θ⟫ using I
  obtainₛ V, power := ⟪𝒫(C)⟫
  obtainₛ T, prod := ⟪κ × V⟫ using I
  obtainₛ R, cut := ⟪z ∈ T | ∃ i ∈ κ, ∃ F, kpair_sat_l(z,i,F) ∧
    ∃ β ∈ θ, ∃ u, LabelRow_d(θ,κ,U,B,E,G,β,i,u,F)⟫
  refine ⟨R,?_⟩
  intro i F
  constructor
  · rintro ⟨z,k,m⟩
    obtain ⟨_,_,ik,_,a,r⟩ := (cut z).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k a
    exact ⟨ik,r⟩
  rintro ⟨ik,β,bt,u,r⟩
  obtain ⟨uk,f⟩ := r.arrow
  have fv : M.mem F V := by
    apply (power F).mpr
    intro z m
    obtain ⟨x,xu,t,mt,k⟩ := f.fn.1 _ m
    exact (cart z).mpr ⟨x,ko.transitive _ uk _ xu,t,mt,k⟩
  obtain ⟨z,k⟩ := I.total i F
  exact ⟨z,k,(cut z).mpr ⟨(prod z).mpr ⟨i,ik,F,fv,k⟩,i,ik,F,k,β,bt,u,r⟩⟩

set_predicate EndsAt_d / endsAt_m (F α) in M :=
  ⟪(∃ x, rd_entry0_sat_l(x,α,F)) ∧
    ∀ y t, rd_entry0_sat_l(y,t,F) → Same_d(t,α) ∨ t ∈ α⟫

theoremₛ LabelRow_d.endpoint (r : LabelRow_d θ κ U B E G β i u F) : EndsAt_d F β := by
  refine ⟨r.last,?_⟩
  obtain ⟨_,_,_,c,_⟩ := r
  exact fun _ t m => ((c.2.2 t).mp ⟨_,m⟩).2

theoremₛ EndsAt_d.unique (a : EndsAt_d F α) (b : EndsAt_d F β) (Z : M.Models ZF)
    (bo : M.IsOrdinal β) : α = β := by
  obtain ⟨_,m⟩ := a.1
  obtain ⟨_,n⟩ := b.1
  rcases b.2 _ _ m with e|l
  · exact e
  rcases a.2 _ _ n with e|r
  · exact e.symm
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (bo.transitive _ l _ r)).elim

end InfinitaryCombinatorics.Jensen.Morass
