import MorassBoundedLabels

/-! # Selection of the lower labels

Select a raw label if every strictly earlier label in the row has
cofinally many visits from selected labels. Taking the union of
all postfixed relations gives a fixed point directly. The endpoint
itself need not have cofinal visits.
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

set_predicate HitFrom_d / hitFromMorass_m (ω A D i h β) in M using I :=
  ⟪∃ δ, rd_entry0_sat_l(i,δ,D) ∧ Descends_d(ω,A,i,δ,h,β)⟫

set_predicate Often_d / oftenMorass_m (ω A D h β) in M using I :=
  ⟪∀ l ∈ h, ∃ i ∈ h, l ∈ i ∧ HitFrom_d(ω,A,D,i,h,β)⟫

set_predicate Supported_d / supportedLabel_m (ω κ θ d A D h β) in M using I :=
  ⟪RawLabel_d(ω,κ,θ,d,h,β) ∧
    ∀ α ∈ β, SmallLimit_d(ω,h,α) → Often_d(ω,A,D,h,α)⟫

set_predicate SelectedLabels_d / selectedLabels_m (ω κ θ d A D) in M using I :=
  ⟪∀ h β, rd_entry0_sat_l(h,β,D) ↔ Supported_d(ω,κ,θ,d,A,D,h,β)⟫

end

theoremₛ Supported_d.mono (p : Supported_d (pairs Z) ω κ θ d A D h β)
    (sub : ∀ i δ, Rd_entry_d i δ D → Rd_entry_d i δ E) :
    Supported_d (pairs Z) ω κ θ d A E h β := by
  refine ⟨p.1,?_⟩
  intro α ab sm l lh
  obtain ⟨i,ih,li,δ,m,v⟩ := p.2 _ ab sm _ lh
  exact ⟨i,ih,li,δ,sub _ _ m,v⟩

theoremₛ LabelSpace.select (data : LabelSpace Z ω κ θ d T A) :
    ∃ D, SelectedLabels_d (pairs Z) ω κ θ d A D := by
  let I := pairs Z
  obtainₛ D, _rel, read := ⟪h, β ∈ θ | ∃ E, rd_entry0_sat_l(h,β,E) ∧
    ∀ i δ, rd_entry0_sat_l(i,δ,E) → Supported_d(ω,κ,θ,d,A,E,i,δ)⟫ using I
  have add {E} (good : ∀ i δ, Rd_entry_d i δ E → Supported_d I ω κ θ d A E i δ)
      (i δ) (m : Rd_entry_d i δ E) : Rd_entry_d i δ D := by
    have r := (good _ _ m).1
    exact (read _ _).mpr ⟨data.ht.1.transitive _ r.2.1 _ r.sm.1,r.2.1,E,m,good⟩
  have good i δ (m : Rd_entry_d i δ D) : Supported_d I ω κ θ d A D i δ := by
    obtain ⟨_,_,E,n,h⟩ := (read _ _).mp m
    exact (h _ _ n).mono (add h)
  refine ⟨D,fun h β => ⟨good _ _,?_⟩⟩
  intro p
  obtain ⟨b,k⟩ := I.total h β
  obtainₛ E, union := ⟪D ∪ {b}⟫
  have sub : ∀ i δ, Rd_entry_d i δ D → Rd_entry_d i δ E := by
    rintro i δ ⟨t,l,n⟩
    exact ⟨t,l,(union _).mpr (.inl n)⟩
  refine add (E := E) ?_ h β ⟨b,k,(union _).mpr (.inr rfl)⟩
  rintro i δ ⟨t,l,n⟩
  rcases (union _).mp n with m|rfl
  · exact (good _ _ ⟨t,l,m⟩).mono sub
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact p.mono sub

structure Selection (Z : M.Models ZF) (ω κ θ d T A D : M.Domain) : Prop
    extends LabelSpace Z ω κ θ d T A where
  read : SelectedLabels_d (pairs Z) ω κ θ d A D

namespace Selection
variable (ctx : Selection Z ω κ θ d T A D)
include ctx

theoremₛ raw (m : Rd_entry_d h β D) : RawLabel_d (pairs Z) ω κ θ d h β :=
  ((ctx.read _ _).mp m).1

theoremₛ before (m : Rd_entry_d h β D) (ab : M.mem α β)
    (sm : SmallLimit_d (pairs Z) ω h α) : Often_d (pairs Z) ω A D h α :=
  ((ctx.read _ _).mp m).2 _ ab sm

theoremₛ down (m : Rd_entry_d h β D) (ab : M.mem α β)
    (sm : SmallLimit_d (pairs Z) ω h α) : Rd_entry_d h α D :=
  (ctx.read _ _).mpr ⟨ctx.earlier (ctx.raw m) ab sm,
    fun _ n => ctx.before m ((ctx.raw m).sm.2.1.transitive _ ab _ n)⟩

end Selection

end InfinitaryCombinatorics.Jensen.Morass
