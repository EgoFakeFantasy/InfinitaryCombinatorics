import VerticalFunctions
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Enumeration and absoluteness of the actual range over intermediate models. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

/-- Turn an upper cardinal bound into an enumeration for a
nonempty set, inside the very model where the bound is given. -/
theoremₛ onto_of_size (ha : M.mem a A) (size : card A N) :
    ∃ f, func f N A ∧ M.IsRangeOf pairs A f := by
  obtain_dep ⟨j,fn,inj⟩ := size
  obtainₛ f,g,edge := ⟪i ∈ N ↦ y ∈ A | entry_sat_l(y,i,j) ∨
    ((¬ ∃ z, entry_sat_l(z,i,j)) ∧ y = a)⟫ using pairs
  case total =>
    intro i _
    by_cases h : ∃ z, ent z i j
    · obtain_dep ⟨y,yi⟩ := h
      exact ⟨y,.inl yi⟩
    exact ⟨a,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro i _ y z (yi | ⟨hy,ey⟩) (zi | ⟨hz,ez⟩)
    · exact inj _ _ _ yi zi
    · exact (hz ⟨y,yi⟩).elim
    · exact (hy ⟨z,zi⟩).elim
    exact ey.trans ez.symm
  case bound =>
    rintro i y _ (h | ⟨_,eq⟩)
    · exact fn.input_mem_of_pairMember h
    exact eq.symm ▸ ha
  refine ⟨f,g,?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨i,hi,yi⟩ := fn.2.2 y hy
    exact ⟨i,(edge i y).mpr ⟨hi,.inl yi⟩⟩
  rintro ⟨i,iy⟩
  exact g.output_mem_of_pairMember iy

/-- Ranges are absolute for the full membership embeddings of
prefix models, without needing an elementarity assumption. -/
theoremₛ image_range {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    (ran : M.IsRangeOf pairs A f) :
    L.IsRangeOf (kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) (ι A) (ι f) := by
  intro y
  constructor
  · intro hy
    obtain ⟨v,hv,rfl⟩ := (full A y).mp hy
    obtain_dep ⟨x,xv⟩ := (ran v).mp hv
    exact ⟨ι x,(image_entry_iff_l ι inj full (KP.exists_pair kp) z.1 _ _ _).mp xv⟩
  rintro ⟨x,u,key,uf⟩
  obtain ⟨p,hp,rfl⟩ := (full f u).mp uf
  obtain_dep ⟨a,v,tag,_,vy⟩ := image_kpair_pull_l kp z.1 ι inj full key
  exact (full A y).mpr ⟨v,(ran v).mpr ⟨a,p,tag,hp⟩,vy⟩

include Z in
theoremₛ range_in_image {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    {A : L.Domain} (ran : L.IsRangeOf
      (kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) A (ι f)) :
    ∃ X, ι X = A := by
  obtainₛ U,un := ⟪⋃f⟫
  obtainₛ V,uv := ⟪⋃U⟫
  obtainₛ X,cut := ⟪y ∈ V | ∃ x, entry_sat_l(x,y,f)⟫
  have read : M.IsRangeOf pairs X f := by
    intro y
    refine (cut y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain_dep ⟨x,p,⟨s,t,_,ht,hp⟩,pf⟩ := h
    exact (uv y).mpr ⟨t,(un t).mpr ⟨p,pf,(hp t).mpr (.inr rfl)⟩,(ht y).mpr (.inr rfl)⟩
  have law := image_range Z z ι inj full read
  exact ⟨X,z.1.eq_of_same_members _ _ fun y => (law y).trans (ran y).symm⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
