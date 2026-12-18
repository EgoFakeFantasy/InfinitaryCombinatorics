import EDSelector

/-! Absoluteness uses the finite function theorem even for nonstandard lengths. We transfer responses to old sequences only. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full


theoremₛ image_stock (hw : M.IsOmega w) (hn : K₀.IsOmega (j₀ w))
    (ps : Stock_d pairs w μ θ P Y) :
    Stock_d (pairing C₀) (j₀ w) (j₀ μ) (j₀ θ) (j₀ P) (j₀ Y) := by
  obtain_dep ⟨S,V,L,K,stems,lists,mix,pal,box,col⟩ := ps
  exact ⟨j₀ S,j₀ V,j₀ L,j₀ K,
    image_fseq_l zf (ZFC.models_zf_l C₀) j₀ inj full hw hn stems,
    image_fseq_l zf (ZFC.models_zf_l C₀) j₀ inj full hw hn lists,
    image_product_l j₀ inj full mix,image_product_l j₀ inj full pal,
    image_product_l j₀ inj full box,image_product_l j₀ inj full col⟩

omit Z C₀ inj in
theoremₛ image_key (tag : key p s v c) :
    Matrix.Triple_d K₀ (j₀ p) (j₀ s) (j₀ v) (j₀ c) := by
  obtain_dep ⟨t,pair,mix⟩ := tag
  exact ⟨j₀ t,image_kpair_l j₀ full pair,image_kpair_l j₀ full mix⟩

theoremₛ image_paint (pa : Paint_d pairs μ P Y A) :
    Paint_d (pairing C₀) (j₀ μ) (j₀ P) (j₀ Y) (j₀ A) := by
  refine ⟨image_function_l j₀ inj full pa.1,?_⟩
  intro a b ab
  obtain_dep ⟨p,y,py,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full ab
  obtain_dep ⟨s,v,c,m,tag,fn,code⟩ := pa.2 p y py
  exact ⟨j₀ s,j₀ v,j₀ c,j₀ m,image_key j₀ full tag,image_function_l j₀ inj full fn,
    image_key j₀ full code⟩

theoremₛ pull_position {a b : K₀.Domain} (pos : Position_d K₀ (j₀ p) a b) :
    ∃ i j, Position_d M p i j ∧ j₀ i = a ∧ j₀ j = b := by
  obtain_dep ⟨_,_,_,⟨_,pair,mix⟩,ab⟩ := pos
  obtain_dep ⟨s,t,pt,rfl,rfl⟩ := image_kpair_pull_l kp C₀.1 j₀ inj full pair
  obtain_dep ⟨v,c,vc,rfl,rfl⟩ := image_kpair_pull_l kp C₀.1 j₀ inj full mix
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full ab
  exact ⟨i,j,⟨s,v,c,⟨t,pt,vc⟩,ij⟩,rfl,rfl⟩

theoremₛ image_reads (reads : Reads_d M R W) : Reads_d K₀ (j₀ R) (j₀ W) := by
  intro a b c abc i' j' pos
  obtain_dep ⟨h,f,z,resp,rfl,rfl,rfl⟩ := pull_mark Z C₀ j₀ inj full abc
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := pull_position Z C₀ j₀ inj full pos
  obtain_dep ⟨g,⟨t,pair,tj⟩,col⟩ := reads h f z resp i j ij
  have edge := image_entry_iff_l j₀ inj full (KP.exists_pair kp) C₀.1
  refine ⟨j₀ g,⟨j₀ t,image_kpair_l j₀ full pair,(edge _ _ _).mp tj⟩,?_⟩
  intro k' p' u' e p
  obtain_dep ⟨k,q,kq,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full e
  obtain_dep ⟨l,u,lu,eq,rfl⟩ := pull_position Z C₀ j₀ inj full p
  have same := inj eq
  subst l
  exact (edge _ _ _).mp (col k q u kq lu)

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
