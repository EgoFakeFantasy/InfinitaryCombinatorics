import RestrictedStem

/-! Intersecting a finite side condition with the prescribed stock reflects compatibility. No completeness of the inclusion is needed. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
def Hereditary (M : Structure.{u}) (φ : BinarySchema 1) (w : M.Domain) :=
  ∀ s F H, Admits (M := M) φ w s F → M.MemberSubset H F → Admits (M := M) φ w s H

include Z in
theoremₛ natural (w : M.Domain) : Hereditary M natStemTest w := by
  intro s F H valid' sub
  obtain ⟨seq,finite,good⟩ := (nat_read Z w s F).mp valid'
  exact (nat_read Z w s H).mpr ⟨seq,ZF.finite_subset_l pairs zf finite sub,
    fun y hy => good y (sub y hy)⟩

include Z in
theoremₛ slaloms (w : M.Domain) : Hereditary M locStemTest w := by
  intro s F H valid' sub
  obtain_dep ⟨⟨n,hn,seq,room⟩,finite,good⟩ := (loc_read Z w s F).mp valid'
  refine (loc_read Z w s H).mpr ⟨⟨n,hn,seq,?_⟩,ZF.finite_subset_l pairs zf finite sub,
    fun y hy => good y (sub y hy)⟩
  rcases room with empty | ⟨o,i,X,Y,eo,si,sx,box,sz⟩
  · exact Or.inl (fun x hx => empty x (sub x hx))
  obtainₛ L,lh := ⟪X × H⟫ using pairs
  refine Or.inr ⟨o,i,X,L,eo,si,sx,lh,subset_size Z ?_ sz⟩
  intro p hp
  obtain_dep ⟨x,hx,y,hy,tag⟩ := (lh p).mp hp
  exact (box p).mpr ⟨x,hx,y,sub y hy,tag⟩

variable (down : Hereditary M φ w) (pos : Stem.Order_d φ χ₀ pairs w D T t)
  (part : Slice_d M R D T B V)
include down pos part

/-- Keep the entire stem. The trimmed condition still extends every
restricted condition extended by the original one. -/
theoremₛ trim (hd : M.mem p D) (ps : KPair_d M p s F) :
    ∃ q H, M.mem q B ∧ KPair_d M q s H ∧
      (∀ f, M.mem f F → M.mem f R → M.mem f H) ∧
      ∀ x, M.mem x B → ent p x T → ent q x V := by
  obtainₛ H,cap := ⟪f ∈ F | f ∈ R⟫
  obtain_dep ⟨q,qs⟩ := (pairs).total s H
  obtain_dep ⟨_,⟨_,_,_,_,_,_,_,py,box⟩,mem,_,edge,_⟩ := pos
  obtain_dep ⟨pool,u,G,pu,ok⟩ := (mem p).mp hd
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pu
  obtain_dep ⟨_,hs,_,hf,tag⟩ := (box p).mp pool
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps tag
  have sub : M.MemberSubset H F := fun x hx => ((cap x).mp hx).1
  have qd := (mem q).mpr ⟨(box q).mpr ⟨s,hs,H,
    (py H).mpr (fun x hx => (py F).mp hf x (sub x hx)),qs⟩,s,H,qs,down s F H ok sub⟩
  have qb := (part.1 q).mpr ⟨qd,s,H,qs,fun x hx => ((cap x).mp hx).2⟩
  refine ⟨q,H,qb,qs,fun f hf hr => (cap f).mpr ⟨hf,hr⟩,?_⟩
  intro x hx px
  obtain_dep ⟨xd,u,K,xu,kr⟩ := (part.1 x).mp hx
  obtain_dep ⟨_,_,_,_,_,_,ps',xu',us,kf,pay⟩ := (edge p x).mp px
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xu xu'
  exact (part.2 q x).mpr ⟨qb,hx,(edge q x).mpr
    ⟨qd,xd,s,H,u,K,qs,xu,us,fun f hf => (cap f).mpr ⟨kf f hf,kr f hf⟩,pay⟩⟩

theoremₛ chain (ccc : Ccc_d M pairs w D T D) : Ccc_d M pairs w B V B := by
  intro L ant
  have bd : M.MemberSubset B D := fun x hx => ((part.1 x).mp hx).1
  refine ccc L ⟨fun x hx => ⟨bd x (ant.1 x hx).1,Matrix.nz Z (bd x (ant.1 x hx).1)⟩,?_⟩
  intro x y hx hy cone
  obtain_dep ⟨p,⟨hp,_,px⟩,py⟩ := cone
  have spec := pos
  obtain_dep ⟨_,_,mem,_⟩ := spec
  obtain_dep ⟨_,s,F,ps,_⟩ := (mem p).mp hp
  obtain_dep ⟨q,_,hq,_,_,below⟩ := trim Z down pos part hp ps
  exact ant.2 x y hx hy ⟨q,⟨hq,Matrix.nz Z hq,below x (ant.1 x hx).1 px⟩,
    below y (ant.1 y hy).1 py⟩

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
