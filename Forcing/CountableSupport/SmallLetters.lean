import SmallPullback

/-! Pull the existing Add(ω,ω) reading through the code. Compatible labels agree and every condition leaves arbitrarily late digits free. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
open Matrix
variable (pr : Coded_d pairs P Q o A X V t f)
include pr

theoremₛ lift_letters (w E : M.Domain) :
    ∃ L, ∀ p x, ent p x f → ∀ n, M.mem n w → ∀ m, M.mem m w →
      (Matrix.Letter_d M L p n m ↔ Matrix.Letter_d M E x n m) := by
  obtainₛ N,box := ⟪w × w⟫ using pairs
  obtainₛ U,un := ⟪P ∪ N⟫
  obtainₛ L,_r,law := ⟪p, u ∈ U | ∃ x, entry_sat_l(p,x,f) ∧ entry_sat_l(x,u,E)⟫ using pairs
  refine ⟨L,?_⟩
  intro p x px n hn m hm
  constructor
  · rintro ⟨u,tag,pu⟩
    obtain_dep ⟨_,_,y,py,yu⟩ := (law p u).mp pu
    exact ⟨u,tag,pr.1.1.1.2 p y x py px ▸ yu⟩
  rintro ⟨u,tag,xu⟩
  exact ⟨u,tag,(law p u).mpr ⟨(un p).mpr (.inl (pr.1.1.input_mem_of_pairMember px)),
    (un u).mpr (.inr ((box u).mpr ⟨n,hn,m,hm,tag⟩)),x,px,xu⟩⟩

theoremₛ free_letters (book : Matrix.Free_d M w X V E) :
    ∃ L, Matrix.Free_d M w P Q L := by
  obtain_dep ⟨L,read⟩ := lift_letters Z pr w E
  refine ⟨L,?_,?_⟩
  · intro p hp q hq n hn m hm k hk pair a d
    obtain_dep ⟨x,hx,px⟩ := pr.1.1.2.2 p hp
    obtain_dep ⟨y,hy,qy⟩ := pr.1.1.2.2 q hq
    exact book.1 x hx y hy n hn m hm k hk ((compatible Z pr px qy).mpr pair)
      ((read p x px n hn m hm).mp a) ((read q y qy n hn k hk).mp d)
  intro p hp k hk
  obtain_dep ⟨x,hx,px⟩ := pr.1.1.2.2 p hp
  obtain_dep ⟨n,hn,kn,fresh⟩ := book.2 x hx k hk
  refine ⟨n,hn,kn,?_⟩
  intro m hm
  obtain_dep ⟨y,hy,yx,word'⟩ := fresh m hm
  obtain_dep ⟨q,hq,qy⟩ := pr.1.2.1 y hy
  exact ⟨q,hq,(edge Z pr qy px).mp yx,(read q y qy n hn m hm).mpr word'⟩

omit pr in
theoremₛ cohen (hw : M.IsOmega w) (big : M.MemberSubset w θ)
    (kit : Kit_d pairs w γ μ θ P o Y A H W) :
    ∃ X V t f Q L, Cohen_spec_d pairs w X V ∧ Preord_d M X V ∧
      Top_d (M := M) X V t ∧ Coded_d pairs P Q o A X V t f ∧ Matrix.Free_d M w P Q L := by
  obtain_dep ⟨X,V,spec⟩ := cohen_spec_exists_l pairs zf w
  obtain_dep ⟨pre,t,ht,top'⟩ := cohen_spec_top_l pairs zf spec
  have size := compose_size Z (cohen_countable Z hw spec)
    (ZF.exists_inclusionInjection zf pairs big)
  obtain_dep ⟨f,proj⟩ := projection Z hw kit size ht
  obtain_dep ⟨Q,pull⟩ := code Z P V f
  have h : Coded_d pairs P Q o A X V t f := ⟨proj,pull⟩
  obtain_dep ⟨E,book⟩ := letter_book Z hw spec
  obtain_dep ⟨L,free⟩ := free_letters Z h book
  exact ⟨X,V,t,f,Q,L,spec,pre,⟨ht,top'⟩,h,free⟩

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
