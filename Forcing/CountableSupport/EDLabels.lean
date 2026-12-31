import EDPromiseTransfer
import MatrixDecisions

/-! Conditions use a stem, an ordered list of side indices and an auxiliary coordinate. The colour forgets the list but keeps its length. -/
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Stock_d / stock_m (w μ θ P Y) in M using I₀ :=
  ⟪∃ S V L K, fseq_space_sat_l(w,w,S) ∧ fseq_space_sat_l(w,μ,V) ∧
    Formula.satisfies_isCartesianProduct_iff(L,V,θ) ∧
    Formula.satisfies_isCartesianProduct_iff(K,w,θ) ∧
    Formula.satisfies_isCartesianProduct_iff(P,S,L) ∧
    Formula.satisfies_isCartesianProduct_iff(Y,S,K)⟫

set_predicate Shade_d / shade_m (μ p y) in M using I₀ :=
  ⟪∃ s v c m, Matrix.triple_sat_l(p,s,v,c) ∧
    Formula.satisfies_isFunctionFromTo_iff(v,m,μ) ∧ Matrix.triple_sat_l(y,s,m,c)⟫

set_predicate Paint_d / paint_m (μ P Y A) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(A,P,Y) ∧
    ∀ p y, entry_sat_l(p,y,A) → Shade_d(μ,p,y)⟫
end

theoremₛ stock (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (more : M.IsInfiniteCardinal pairs w μ) (size : card θ μ) :
    ∃ P Y, Stock_d pairs w μ θ P Y ∧ card P μ ∧ card Y θ := by
  obtain_dep ⟨S,stems⟩ := ZF.fseq_space_exists_l pairs zf hw w
  obtain_dep ⟨V,lists⟩ := ZF.fseq_space_exists_l pairs zf hw μ
  obtainₛ L,mix := ⟪V × θ⟫ using pairs
  obtainₛ K,pal := ⟪w × θ⟫ using pairs
  obtainₛ P,ps := ⟪S × L⟫ using pairs
  obtainₛ Y,ys := ⟪S × K⟫ using pairs
  refine ⟨P,Y,⟨S,V,L,K,stems,lists,mix,pal,ps,ys⟩,?_,?_⟩
  · exact ZF.infinite_product_l pairs zf hw more (ZF.fseq_bound_l pairs zf hw more more.2 stems)
      (ZF.infinite_product_l pairs zf hw more
        (ZF.fseq_bound_l pairs zf hw more (reflexive_size Z μ) lists) size mix) ps
  exact ZF.infinite_product_l pairs zf hw big (ZF.fseq_bound_l pairs zf hw big big.2 stems)
    (ZF.infinite_product_l pairs zf hw big big.2 (reflexive_size Z θ) pal) ys

include Z in
theoremₛ key_unique (l : Matrix.Triple_d M x s v c) (r : Matrix.Triple_d M y s v c) :
    x = y := by
  obtain_dep ⟨t,xt,h₁⟩ := l
  obtain_dep ⟨u,yu,h₂⟩ := r
  have eq := kpair_unique_l M Z.1 h₁ h₂
  subst u
  exact kpair_unique_l M Z.1 xt yu

theoremₛ length_unique (f₁ : func v m μ) (f₂ : func v n μ) : m = n := by
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro hi
    obtain_dep ⟨j,_,ij⟩ := f₁.2.2 i hi
    exact f₂.input_mem_of_pairMember ij
  intro hi
  obtain_dep ⟨j,_,ij⟩ := f₂.2.2 i hi
  exact f₁.input_mem_of_pairMember ij

theoremₛ shade_unique (l : Shade_d pairs μ p x) (r : Shade_d pairs μ p y) : x = y := by
  obtain_dep ⟨s,v,c,m,tag,fn,key⟩ := l
  obtain_dep ⟨a,u,d,n,tag',gn,key'⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag tag'
  have eq := length_unique Z fn gn
  subst n
  exact key_unique Z key key'

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
