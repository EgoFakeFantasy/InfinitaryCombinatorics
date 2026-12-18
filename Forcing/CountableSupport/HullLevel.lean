import HullCofinal

/-! Combining finitely many requirements on one and the same thinning. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
/-- External indexing only for the finite list of rounds.
The widths, orders, tower lengths, and all members of the
constructed towers are internal to the same ground. -/
structure Level (w ν : M.Domain) where
  width : M.Domain
  size : M.Domain
  length : M.Domain
  config : Parameters_d pairs w ν width size length

variable (a₀ : Level Z w ν)

include a₀ in
theoremₛ Level.omega : M.IsOmega w := a₀.config.1

theoremₛ Level.infinite : M.IsInfiniteCardinal pairs w a₀.size := a₀.config.2.2.1

theoremₛ Level.regular : M.IsRegularCardinal pairs a₀.length :=
  a₀.config.2.2.2.2.2.1

theoremₛ Level.width_lt : M.mem a₀.width a₀.size := a₀.config.2.2.2.1

theoremₛ Level.length_le : card a₀.length a₀.size :=
  a₀.config.2.2.2.2.2.2.1

/-- A property of the union obtained by requiring a seed
and two families of orders. It is retained when more such
requirements are imposed on the same construction. -/
def Ensures (a₀ : Level Z w ν) (P : M.Domain → Prop) : Prop :=
  ∃ A J R, card A a₀.size ∧ Orders_d pairs a₀.size J ∧ card R a₀.size ∧
    ∀ A' J' R' f H, M.MemberSubset A A' → M.MemberSubset J J' → M.MemberSubset R R' →
      Thinning_d pairs A' a₀.width a₀.size a₀.length J' R' f H → P H

variable {a₀ : Level Z w ν} {P₀ Q₀ : M.Domain → Prop}

theoremₛ Ensures.map (p : Ensures Z a₀ P₀) (g : ∀ H, P₀ H → Q₀ H) :
    Ensures Z a₀ Q₀ := by
  obtain_dep ⟨A,J,R,sa,sj,sr,ok⟩ := p
  exact ⟨A,J,R,sa,sj,sr,fun U V W f H a b c t => g H (ok U V W f H a b c t)⟩

theoremₛ union_size (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ)
    (a : card A θ) (b : card B θ) :
    ∃ C, card C θ ∧ M.MemberSubset A C ∧ M.MemberSubset B C := by
  obtainₛ C,un := ⟪A ∪ B⟫
  exact ⟨C,ZF.infinite_union_two_l pairs zf hw inf a b un,
    fun x hx => (un x).mpr (.inl hx),fun x hx => (un x).mpr (.inr hx)⟩

theoremₛ union_orders (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w θ)
    (a : Orders_d pairs θ A) (b : Orders_d pairs θ B) :
    ∃ C, Orders_d pairs θ C ∧ M.MemberSubset A C ∧ M.MemberSubset B C := by
  obtainₛ C,un := ⟪A ∪ B⟫
  refine ⟨C,⟨ZF.infinite_union_two_l pairs zf hw inf a.1 b.1 un,?_⟩,
    fun x hx => (un x).mpr (.inl hx),fun x hx => (un x).mpr (.inr hx)⟩
  rintro D E ⟨z,key,hz⟩
  rcases (un z).mp hz with ha | hb
  · exact a.2 D E ⟨z,key,ha⟩
  exact b.2 D E ⟨z,key,hb⟩

theoremₛ Ensures.and (p : Ensures Z a₀ P₀) (q : Ensures Z a₀ Q₀) :
    Ensures Z a₀ (fun H => P₀ H ∧ Q₀ H) := by
  obtain_dep ⟨A,J,R,sa,sj,sr,l⟩ := p
  obtain_dep ⟨B,K,V,sb,sk,sv,r⟩ := q
  have hw := Level.omega Z a₀
  have inf := Level.infinite Z a₀
  obtain_dep ⟨C,sc,ac,bc⟩ := union_size Z hw inf sa sb
  obtain_dep ⟨L,sl,jl,kl⟩ := union_orders Z hw inf sj sk
  obtain_dep ⟨U,su,ru,vu⟩ := union_size Z hw inf sr sv
  exact ⟨C,L,U,sc,sl,su,fun A' J' R' f H a b c t =>
    ⟨l A' J' R' f H (fun x h => a x (ac x h)) (fun x h => b x (jl x h))
      (fun x h => c x (ru x h)) t,
     r A' J' R' f H (fun x h => a x (bc x h)) (fun x h => b x (kl x h))
      (fun x h => c x (vu x h)) t⟩⟩

theoremₛ Ensures.realize (p : Ensures Z a₀ P₀) (r : Rule_d pairs ν F) :
    ∃ H, P₀ H ∧ Stable_d pairs ν F H ∧ card H a₀.size := by
  obtain_dep ⟨A,J,R,sa,sj,sr,ok⟩ := p
  obtain_dep ⟨f,H,thin,st⟩ := thinning Z a₀.config sa r sj sr
  obtain_dep ⟨G,h⟩ := thin.1
  exact ⟨H,ok A J R f H (fun _ h => h) (fun _ h => h) (fun _ h => h) thin,st,h.2.2.2.1⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
