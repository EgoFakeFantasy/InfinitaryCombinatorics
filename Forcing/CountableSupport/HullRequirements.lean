import HullLevel

/-! Preserving directedness and lowering the cofinality bound in one round. -/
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
theoremₛ empty_orders (θ : M.Domain) : ∃ J, Orders_d pairs θ J := by
  obtainₛ J,empty := ⟪∅[M]⟫
  refine ⟨J,ZF.exists_inclusionInjection zf pairs (fun x hx => (empty x hx).elim),?_⟩
  rintro D E ⟨z,_,hz⟩
  exact (empty z hz).elim

theoremₛ edge_mono (sub : M.MemberSubset J R) (hit : ent D E J) : ent D E R := by
  obtain_dep ⟨z,key,hz⟩ := hit
  exact ⟨z,key,sub z hz⟩

variable (a₀ : Level Z w ν)

theoremₛ keep_seed (size : card A a₀.size) : Ensures Z a₀ (M.MemberSubset A) := by
  obtain_dep ⟨J,sj⟩ := empty_orders Z a₀.size
  refine ⟨A,J,A,size,sj,size,fun _ _ _ _ _ sub _ _ thin => ?_⟩
  obtain_dep ⟨G,h⟩ := thin.1
  exact fun x hx => h.2.2.2.2 x (sub x hx)

theoremₛ keep_directed (dir : Cones.Directed_d pairs D E κ)
    (ok : ord κ) (lo : M.MemberSubset κ a₀.length) (le : card κ a₀.width) :
    Ensures Z a₀ (fun H => ∀ X, Trace_d M D H X → Cones.Directed_d pairs X E κ) := by
  obtain_dep ⟨J,sj⟩ := empty_orders Z a₀.size
  obtain_dep ⟨z,tag⟩ := (pairs).total D E
  obtain_dep ⟨R,one,sr⟩ := singleton_small Z (Level.omega Z a₀) (Level.infinite Z a₀) z
  have de : ent D E R := ⟨z,tag,(one z).mpr rfl⟩
  exact ⟨J,J,R,sj.1,sj,sr,fun _ _ _ _ _ _ _ sub thin _ tr =>
    union_directed Z (Level.regular Z a₀) thin (edge_mono sub de) tr ok lo le dir⟩

theoremₛ shrink_order (h : Strong_d pairs a₀.size D E) :
    Ensures Z a₀ (fun H => ∀ X, Trace_d M D H X →
      Cones.Index_d pairs X E a₀.length a₀.length) := by
  obtain_dep ⟨z,tag⟩ := (pairs).total D E
  obtain_dep ⟨J,one,s⟩ := singleton_small Z (Level.omega Z a₀) (Level.infinite Z a₀) z
  have de : ent D E J := ⟨z,tag,(one z).mpr rfl⟩
  have sj : Orders_d pairs a₀.size J := by
    refine ⟨s,?_⟩
    rintro U V ⟨y,key,hy⟩
    have eq := (one y).mp hy
    subst y
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact h
  refine ⟨J,J,J,sj.1,sj,sj.1,fun _ _ _ _ _ _ sub _ t X tr => ?_⟩
  obtain_dep ⟨G,rows⟩ := t.1
  exact trace_index Z (Level.regular Z a₀) rows (edge_mono sub de) tr

end Submatrix
end InfinitaryCombinatorics.CountableSupport
