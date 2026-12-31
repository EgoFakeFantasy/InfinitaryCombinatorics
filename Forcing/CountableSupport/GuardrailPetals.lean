import GuardrailCofinal
import HullClosure

/-! Find a common core with the least possible finite remainder bound. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
section
variable (J : kpair_convention_l.Interpretation M)
set_predicate FiniteRows_d / finiteRows_m (w A T) in M using J :=
  ⟪∀ i ∈ A, ∃ X, finite_sat_l(w,X) ∧ ∀ x, x ∈ X ↔ entry_sat_l(i,x,T)⟫

set_predicate Petal_d / petal_m (R T n i X) in M using J :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(X,n) ∧
    ∀ x, x ∈ X ↔ entry_sat_l(i,x,T) ∧ x ∉ R⟫

set_predicate Core_d / core_m (κ A T n) in M using J :=
  ⟪∃ R B, B ⊆ A ∧ Often_d(κ,B) ∧ ∀ i ∈ B,
    (∀ x ∈ R, entry_sat_l(i,x,T)) ∧ ∃ X, Petal_d(R,T,n,i,X)⟫
end

theoremₛ core (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs κ) (big : M.mem w κ)
    (co : Often_d M κ A) (rows : FiniteRows_d pairs w A T) :
    ∃ n, M.mem n w ∧ Core_d pairs κ A T n ∧ ∀ m, M.mem m n → ¬ Core_d pairs κ A T m := by
  obtainₛ E,empty := ⟪∅[M]⟫
  obtainₛ U,un := ⟪A ∪ w⟫
  obtainₛ V,_rel,law := ⟪i, n ∈ U | ∃ X, Petal_d(E,T,n,i,X)⟫ using pairs
  obtain_dep ⟨k,B,hk,hb,ok⟩ := pigeonhole Z reg big (reflexive_size Z w) co (T := V) (by
    intro i hi
    obtain_dep ⟨X,⟨k,hk,sz⟩,hit⟩ := rows i hi
    exact ⟨k,hk,(law i k).mpr ⟨(un i).mpr (.inl hi),(un k).mpr (.inr hk),X,sz,
      fun x => (hit x).trans ⟨fun h => ⟨h,empty x⟩,And.left⟩⟩⟩)
  have some : Core_d pairs κ A T k :=
    ⟨E,B,fun i hi => (ok i hi).1,hb,fun i hi => ⟨fun x hx => (empty x hx).elim,
      ((law i k).mp (ok i hi).2).2.2⟩⟩
  obtainₛ S,cut := ⟪n ∈ w | Core_d(κ,A,T,n)⟫ using pairs
  obtain_dep ⟨n,hn,least⟩ := KP.mem_minimal_exists_d kp ⟨k,(cut k).mpr ⟨hk,some⟩⟩
  obtain ⟨nw,c⟩ := (cut n).mp hn
  exact ⟨n,nw,c,fun m hm h => least m ((cut m).mpr
    ⟨(hw.isOrdinal kp).transitive n nw m hm,h⟩) hm⟩

theoremₛ predecessor (hw : M.IsOmega w) (hn : M.mem n w) (size : card X n) (hx : M.mem x X) :
    ∃ k, M.mem k n ∧ M.SuccessorOf n k := by
  obtain_dep ⟨_,inj⟩ := size
  obtain_dep ⟨i,hi,_⟩ := inj.1.2.2 x hx
  have o := (hw.isOrdinal kp).mem hn
  rcases o.classify Z.1 with empty | succ | lim
  · exact (empty i hi).elim
  · obtain_dep ⟨k,_,s⟩ := succ
    exact ⟨k,s.predecessor_mem,s⟩
  have fn : fin w n := ⟨n,hn,reflexive_size Z n⟩
  obtain_dep ⟨j,hj,top⟩ := ZF.finite_max_l pairs zf hw o fn (fun _ h => h) ⟨i,hi⟩
  obtain_dep ⟨t,ht,jt⟩ := lim.2.2 j hj
  exact ((nz Z jt) ((top t ht).elim
    (fun tj => (KP.mem_irrefl_d kp j ((o.mem hj).transitive t tj j jt)).elim) Eq.symm)).elim

end Guardrail
end InfinitaryCombinatorics.CountableSupport
