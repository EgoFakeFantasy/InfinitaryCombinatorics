import SuborderClosure
import PrefixContinuum

/-! Reflected small obstructions yield complete suborders and preserve the chain condition. -/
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
/-- For x in the ambient forcing, thin the conditions of B
incompatible with x to a maximal antichain. The small-set test
gives a point of B missing that antichain. It reduces x. -/
theoremₛ complete (L : order D V D) (cc : ChainAt_d pairs κ D V)
    (r : Restrict_d M D V B R) (cl : Closed_d pairs κ D V B) :
    Complete_d M B R D V := by
  refine ⟨r.1,fun p hp q hq =>
    ⟨fun h => (r.2 p q).mpr ⟨hp,hq,h⟩,fun h => ((r.2 p q).mp h).2.2⟩,
    fun _ hp _ hq => compare Z r cl.1 hp hq,?_⟩
  intro x hx
  obtainₛ T,cut := ⟪q ∈ B | ¬ cmp_sat_l(D,V,D,x,q)⟫
  obtain_dep ⟨A,sub,ant,maximal⟩ := antichain_subset_l Z L T
  have ab : M.MemberSubset A B := fun q hq => ((cut q).mp (sub q hq)).1
  have miss : Misses_d M D V A x := fun q hq => ((cut q).mp (sub q hq)).2
  obtain_dep ⟨p,hp,avoid⟩ := cl.2 A ab (cc A ant) ⟨x,hx,miss⟩
  refine ⟨p,hp,fun q hq qp => ?_⟩
  apply Classical.byContradiction
  intro bad
  have qd := r.1 q hq
  obtain_dep ⟨a,ha,s,sq,sa⟩ := maximal q ((cut q).mpr ⟨hq,bad⟩) qd (nz Z qd)
  exact avoid a ha ⟨s,⟨sq.1,sq.2.1,L.trans s q p sq.1 qd (r.1 p hp)
    sq.2.2 ((r.2 q p).mp qp).2.2⟩,sa⟩

theoremₛ chain (cc : ChainAt_d pairs κ D V) (r : Restrict_d M D V B R)
    (meet : MeetsPair_d M D V B) : ChainAt_d pairs κ B R :=
  fun _ ant => cc _ (antichain Z r meet ant)

theoremₛ ccc (cc : Ccc_d M pairs w D V D) (r : Restrict_d M D V B R)
    (meet : MeetsPair_d M D V B) : Ccc_d M pairs w B R B :=
  fun _ ant => cc _ (antichain Z r meet ant)

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CompleteLaw_d / completeLaw_m () in M using I, hE :=
  ⟪∀ κ D V B, cond_order_sat_l(D,V,D) → ChainAt_d(κ,D,V) → B ⊆ D →
    Closed_d(κ,D,V,B) → ∃ R, Restrict_d(D,V,B,R) ∧ cond_order_sat_l(B,R,B) ∧
      ChainAt_d(κ,B,R) ∧ Complete_d(B,R,D,V)⟫

noncomputable def completeLaw : Sentence := ⟨completeLaw_m,completeLaw_m_freeClosed⟩

theoremₛ derives_complete : Derives ZFC completeLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  apply (completeLaw_sat_l (pairing C) C.1 η).mpr
  intro κ D V B L cc sub cl
  obtain_dep ⟨R,r⟩ := restrict C sub V
  exact ⟨R,r,order_of C L r,chain C cc r cl.1,complete C L cc r cl⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
