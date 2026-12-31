import EDGeneric
import EDPromiseClosure
import EDHandles
import EDCentered

/-! Prepare the labels once in the ground and choose the concrete ED order after both the seed reals and the free ultrafilters are known. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- The invariant that survives to later stages. In particular the
list stock in Indices need not be the full function space there. -/
set_predicate Kit_d / kit_m (w γ μ θ P o Y A H W) in M using I₀ :=
  ⟪Stock_d(w,μ,θ,P,Y) ∧ Paint_d(μ,P,Y,A) ∧ o ∈ P ∧
    (∃ b, (∀ x, ¬ x ∈ b) ∧ Matrix.Triple_d(o,b,b,b)) ∧
    ∃ T R, Indices_d(w,γ,μ,H,T,R) ∧ Reads_d(R,W)⟫

set_predicate Prepared_d / prepared_m (w γ μ θ δ P o Y A H W) in M using I₀ :=
  ⟪Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) ∧ Selector_d(w,H,P,Y,A,W) ∧
    Family_d(w,δ,Y,H) ∧ Formula.satisfies_cardinalLessOrEqual_iff(P,μ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(Y,θ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(H,μ)⟫

set_predicate Realizes_d / realizes_m (w μ P S Q) in M using I₀ :=
  ⟪Centered.Sigma_d(w,P,Q) ∧ ∃ D, Matrix.BaireRows_d(w,μ,D) ∧ S ⊆ D ∧ Ed_d(D,P,Q)⟫
end

theoremₛ prepare (hw : M.IsOmega w) (tar : Target_d pairs w μ)
    (big : M.IsInfiniteCardinal pairs w θ) (size : card θ μ)
    (hg : M.mem γ μ) (cap : Capacity_d pairs w μ)
    (nxt : M.IsHartogsNumber pairs α μ) (length : card δ α) :
    ∃ P o Y A H W, Prepared_d pairs w γ μ θ δ P o Y A H W := by
  have more : M.IsInfiniteCardinal pairs w μ :=
    ⟨tar.1.1,ZF.exists_inclusionInjection zf pairs (tar.1.1.1.transitive.memberSubset tar.2)⟩
  obtain_dep ⟨P,Y,ps,sp,sy⟩ := stock Z hw big more size
  obtain_dep ⟨A,pa⟩ := colours Z ps
  obtain_dep ⟨b,empty,_⟩ := hw.1.1
  obtain_dep ⟨o,tag⟩ := Matrix.triple Z b b b
  have sub := hw.subset_limitOrdinal kp
    (ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw) big)
  have ho := root Z hw sub ps empty tag
  obtain_dep ⟨y,hy,_⟩ := pa.1.2.2 o ho
  obtain_dep ⟨H,sh,fam⟩ := Guardrail.countable Z hw
    ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩ more cap nxt length
    (compose_size Z sy size) ⟨y,hy⟩
  obtain_dep ⟨T,R,space,idx⟩ := allocate Z hw tar.1 tar.2 hg sh cap
  obtain_dep ⟨W,sel,reads⟩ := selector Z hw idx space ps pa
  exact ⟨P,o,Y,A,H,W,⟨ps,pa,ho,⟨b,empty,tag⟩,T,R,idx,reads⟩,sel,fam,sp,sy,sh⟩

theoremₛ realize (hw : M.IsOmega w) (om : ord μ) (sub : M.MemberSubset γ μ)
    (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (filters : Available_d pairs w H F) (seed : BaireRows_d pairs w γ S) :
    ∃ Q, Preord_d M P Q ∧ Top_d (M := M) P Q o ∧ Ccc_d M pairs w P Q P ∧
      Handles_d pairs w P Q Y A H W F ∧ Realizes_d pairs w μ P S Q := by
  obtain_dep ⟨ps,pa,ho,⟨b,empty,tag⟩,T,R,idx,reads⟩ := kit
  obtain_dep ⟨D,cl⟩ := close Z idx filters seed hw om sub
  obtain_dep ⟨Q,ed⟩ := make_order Z D P
  obtain_dep ⟨_,_,_,_,_,_,hc,_⟩ := unpack Z ps ho
  exact ⟨Q,pre ed,top ed ho empty tag,linked_ccc Z (linked Z hw ps ed),
    handles Z hw ps pa reads filters cl ed,centered Z hw ps ed hc,D,cl.1,cl.2.1,ed⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
