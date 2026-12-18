import RestrictedOffer

/-! The palette bound suffices for allocation, but the dense size of the coded order only costs the list length. -/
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
noncomputable def hechler : BinarySchema 1 := request natStemTest domTest
noncomputable def localization : BinarySchema 1 := request locStemTest catchTest

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
  (le : M.MemberSubset μ θ) (rows : BaireRows_d pairs w μ S) (tag : key a w μ S)

include hw inf le rows tag in
theoremₛ hechler_candidate : Small.Candidate_d pairs hechler w θ a := by
  obtain_dep ⟨X,all,sx⟩ := ZF.fseq_countable_space_l pairs zf hw (reflexive_size Z w)
  refine candidate Z hw inf le rows tag natStem_base (natural Z w) sx ?_
    (fun _ _ _ => Stem.ccc Z natStem_free hw)
  intro s F h
  have ok := (nat_read Z w s F).mp h
  exact ⟨(all s).mpr ok.1,ok.2.1⟩

include hw inf le rows tag in
theoremₛ loc_candidate : Small.Candidate_d pairs localization w θ a := by
  obtain_dep ⟨X,sx,all⟩ := loc_stems Z hw
  exact candidate Z hw inf le rows tag locStem_base (slaloms Z w) sx
    (fun s F h => ⟨all s F h,((loc_read Z w s F).mp h).2.1⟩) (fun _ _ _ => loc_ccc Z hw)

include tag in
theoremₛ solution (res : Small.Solution_d pairs (request φ χ₀) w θ P o A a Q) :
    ∃ R D T B V t f, (∀ y, M.mem y R ↔ ∃ i, ent i y S) ∧
      Stem.Order_d φ χ₀ pairs w D T t ∧ Slice_d M R D T B V ∧
      Preord_d M B V ∧ Small.Coded_d pairs P Q o A B V t f ∧
      (Centered.Sigma_d pairs w B V → Centered.Sigma_d pairs w P Q) ∧
      ∃ E, Dense_set_d M P Q P E ∧ card E μ := by
  obtain_dep ⟨B,V,t,f,⟨pre,_,_,_,u,code,test⟩,pr,⟨E,dense,sz⟩,lift'⟩ := res
  obtain_dep ⟨_,_,R,D,T,_,_,_,tag',code',ran,small',pos,part⟩ := (offer_iff Z).mp test
  obtain ⟨_,rfl,rfl⟩ := triple_unique tag tag'
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique code code'
  exact ⟨R,D,T,B,V,t,f,ran,pos,part,pre,pr,lift',E,dense,compose_size Z sz small'⟩

include hw tag in
theoremₛ hechler_solution (res : Small.Solution_d pairs hechler w θ P o A a Q) :
    Centered.Sigma_d pairs w P Q ∧ ∃ E, Dense_set_d M P Q P E ∧ card E μ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,pos,part,_,_,lift',sz⟩ := solution Z tag res
  exact ⟨lift' (centered Z hw pos part),sz⟩

include tag in
theoremₛ loc_solution (res : Small.Solution_d pairs localization w θ P o A a Q) :
    ∃ E, Dense_set_d M P Q P E ∧ card E μ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sz⟩ := solution Z tag res
  exact sz

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
