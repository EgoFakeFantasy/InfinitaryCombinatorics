import Formalizations.UniversalNull.MatrixSeparation

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen in
theoremₛ matrix_difference
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (diff : MatrixApart_d M w c B R H) (hi : M.mem i c) (hj : M.mem j c) (ne : i ≠ j) :
    ∃ n, M.mem n w ∧ ((∃ p, Ω p ∧ RowBit_d M H i n p) ↔ ¬∃ p, Ω p ∧ RowBit_d M H j n p) := by
  obtainₛ A,cut := ⟪q ∈ B | ∃ n ∈ w, bitApart_sat_l(B,R,H,i,j,n,q)⟫
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp A (by
    intro v hv
    obtain_dep ⟨q,hm,le,n,hn,ap⟩ := diff i hi j hj ne v hv.1
    exact ⟨q,⟨hm,fun eq => KP.mem_irrefl_d kp B (eq ▸ hm),le⟩,(cut q).mpr ⟨hm,n,hn,ap⟩⟩)
  obtain_dep ⟨hq,n,hn,bits⟩ := (cut q).mp hq
  obtain_dep ⟨r,gr,rq,one⟩ := settle_bit Z prep.sys.order gen gq (low _ hi _ hn)
  obtain_dep ⟨s,gs,sr,two⟩ := settle_bit Z prep.sys.order gen gr (low _ hj _ hn)
  have hs := (gen.proper s gs).1
  have sq := prep.sys.order.trans s r q hs (gen.proper _ gr).1 hq sr rq
  exact ⟨n,hn,(one s hs sr).symm.trans ((bits _ hs sq).trans
    (not_congr (two s hs (prep.sys.order.refl _ hs))))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
