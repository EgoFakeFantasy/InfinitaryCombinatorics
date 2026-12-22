import Formalizations.UniversalNull.LegalRun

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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)

include reg ak in
theoremₛ run_union (small : card C a) (line : Tr_chain_d (M := M) C)
    (runs : ∀ s, M.mem s C → LegalRun_d pairs k X L s) :
    ∃ U, M.IsUnionOf U C ∧ LegalRun_d pairs k X L U := by
  obtainₛ F,ff,read := ⟪s ∈ C ↦ α ∈ k | Formula.satisfies_isDomain_iff(α,s)⟫ using pairs
  case total =>
    intro s hs
    obtain_dep ⟨θ,_,fs⟩ := (runs _ hs).1
    exact ⟨θ,fs.2.1⟩
  case unique => exact fun _ _ _ _ h g => h.eq Z.1 g
  case bound =>
    intro s α hs h
    obtain_dep ⟨θ,hθ,fs⟩ := (runs _ hs).1
    exact (fs.2.1.eq Z.1 h) ▸ hθ
  obtain_dep ⟨b,hb,bd⟩ := range_below Z reg ak small ff
  obtain_dep ⟨U,θ,un,_,ord,fu,dom⟩ := tr_chain_union_l pairs zf reg.1.1 line
    (fun s hs => (runs s hs).1)
  have sub : M.MemberSubset θ b := by
    intro i hi
    obtain_dep ⟨s,hs,x,ix⟩ := (dom i).mp hi
    obtain_dep ⟨α,_,fs⟩ := (runs _ hs).1
    exact (reg.1.1.mem hb).transitive _ (bd _ _ ((read s α).mpr ⟨hs,fs.2.1⟩)) _
      (fs.input_mem_of_pairMember ix)
  refine ⟨U,un,⟨θ,ordinal_down_l kp ord reg.1.1 sub hb,fu⟩,?_⟩
  rintro i x ⟨p,px,pu⟩
  obtain_dep ⟨s,hs,ps⟩ := (un p).mp pu
  obtain_dep ⟨t,ts,ft,tx⟩ := (runs _ hs).2 i x ⟨p,px,ps⟩
  exact ⟨t,fun q hq => (un q).mpr ⟨s,hs,ts q hq⟩,ft,tx⟩

include Z in
theoremₛ run_agree (fs : fn s θ X) (ft : fn t η X) (sub : M.MemberSubset s t)
    (hi : M.mem i θ) (ix : ent i x t) : ent i x s := by
  obtain_dep ⟨y,_,iy⟩ := fs.2.2 i hi
  exact ft.1.2 _ _ _ (run_inclusion sub iy) ix ▸ iy

include reg in
theoremₛ run_before (r : LegalRun_d pairs k X L s) (iy : ent i y s) :
    ∃ t, M.MemberSubset t s ∧ fn t i X ∧ LegalRun_d pairs k X L t ∧ ent t y L := by
  obtain_dep ⟨t,ts,ft,ty⟩ := r.2 _ _ iy
  obtain_dep ⟨θ,hθ,fs⟩ := r.1
  have ik := reg.1.1.transitive _ hθ _ (fs.input_mem_of_pairMember iy)
  refine ⟨t,ts,ft,⟨⟨i,ik,ft⟩,?_⟩,ty⟩
  intro j x jx
  obtain_dep ⟨v,vs,fv,vx⟩ := r.2 _ _ (run_inclusion ts jx)
  refine ⟨v,?_,fv,vx⟩
  intro p hp
  obtain_dep ⟨l,z,pz⟩ := fv.1.1 p hp
  have lz : ent l z v := ⟨p,pz,hp⟩
  have li := (reg.1.1.mem ik).transitive _ (ft.input_mem_of_pairMember jx) _
    (fv.input_mem_of_pairMember lz)
  obtain_dep ⟨q,qz,hq⟩ := run_agree Z ft fs ts li (run_inclusion vs lz)
  exact (pairs).unique qz pz ▸ hq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
