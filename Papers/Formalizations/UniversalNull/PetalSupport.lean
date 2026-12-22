import Formalizations.UniversalNull.PetalBounds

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

theoremₛ union_support (hw : M.IsOmega w) (ik : M.IsInfiniteCardinal pairs w k)
    (pw : pow W c) (fs : fn S D W)
    (size : ∀ i X, ent i X S → card X k)
    (sub : M.MemberSubset A D) (small : card A k) :
    ∃ U, M.MemberSubset U c ∧ card U k ∧ ∀ i, M.mem i A → ∀ X, ent i X S → M.MemberSubset X U := by
  obtainₛ f,ff,read := ⟪i ∈ A ↦ X ∈ W | entry_sat_l(i,X,S)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨X,_,ix⟩ := fs.2.2 i (sub i hi)
    exact ⟨X,ix⟩
  case unique =>
    exact fun i _ X Y => fs.1.2 i X Y
  case bound =>
    exact fun _ _ _ h => fs.output_mem_of_pairMember h
  obtainₛ E,ran := ⟪ranₛ(f)⟫
  obtainₛ U,un := ⟪⋃E⟫
  have inside X (hx : M.mem X E) : ∃ i, ent i X S := by
    obtain_dep ⟨i,ix⟩ := (ran X).mp hx
    exact ⟨i,((read i X).mp ix).2⟩
  refine ⟨U,?_,ZFC.infinite_union_l pairs Z hw ik
    (CantorMass.trans Z (family_size Z ff ran) small) un (fun X hx =>
      (inside X hx).elim (fun i ix => size i X ix)),?_⟩
  · intro x hx
    obtain_dep ⟨X,he,hx⟩ := (un x).mp hx
    obtain_dep ⟨i,ix⟩ := inside X he
    exact (pw X).mp (fs.output_mem_of_pairMember ix) x hx
  exact fun i hi X ix x hx =>
    (un x).mpr ⟨X,(ran X).mpr ⟨i,(read i X).mpr ⟨hi,ix⟩⟩,hx⟩

theoremₛ bound_support (hw : M.IsOmega w) (ik : M.IsInfiniteCardinal pairs w k)
    (sc : M.IsCardinalSuccessor pairs c k)
    (pw : pow W c) (fs : fn S c W) (size : ∀ i X, ent i X S → card X k)
    (sub : M.MemberSubset A c) (small : card A k) (hq : M.mem q c) :
    ∃ p, M.mem p c ∧ M.mem q p ∧ M.MemberSubset A p ∧
      ∀ i, M.mem i A → ∀ X, ent i X S → M.MemberSubset X p := by
  obtain_dep ⟨U,uc,uk,get⟩ := union_support Z hw ik pw fs size sub small
  obtainₛ E,join := ⟪A ∪ U⟫
  have ec : M.MemberSubset E c := fun x hx => ((join x).mp hx).elim (sub x) (uc x)
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ik sc
  obtain_dep ⟨r,hr,er⟩ := strict_bound Z reg sc.2.1 ec
    (ZF.infinite_union_two_l pairs zf hw ik small uk join)
  have high : ∃ p, M.mem p c ∧ M.mem q p ∧ M.MemberSubset r p := by
    rcases sc.1.1.compare_eq_l Z.1 hr hq with eq | rq | qr
    · obtain_dep ⟨p,hp,qp⟩ := reg.isLimitOrdinal.2.2 q hq
      exact ⟨p,hp,qp,(sc.1.1.mem hp).transitive.memberSubset (eq.symm ▸ qp)⟩
    · obtain_dep ⟨p,hp,qp⟩ := reg.isLimitOrdinal.2.2 q hq
      exact ⟨p,hp,qp,(sc.1.1.mem hp).transitive.memberSubset
        ((sc.1.1.mem hp).transitive q qp r rq)⟩
    exact ⟨r,hr,qr,fun _ h => h⟩
  obtain_dep ⟨p,hp,qp,rp⟩ := high
  exact ⟨p,hp,qp,fun i hi => rp i (er i ((join i).mpr (.inl hi))),
    fun i hi X ix x hx => rp x (er x ((join x).mpr (.inr (get i hi X ix x hx))))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
