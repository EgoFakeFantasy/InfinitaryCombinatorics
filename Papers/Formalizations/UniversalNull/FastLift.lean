import Formalizations.UniversalNull.FastStage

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

section
variable (M : Structure.{u})
/-- Below the new condition p every old refinement below x can still
obtain a response bounded by n. No common refinement over all i is needed. -/
set_predicate CanAnswer_d / canAnswer_m (w A f U R H y p i n x) in M :=
  ⟪∀ z ∈ A, entry_sat_l(z,y,R) → entry_sat_l(z,x,R) →
    ∃ r ∈ f, entry_sat_l(r,p,R) ∧ entry_sat_l(r,z,R) ∧
      ∃ m ∈ w, m ⊆ n ∧ says_sat_l(U,R,H,i,m,r)⟫

set_predicate Transfer_d / transfer_m (w A X f U R H y p) in M :=
  ⟪∀ i ∈ w, ∀ z ∈ A, entry_sat_l(z,y,R) →
    ∃ x ∈ X, ∃ t ∈ A, entry_sat_l(t,z,R) ∧ entry_sat_l(t,x,R) ∧
      ∃ n ∈ w, CanAnswer_d(w,A,f,U,R,H,y,p,i,n,x)⟫
end

include Z hw in
theoremₛ fast_lift (hy : M.mem y A) (speed : Fast_d M w A e X R C)
    (relay : Transfer_d M w A X f U R H y p)
    (extend : ∀ r, M.mem r f → ∀ z, M.mem z A → ∀ q, M.mem q e →
      ent r z R → ent z q R → ent r q R)
    (hl : M.mem l w) :
    ∃ r, M.mem r f ∧ ent r p R ∧ Overtakes_d M w e U R C H l r := by
  obtainₛ I,pr := ⟪w × w⟫ using pairs
  obtainₛ E,join := ⟪I ∪ X⟫
  obtainₛ J,_gr,law := ⟪t,x ∈ E | ∃ i ∈ w, ∃ n ∈ w, kpair_sat_l(t,i,n) ∧
    canAnswer_sat_l(w,A,f,U,R,H,y,p,i,n,x)⟫ using pairs
  obtain_dep ⟨z,hz,zy,result⟩ := speed J l hl y hy
  rcases result with ⟨i,hi,no⟩ | ⟨i,hi,il,j,hj,n,hn,nj,⟨q,hq,zq,ans⟩,x,hx,zx,t,kt,tx⟩
  · obtain_dep ⟨x,hx,u,hu,uz,ux,n,hn,get⟩ := relay i hi z hz zy
    obtain_dep ⟨t,kt⟩ := (pairs).total i n
    exact (no u hu uz n hn ⟨x,hx,ux,t,kt,(law t x).mpr
      ⟨(join t).mpr (.inl ((pr t).mpr ⟨i,hi,n,hn,kt⟩)),(join x).mpr (.inr hx),
        i,hi,n,hn,kt,get⟩⟩).elim
  obtain_dep ⟨_,_,i',_,n',_,kt',get⟩ := (law t x).mp tx
  obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M kt kt'
  obtain_dep ⟨r,hr,rp,rz,m,hm,mn,read⟩ := get z hz zy zx
  have mj : M.mem m j := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hm hn with eq | lt | gt
    · exact eq.symm ▸ nj
    · exact ((hw.isOrdinal kp).mem hj).transitive n nj m lt
    exact (KP.mem_irrefl_d kp n (mn n gt)).elim
  exact ⟨r,hr,rp,i,hi,il,j,hj,m,hm,mj,⟨q,hq,extend r hr z hz q hq rz zq,ans⟩,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
