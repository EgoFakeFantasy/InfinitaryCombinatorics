import Formalizations.UniversalNull.MatrixCapture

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
set_predicate RowCode_d / rowCode_m (w s f H i U) in M :=
  ⟪∀ x, x ∈ U ↔ ∃ n ∈ w, ∃ p ∈ s, ∃ y, kpair_sat_l(x,n,y) ∧
    entry_sat_l(p,y,f) ∧ rowBit_sat_l(H,i,n,p)⟫

set_predicate SameRow_d / sameRow_m (w f H i s j t) in M :=
  ⟪∀ p ∈ s, ∀ q ∈ t, ∀ y, entry_sat_l(p,y,f) → entry_sat_l(q,y,f) →
    ∀ n ∈ w, rowBit_sat_l(H,i,n,p) ↔ rowBit_sat_l(H,j,n,q)⟫
end

include Z in
theoremₛ same_row (x : RowCode_d M w s f H i U) (y : RowCode_d M w t f H j U)
    (uniq : ∀ d, M.mem d D → ∀ p q r, M.mem p d → M.mem q d → ent p r f → ent q r f → p = q)
    (hs : M.mem s D) (ht : M.mem t D) : SameRow_d M w f H i s j t := by
  intro p hp q hq r pr qr n hn
  obtain_dep ⟨v,pair⟩ := (pairs).total n r
  constructor
  · intro yes
    obtain_dep ⟨m,_,z,hz,u,vu,zu,val⟩ := (y v).mp ((x v).mpr ⟨n,hn,p,hp,r,pair,pr,yes⟩)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair vu
    exact uniq t ht z q r hz hq zu qr ▸ val
  intro yes
  obtain_dep ⟨m,_,z,hz,u,vu,zu,val⟩ := (x v).mp ((y v).mpr ⟨n,hn,q,hq,r,pair,qr,yes⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair vu
  exact uniq s hs z p r hz hp zu pr ▸ val

theoremₛ code_row (w H i : M.Domain) (pr : prod A w a) (ff : fn f B a)
    (sub : M.MemberSubset s B) : ∃ U, M.MemberSubset U A ∧ RowCode_d M w s f H i U := by
  obtainₛ U,cut := ⟪x ∈ A | ∃ n ∈ w, ∃ p ∈ s, ∃ y, kpair_sat_l(x,n,y) ∧
    entry_sat_l(p,y,f) ∧ rowBit_sat_l(H,i,n,p)⟫
  refine ⟨U,fun x hx => ((cut _).mp hx).1,?_⟩
  intro x
  refine (cut _).trans ⟨And.right,?_⟩
  rintro ⟨n,hn,p,hp,y,xy,py,bit⟩
  obtain_dep ⟨z,hz,pz⟩ := ff.2.2 p (sub _ hp)
  have eq := ff.1.2 p z y pz py
  exact ⟨(pr _).mpr ⟨n,hn,y,eq ▸ hz,xy⟩,n,hn,p,hp,y,xy,py,bit⟩

include Z in
theoremₛ code_unique (h₁ : RowCode_d M w s f H i U) (h₂ : RowCode_d M w s f H i V) : U = V :=
  Z.1.eq_of_same_members U V fun x => (h₁ x).trans (h₂ x).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
