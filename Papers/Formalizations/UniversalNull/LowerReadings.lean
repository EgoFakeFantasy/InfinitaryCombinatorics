import Formalizations.UniversalNull.FastStage
import Formalizations.UniversalNull.PetalBounds

/-! Read the old table in the lower algebra by translating each of its weights. -/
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
set_predicate SameBelow_d / sameBelow_m (f R x y) in M :=
  ⟪∀ p ∈ f, entry_sat_l(p,x,R) ↔ entry_sat_l(p,y,R)⟫
set_predicate LowerCopy_d / lowerCopy_m (f R d X) in M :=
  ⟪∀ x ∈ d, ∃ y ∈ X, SameBelow_d(f,R,x,y)⟫
set_predicate Present_d / present_m (d R H t p) in M :=
  ⟪∃ x ∈ d, entry_sat_l(p,x,R) ∧ entry_sat_l(t,x,H)⟫
end

include Z in
theoremₛ lower_table (low : LowerCopy_d M f R d X) (H I : M.Domain) :
    ∃ J, ∀ t, M.mem t I → ∀ p, M.mem p f →
      (Present_d M d R H t p ↔ Present_d M X R J t p) := by
  obtainₛ E,join := ⟪I ∪ X⟫
  obtainₛ J,graph,read := ⟪t,y ∈ E | ∃ x ∈ d, sameBelow_sat_l(f,R,x,y) ∧ entry_sat_l(t,x,H)⟫
    using pairs
  refine ⟨J,?_⟩
  intro t ht p hp
  constructor
  · rintro ⟨x,hx,px,tx⟩
    obtain_dep ⟨y,hy,same⟩ := low x hx
    exact ⟨y,hy,(same p hp).mp px,(read t y).mpr ⟨(join t).mpr (.inl ht),(join y).mpr (.inr hy),
      x,hx,same,tx⟩⟩
  rintro ⟨y,_,py,ty⟩
  obtain_dep ⟨_,_,x,hx,same,tx⟩ := (read t y).mp ty
  exact ⟨x,hx,(same p hp).mpr py,tx⟩

include Z in
theoremₛ lower_graph (low : LowerCopy_d M f R d X) (H w : M.Domain) :
    ∃ J, ∀ n, M.mem n w → ∀ i, M.mem i w → ∀ p, M.mem p f →
      (Says_d M d R H n i p ↔ Says_d M X R J n i p) := by
  obtainₛ I,pr := ⟪w × w⟫ using pairs
  obtain_dep ⟨J,read⟩ := lower_table Z low H I
  refine ⟨J,?_⟩
  intro n hn i hi p hp
  constructor
  · rintro ⟨x,hx,px,t,nt,tx⟩
    obtain_dep ⟨y,hy,py,ty⟩ := (read t ((pr t).mpr ⟨n,hn,i,hi,nt⟩) p hp).mp ⟨x,hx,px,tx⟩
    exact ⟨y,hy,py,t,nt,ty⟩
  rintro ⟨y,hy,py,t,nt,ty⟩
  obtain_dep ⟨x,hx,px,tx⟩ := (read t ((pr t).mpr ⟨n,hn,i,hi,nt⟩) p hp).mpr ⟨y,hy,py,ty⟩
  exact ⟨x,hx,px,t,nt,tx⟩

include Z in
theoremₛ lower_fast (low : LowerCopy_d M f R d X)
    (fast : Fast_d M w f e X R C) : Fast_d M w f e d R C := by
  intro H l hl p hp
  obtain_dep ⟨J,yes⟩ := lower_graph Z low H w
  obtain_dep ⟨r,hr,rp,test⟩ := fast J l hl p hp
  refine ⟨r,hr,rp,?_⟩
  rcases test with ⟨n,hn,miss⟩ | ⟨n,hn,nl,j,hj,i,hi,ij,ju,iv⟩
  · exact .inl ⟨n,hn,fun q hq qr i hi h => miss q hq qr i hi ((yes n hn i hi q hq).mp h)⟩
  exact .inr ⟨n,hn,nl,j,hj,i,hi,ij,ju,(yes n hn i hi r hr).mpr iv⟩

theoremₛ common_height (reg : M.IsRegularCardinal pairs c) (kc : M.mem k c)
    (height : fn h D c) (sub : M.MemberSubset K D) (sm : card K k) :
    ∃ q, M.mem q c ∧ ∀ d, M.mem d K → ∀ r, ent d r h → M.mem r q := by
  obtainₛ f,ff,read := ⟪d ∈ K ↦ r ∈ c | entry_sat_l(d,r,h)⟫ using pairs
  case total =>
    intro d hd
    obtain_dep ⟨r,_,dr⟩ := height.2.2 d (sub d hd)
    exact ⟨r,dr⟩
  case unique => exact fun d _ r u => height.1.2 d r u
  case bound => exact fun _ _ _ h => height.output_mem_of_pairMember h
  obtain_dep ⟨q,hq,above⟩ := range_below Z reg kc sm ff
  exact ⟨q,hq,fun d hd r dr => above d r ((read d r).mpr ⟨hd,dr⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
