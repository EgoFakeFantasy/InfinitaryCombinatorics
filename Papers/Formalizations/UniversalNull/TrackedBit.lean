import Formalizations.UniversalNull.PetalDecision
import Formalizations.UniversalNull.GraphWindow
import Formalizations.UniversalNull.PayloadTube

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
open Forest RandomInput
variable (he : M.mem e D) (hu : M.mem u D) (hit : ∃ x, M.mem x u ∧ Ω x) (ue : ent u e S)
    (hs : M.mem s D) (us : ent u s S)
    (read : ReadsIndex_d M w B R H s i)
    (down : ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))

section
variable (M : Structure.{u})
/-- A rectangle and a condition deciding a chart bit cannot meet a template
condition which has already settled that bit in the opposite direction. -/
set_predicate RowMatch_d / rowMatch_m (H i n s u R z y v) in M :=
  ⟪∀ q ∈ s, ∀ l ∈ u, entry_sat_l(l,z,R) → entry_sat_l(l,q,R) → entry_sat_l(l,y,R) →
    ∃ r ∈ s, entry_sat_l(r,q,R) ∧ (rowBit_sat_l(H,i,n,r) ↔ n ∈ v)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OnTube_d / onTube_m (w P k m a d V p A L x) in M using I₀ :=
  ⟪∃ q r Y l, kpair_sat_l(x,q,r) ∧ check_sat_l(p,Y,l) ∧
    RandomInput.rect_sat_l(d,V,A,L,l,q,r) ∧ Prefix.keyTube_sat_l(w,P,k,m,a,Y)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Tracks_d / tracks_m (w P H i s R u e J h k d V p A L C G) in M using I₀ :=
  ⟪∀ n ∈ w, ∀ m ∈ w, ∀ a ∈ P, ∀ b ∈ e, ∀ z ∈ e, ∀ v,
    bitWindow_sat_l(e,J,b,h,m,a,n,v,z) → ∀ x ∈ C, ∀ y, entry_sat_l(x,y,G) →
    onTube_sat_l(w,P,k,m,a,d,V,p,A,L,x) → rowMatch_sat_l(H,i,n,s,u,R,z,y,v)⟫

include prep gen he hu hit ue hs us read down in
theoremₛ tracked_bit (hn : M.mem n w) (hz : M.mem z e) (gz : Ω z)
    (hy : M.mem y u) (gy : Ω y) (row : RowMatch_d M H i n s u R z y v) :
    (∃ p, Ω p ∧ RowBit_d M H i n p) ↔ M.mem n v := by
  have meet := prep.sys.earlier_hit Z gen hu hit hs us
  obtain_dep ⟨q,hq,gq,vote⟩ := petal_decision Z prep gen hs meet read hn (down _ hn)
  obtain_dep ⟨l,hl,lz,lq,ly⟩ := common_three Z prep gen hu hit he ue hs us hz gz hq gq hy gy
  obtain_dep ⟨r,hr,rq,same⟩ := row q hq l hl lz lq ly
  exact (vote _ hr rq).symm.trans same

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
