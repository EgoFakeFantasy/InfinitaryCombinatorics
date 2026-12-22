import Formalizations.UniversalNull.MarkFloor
import Formalizations.UniversalNull.SectionIntegral
import Formalizations.UniversalNull.NamedCharge

/-! A charge need only see the lower-bound region. The algebra of old opens need not remain complete. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh Birth

variable (M : Structure.{u}) in
set_predicate OrderedOpens_d / orderedOpens_m (H z) in M :=
  ⟪Formula.satisfies_isEmpty_iff(z) ∧ ∀ X Y, entry_sat_l(X,Y,H) → X ⊆ Y⟫

include Z hw in
theoremₛ floor_price (op : OrderedOpens_d M H z) (cost : Charge_d pairs w K H z σ)
    (integral : SectionIntegral_d pairs w K H z σ T f)
    (lower : MarkFloor_d M w T x Y) (paid : ChargeHit_d M σ Y)
    (xr : ent x r f) : NonzeroValue_d M r := by
  obtain_dep ⟨J,I,L,F,pan,tr,ultra,agree,cols⟩ := integral
  obtain_dep ⟨h,col,mr⟩ := cols _ _ xr
  obtain_dep ⟨a,ya,pos⟩ := paid
  obtain_dep ⟨_,g,_,fg,lim⟩ := limits_exist Z hw ultra K F
  obtain_dep ⟨s,_,ys⟩ := fg.2.2 _ (cost.1.choose_spec.2.input_mem_of_pairMember ya)
  have hs := real_limit Z hw tr ultra (lim _ _ ys)
  obtain_dep ⟨l,hl,freq⟩ := nonzero_freq Z (lim _ _ ys) (le_positive Z hw
    (cost.2.1 _ _ ya).1 hs (agree _ _ _ ya (lim _ _ ys)).1 pos)
  obtain_dep ⟨n,hn,test⟩ := lower
  let m : Mesh Z hw := ⟨n,hn⟩
  apply mean_positive Z hw tr col.1 mr m ⟨l,hl⟩ freq
  rintro j hj ⟨U,ju,yu⟩
  have read := reading_at Z col hj ju
  obtain_dep ⟨X,xu,mk⟩ := (read.2 _ hn _ (digit read.1 m).mem).mp (digit_entry read.1 m)
  obtain_dep ⟨_,_,_,states⟩ := pan
  have st := states _ _ ju
  obtain_dep ⟨V,hv,vy,vx⟩ := st.1.2.2.2 _ yu _ xu
  have live : ∃ p, M.mem p V := by
    by_contra no
    have e := Z.1.eq_of_same_members V z fun p =>
      ⟨fun h => (no ⟨p,h⟩).elim,fun h => (op.1 p h).elim⟩
    exact st.1.2.1 (e ▸ hv)
  obtain_dep ⟨p,pv⟩ := live
  exact (Mesh.pos_iff _).mpr
    (test _ (digit read.1 m).mem _ mk ⟨p,op.2 _ _ vy _ pv,op.2 _ _ vx _ pv⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
