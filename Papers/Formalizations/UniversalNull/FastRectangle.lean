import Formalizations.UniversalNull.FastProjection
import Formalizations.UniversalNull.FastLift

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
open Support Insertion Compression
variable (alg : BooleanZF.Cba_d pairs A R z) (act : Action_d pairs A R G U)
variable (old : Old_d pairs A R z B)
variable (stable : ∀ x, M.mem x B → ∀ y, Moves_d pairs G x y → M.mem y B)
local_alias "meet" => BooleanZF.Meet_d pairs A R
local_alias "le" => alg.order.trans
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "both" => old.2.2.1
local_alias "base" => old.1
local_alias "pos" => fun x => M.mem x A ∧ x ≠ z
variable (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z)
    (fixed : M.MemberSubset V U)
    (previous : ∀ x, M.mem x E ↔ M.mem x B ∧ x ≠ z)
    (lower : ∀ x, M.mem x B → M.mem x U → x ≠ z → M.mem x X)

include alg act old stable top fixed previous lower in
theoremₛ rectangle_replies (hp : M.mem p f) (hq : M.mem q B) (hv : M.mem v U)
    (cut : meet q v d) (nd : d ≠ z) (dp : ent d p R)
    (dense : ∀ r, M.mem r f → ent r p R → ∀ i, M.mem i w →
      ∃ s, M.mem s f ∧ ent s r R ∧ ∃ n, M.mem n w ∧ Says_d M V R H i n s) :
    ∃ y, M.mem y E ∧ Transfer_d M w E X f V R H y p := by
  obtain_dep ⟨y,hy,ny,yq,rect⟩ := normalize_rect Z alg act old stable hq hv cut nd
  have qa := (base) q hq
  have va := ((act.2.2.2.2 v).mp hv).1
  have below r (ar : M.mem r A) (ry : ent r y R) (rv : ent r v R) : ent r p R :=
    (le) r d p ar cut.1 ((top p).mp hp).1
      ((cut.2 r ar).mpr ⟨(le) r y q ar ((base) y hy) qa ry yq,rv⟩) dp
  refine ⟨y,(previous y).mpr ⟨hy,ny⟩,?_⟩
  intro i hi r hr ry
  obtain_dep ⟨rb,nr⟩ := (previous r).mp hr
  have ra := (base) r rb
  obtain_dep ⟨t,rt,nt⟩ := rect r rb nr ry
  obtain_dep ⟨tr,tv⟩ := (bounds) rt
  have tp := below t rt.1 ((le) t r y rt.1 ra ((base) y hy) tr ry) tv
  obtain_dep ⟨s,hs,st,n,hn,b,hb,sb,answer⟩ := dense t ((top t).mpr ⟨rt.1,nt⟩) tp i hi
  obtain_dep ⟨sa,ns⟩ := (top s).mp hs
  have bu := fixed b hb
  have ba := ((act.2.2.2.2 b).mp bu).1
  obtain_dep ⟨c,vc⟩ := alg.meet v b va ba
  have cu := fixed_meet Z alg act hv bu vc
  have sc := (vc.2 s sa).mpr ⟨(le) s t v sa rt.1 va st tv,sb⟩
  obtain_dep ⟨x,proj,xu,cx⟩ := fixed_ceiling Z alg act old stable cu
  have xa := (base) x proj.1
  have sx := (le) s c x sa vc.1 xa sc cx
  obtain_dep ⟨u,rx⟩ := alg.meet r x ra xa
  obtain_dep ⟨ur,ux⟩ := (bounds) rx
  have su := (rx.2 s sa).mpr ⟨(le) s t r sa rt.1 ra st tr,sx⟩
  refine ⟨x,lower x proj.1 xu (positive_above Z alg sa ns sx),u,
    (previous u).mpr ⟨(both) r rb x proj.1 u rx,positive_above Z alg sa ns su⟩,ur,ux,n,hn,?_⟩
  intro a ha ay ax
  obtain_dep ⟨ab,na⟩ := (previous a).mp ha
  have aa := (base) a ab
  obtain_dep ⟨j,jc⟩ := alg.meet a c aa vc.1
  obtain_dep ⟨ja,ji⟩ := (bounds) jc
  obtain_dep ⟨cv,cb⟩ := (bounds) vc
  exact ⟨j,(top j).mpr ⟨jc.1,projected_meet Z alg old vc.1 proj ab na ax jc⟩,
    below j jc.1 ((le) j a y jc.1 aa ((base) y hy) ja ay) ((le) j c v jc.1 vc.1 va ji cv),
    ja,n,hn,fun _ h => h,b,hb,(le) j c b jc.1 vc.1 ba ji cb,answer⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
