import Formalizations.UniversalNull.MatchedMean
import Formalizations.UniversalNull.ColumnTrace
import Formalizations.UniversalNull.PartColumn
import Formalizations.UniversalNull.CrossEstimate

/-! Comparing a masked truth table on regular opens with the reading on the underlying positive part requires only agreement of the two charges. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
open Prefix
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (reg : Forest.Regular_d M B R K H z)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)

    (ba : Cba_d pairs K H z) (ord : Cond_order_d M B R B)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : NamedCharge_d M w B R b A E c t) (nv : NamedCharge_d M w B R b C S d v)
    (ag : NamedAgreement_d M B R b t h v)
    (tr : TruthDigits_d M w B R b t A K T) (read : PartRead Z w B R b v C Y U)
    (hx : M.mem x A) (hy : M.mem y C) (xy : ent x y h)
    (sw : SwitchedTable_d pairs w A K H z W T T₀)
    (wa : ent W a δ)
    (sq : SwitchedTable_d pairs w C Y L o a U T₁)
    (pr : Charge_d pairs w K H z σ)
    (pm : Charge_d pairs w Y L o μ)
    (margin : Marginal_d M δ σ μ)
    (est : Expected_d pairs w K H z σ T₀ x r)

include hw src pos reg cols ba ord hb top onto nt nv ag tr read hx hy xy sw wa sq pr pm margin est in
theoremₛ part_average : Expected_d pairs w Y L o μ T₁ y r := by
  obtain_dep ⟨π,iso,raw,order⟩ := identify_part Z src pos reg
  have inc := src.order_iso_l pairs ba.toBoolean_d iso
    (fun _ _ _ _ u v => (order _ _ _ _ u v).symm)
  have rewriteδ X y (yx : ent y X π) : ent X y δ := by
    obtain_dep ⟨p,_,xp⟩ := cols.1.function.2.2 _ (inc.function.output_mem_of_pairMember yx)
    have px := (raw _ _).mpr ⟨cols.1.function.output_mem_of_pairMember xp,price_principal Z src pos reg cols xp⟩
    exact iso.1.2 _ _ _ px yx ▸ xp
  obtain_dep ⟨Q,truth,move⟩ := part_truth Z src pos ord hb top nv enum onto read reg iso.1.1 raw
  have same := marks_from_cross Z hx ord reg enum onto hb top nt nv tr truth hy
    (cross_along Z ord hb top nv ag xy)
  obtain_dep ⟨hr,J,I,H',F,f,s,pan,trials,ultra,lim,col,ms,eq⟩ := est
  obtain_dep ⟨G,small,pass⟩ := project_panel Z src inc pan
  obtain_dep ⟨g,cg⟩ := column_exists Z enum onto ord hw reg ba truth.1 hy
    (truth_realizations Z ord reg hb top truth nv) pan
  have down := pull_mark_column Z truth inc.toBh_d read.1 hy (move _ hy) small pan pass cg
  obtain_dep ⟨l,cut⟩ := restrict_votes Z hw down.1 G a
  have cl := switched_column Z read.1 hy sq small down cut
  obtain_dep ⟨u,mu⟩ := mean_exists Z hw trials cl.1
  have aw := (raw _ _).mpr ⟨cols.1.function.output_mem_of_pairMember wa,price_principal Z src pos reg cols wa⟩
  have su := matched_mean Z hw reg tr.1 hx sw same pan trials ultra col cg cut
    (fun _ hj => pass _ hj _ _ aw) ms mu
  have ru := value_agreement Z hr (mean_real Z hw trials col.1 ms) (mean_real Z hw trials cl.1 mu) eq su hw
  refine ⟨hr,J,I,H',G,l,u,small,trials,ultra,?_,cl,mu,ru⟩
  obtain_dep ⟨_,_,_,ff,limits⟩ := limits_exist Z hw ultra Y G
  intro d hd t dt
  obtain_dep ⟨X,hX,dx⟩ := inc.function.2.2 _ hd
  obtain_dep ⟨s,_,xs⟩ := pr.1.choose_spec.2.2.2 _ hX
  obtain_dep ⟨l,ll,sl⟩ := lim _ hX _ xs
  obtain_dep ⟨v,_,dv⟩ := ff.2.2 _ hd
  have lv := limits _ _ dv
  obtain rfl := same_limit Z hw trials ultra lv ll (fun _ hj => pass _ hj _ _ dx)
  have st := margin _ _ _ _ (rewriteδ _ _ dx) xs dt
  exact ⟨_,lv,value_agreement Z (pm.2.1 _ _ dt).1 (pr.2.1 _ _ xs).1
    (real_limit Z hw trials ultra lv) ⟨st.2,st.1⟩ sl hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
