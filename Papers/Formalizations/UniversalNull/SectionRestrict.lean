import Formalizations.UniversalNull.SectionIntegral
import Formalizations.UniversalNull.MarkAgreement
import Formalizations.UniversalNull.OpenHom

/-! Compare section integrals on a single panel. Only after comparing the means do we restrict the panel to the possibly incomplete checked base. -/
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
open Samples.Disintegration RandomInput
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh

variable (ord : Cond_order_d M B R B) (base : Forest.Regular_d M B R K H z)
    (alg : BooleanZF.Cba_d pairs K H z)
    (old : BooleanZF.Boolean_d pairs K₀ E₀ z)
    (hom : BooleanZF.Bh_d pairs K₀ E₀ z K H z l)
    (ident : ∀ Y, M.mem Y K₀ → ent Y Y l)
    (small : ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w →
      ∀ Y, Mark_d M T x n k Y → M.mem Y K₀)

include Z small in
theoremₛ restrict_column (pan : Panel_d pairs K H z J F) (proj : Panel_d pairs K₀ E₀ z J G)
    (lift : ∀ j, M.mem j J → ∀ Y, M.mem Y K₀ → (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F Y j))
    (hx : M.mem x A) (col : Column_d pairs w J F T x f) : Column_d pairs w J G T x f := by
  refine ⟨col.1,?_⟩
  intro j hj W r jw jr
  have ff := pan.choose_spec.2.1
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
  have p := col.2 _ hj _ _ ju jr
  refine ⟨p.1,?_⟩
  intro n hn k hk
  rw [p.2 _ hn _ hk]
  have eq Y (m : Mark_d M T x n k Y) : M.mem Y W ↔ M.mem Y U :=
    (vote_at Z proj jw Y).symm.trans ((lift j hj Y (small _ hx _ hn _ hk _ m)).trans (vote_at Z pan ju Y))
  exact ⟨fun ⟨Y,h,m⟩ => ⟨Y,(eq Y m).mpr h,m⟩,fun ⟨Y,h,m⟩ => ⟨Y,(eq Y m).mp h,m⟩⟩

include Z hw ord base alg old hom ident small in
theoremₛ section_restrict (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (tab : Pricing.Table_d M w A K T) (real : Realizations Z B R w A V o L T)
    (cc : Charge_d pairs w K₀ E₀ z σ) (ct : Charge_d pairs w K H z τ)
    (extend : ∀ Y r s, ent Y r σ → ent Y s τ → ValueEq_d M r s)
    (joint : SectionIntegral_d pairs w K H z τ U v)
    (matchT : ∀ x y, ent x y h → MarkAgreement_d M w T x U y) :
    ∃ u, Charge_d pairs w A V o u ∧ SectionIntegral_d pairs w K₀ E₀ z σ T u ∧ Marginal_d M h u v := by
  obtain_dep ⟨J,I,N,F,pan,tr,uf,agree,cols⟩ := joint
  obtain_dep ⟨u,cu,read⟩ := table_charge Z enum onto ord hw base alg tab real pan tr uf
  obtain_dep ⟨G,proj,lift⟩ := project_panel_finite Z pan old hom
  have pass j (hj : M.mem j J) Y (hy : M.mem Y K₀) := lift j hj _ _ (ident _ hy)
  refine ⟨u,cu,⟨J,I,N,G,proj,tr,uf,?_,?_⟩,?_⟩
  · intro Y r s yr ys
    obtain_dep ⟨_,_,fs⟩ := cc.1
    have hy := fs.input_mem_of_pairMember yr
    have hy' := hom.function.output_mem_of_pairMember (ident _ hy)
    obtain_dep ⟨_,_,ft⟩ := ct.1
    obtain_dep ⟨t,_,yt⟩ := ft.2.2 _ hy'
    obtain_dep ⟨_,p,_,fp,lim⟩ := limits_exist Z hw uf K F
    obtain_dep ⟨a,_,ya⟩ := fp.2.2 _ hy'
    have la := lim _ _ ya
    obtain rfl := same_limit Z hw tr uf ys la (fun j hj => pass _ hj Y hy)
    have rt := extend _ _ _ yr yt
    have ts := agree _ _ _ yt la
    have hr := (cc.2.1 _ _ yr).1
    have ht := (ct.2.1 _ _ yt).1
    have hs := real_limit Z hw tr uf la
    exact ⟨value_trans Z hr ht hs rt.1 ts.1 hw,value_trans Z hs ht hr ts.2 rt.2 hw⟩
  · intro x r xr
    obtain_dep ⟨f,c,m⟩ := read _ _ xr
    obtain_dep ⟨_,_,ff⟩ := cu.1
    exact ⟨f,restrict_column Z small pan proj pass (ff.input_mem_of_pairMember xr) c,m⟩
  intro x y r s xy xr ys
  obtain_dep ⟨f,c,m⟩ := read _ _ xr
  obtain_dep ⟨g,d,n⟩ := cols _ _ ys
  exact agrees_mean Z hw base (matchT _ _ xy) pan tr uf c d m n

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
