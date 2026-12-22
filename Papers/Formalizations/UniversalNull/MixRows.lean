import Formalizations.UniversalNull.CutExpectation
import Formalizations.UniversalNull.ChargeMean
import YesMetaZFC.SetTheory.CollectionChoice

/-! Collect all representations of the individual threshold prices. Both readings of a matrix entry use the same real code. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (ff : fn F J Q) (family : ∀ j a, ent j a F → Charge_d pairs w B S z a)
    (mix : ∀ v r, ent v r σ → ∃ g s, ChargeRow_d pairs w J F v g ∧
      Mean_d pairs w H g s ∧ ValueEq_d M r s)
    (pf : Profile_d pairs w J f)
    (each : ∀ j a r, ent j a F → ent j r f → Expected_d pairs w B S z a T x r)

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate MixedRow_d / mixedRow_m (g i w J F V h H) bound in M using Λ :=
  ⟪∃ v r s, entry_sat_l(i,v,V) ∧ entry_sat_l(i,r,h) ∧ chargeRow_sat_l(w,J,F,v,g) ∧
    Average.mean_sat_l(w,H,g,s) ∧ valueEq_sat_l(r,s)⟫
set_predicate MixedColumn_d / mixedColumn_m (g j w F V n) bound in M using Λ :=
  ⟪∃ a, entry_sat_l(j,a,F) ∧ profile_sat_l(w,n,g) ∧
    ∀ i r, entry_sat_l(i,r,g) ↔ ∃ v, entry_sat_l(i,v,V) ∧ entry_sat_l(v,r,a)⟫
end

include ff family mix cuts paid read in
theoremₛ mix_rows :
    ∃ G R, Profiles_d pairs w n.val J G ∧ Profiles_d pairs w J n.val R ∧
      Transposed_d M n.val J G R ∧ RowMeans_d pairs w n.val H h G ∧
      ∀ j g, ent j g R → ∃ a, ent j a F ∧
        ∀ i r, ent i r g ↔ ∃ v, ent i v V ∧ ent v r a := by
  let η := ((((((Definable.nilEnv w).push H).push h).push V).push F).push J).push w
  let φ : BinarySchema 6 := {code := closedₛ[mixedRow_m_freeClosed] mixedRow_m}
  have first i g : φ.denote η i g ↔ MixedRow_d pairs g i w J F V h H :=
    readₛ mixedRow_sat_l pairs Z.1 ((η.push i).push g)
  obtain_dep ⟨_,G,fg,law⟩ := ZFC.collect_choice_l pairs Z φ η n.val (by
    intro i hi
    obtain_dep ⟨r,ir,_⟩ := paid i hi
    obtain_dep ⟨v,iv,vr⟩ := (read _ _).mp ir
    obtain_dep ⟨g,s,col,mean,eq⟩ := mix _ _ vr
    exact ⟨g,(first i g).mpr ⟨v,r,s,iv,ir,col,mean,eq⟩⟩)
  let N := n.val
  let ξ := ((((Definable.nilEnv w).push N).push V).push F).push w
  let ψ : BinarySchema 4 := {code := closedₛ[mixedColumn_m_freeClosed] mixedColumn_m}
  have second j g : ψ.denote ξ j g ↔ MixedColumn_d pairs g j w F V N :=
    readₛ mixedColumn_sat_l pairs Z.1 ((ξ.push j).push g)
  obtain_dep ⟨_,R,fr,law'⟩ := ZFC.collect_choice_l pairs Z ψ ξ J (by
    intro j hj
    obtain_dep ⟨a,_,ja⟩ := ff.2.2 _ hj
    obtain_dep ⟨g,pr,co⟩ := cut_profile Z hw n cuts (family _ _ ja)
    exact ⟨g,(second j g).mpr ⟨a,ja,pr,co⟩⟩)
  refine ⟨G,R,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain_dep ⟨g,_,ig⟩ := fg.2.2 _ hi
    obtain_dep ⟨_,_,_,_,_,col,_⟩ := (first _ _).mp (law _ _ ig)
    exact ⟨g,ig,col.1,fun _ ix => fg.1.2 _ _ _ ix ig⟩
  · intro j hj
    obtain_dep ⟨g,_,jg⟩ := fr.2.2 _ hj
    obtain_dep ⟨_,_,pr,_⟩ := (second _ _).mp (law' _ _ jg)
    exact ⟨g,jg,pr,fun _ jx => fr.1.2 _ _ _ jx jg⟩
  · intro i hi j hj g q r ig jq
    obtain_dep ⟨v,_,_,iv,_,col,_⟩ := (first _ _).mp (law _ _ ig)
    obtain_dep ⟨a,ja,pr,co⟩ := (second _ _).mp (law' _ _ jq)
    have send : ∀ d, ent j d g → ent i d q := fun d jd =>
      (co i d).mpr ⟨v,iv,col.2 j hj _ _ ja jd⟩
    refine ⟨send r,?_⟩
    intro ir
    obtain_dep ⟨d,jd,_⟩ := col.1 j hj
    have eq := ((pr i hi).choose_spec.2.2 d (send d jd)).trans ((pr i hi).choose_spec.2.2 r ir).symm
    exact eq ▸ jd
  · intro i hi r g ir ig
    obtain_dep ⟨_,b,s,_,ib,_,mean,eq⟩ := (first _ _).mp (law _ _ ig)
    have e := ((paid i hi).choose_spec.2.2 b ib).trans ((paid i hi).choose_spec.2.2 r ir).symm
    exact ⟨s,mean,e ▸ eq⟩
  intro j g jg
  obtain_dep ⟨a,ja,_,co⟩ := (second _ _).mp (law' _ _ jg)
  exact ⟨a,ja,co⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
