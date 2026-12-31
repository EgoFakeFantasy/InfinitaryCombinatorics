import Formalizations.UniversalNull.QuotedVoter
import Formalizations.UniversalNull.MeanTimes
import Formalizations.UniversalNull.LiftProbability

/-! Integrating the conditional law preserves both the old probability
and every prescribed product identity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U)
variable (real : QuotedReadings Z D V w B A R o L Q T)
variable (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

include onto ord hw reg panel tr ultra real in
theoremₛ price_times (cy : Column_d pairs w J F T y f) (cd : Column_d pairs w J F T d g)
    (ms : Mean_d pairs w H f s) (mt : Mean_d pairs w H g t)
    (hy : M.mem y A) (hd : M.mem d A) (yy : ent Y y L)
    (q : Quote_d M Q Y d r) (hr : UnitReal_d pairs w r) : ProductValue_d pairs w r s t := by
  obtain ⟨_,_,ff,states⟩ := panel
  apply mean_times Z cy.1 cd.1 hw tr ultra hr ms mt
  intro j hj n
  obtain ⟨U,_,ju⟩ := ff.2.2 _ hj
  exact voter_times Z enum onto ord hw reg (states _ _ ju) real hy hd yy q hr
    (reading_at Z cy hj ju) (reading_at Z cd hj ju) n

include onto ord reg tab real in
theoremₛ quote_live (supp : Supported_d M D A R o B L) : Live_d M w A o z T := by
  intro x hx nz
  obtain_dep ⟨p,hp,hx'⟩ := supp x hx nz
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  obtain_dep ⟨z',e,Γ,v,inj,full,trace,law,read⟩ := real Ω gen
  have ex := (image_member_l e inj full).mpr hx
  obtain_dep ⟨r,pay⟩ := law.1.1 _ ex
  obtain_dep ⟨m,l,ml,i,il⟩ := law.2.1 _ ex r pay
    ⟨e p,(trace _).mpr ⟨p,gp,rfl⟩,support_map Z z' e inj full hx'⟩
  obtain_dep ⟨n,hn,rfl⟩ := (full w m).mp (pay.1.1.input_mem_of_pairMember ml)
  obtain_dep ⟨k,hk,rfl⟩ := (full w l).mp (pay.1.1.output_mem_of_pairMember ml)
  obtain_dep ⟨a,ha,_⟩ := (full k i).mp il
  obtain_dep ⟨Y,_,mark,_⟩ := tab x hx n hn k hk
  obtain_dep ⟨q,_,qy⟩ := (read x hx r pay n hn k hk Y mark).mpr ml
  exact ⟨n,hn,k,hk,⟨a,ha⟩,Y,mark,fun eq => reg.2.1 q (eq ▸ qy)⟩

include onto ord hw reg alg in
theoremₛ integrate_quotes (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L) (big : BooleanZF.Boolean_d pairs A R o)
    (can : CanQuote Z D V b w B A R o L Q ord) (pg : Probability_d pairs w B S z g) :
    ∃ f, Probability_d pairs w A R o f ∧
      (∀ Y x r s, ent Y x L → ent Y r g → ent x s f → ValueEq_d M r s) ∧
      ∀ Y y d r s t, ent Y y L → Quote_d M Q Y d r → UnitReal_d pairs w r →
        ent y s f → ent d t f → ProductValue_d pairs w r s t := by
  obtain_dep ⟨T,tab,read⟩ := quoted_table Z ord hb top reg can
  have base : Realizations Z D V w A R o L T := by
    intro Ω gen
    obtain_dep ⟨nz,e,Γ,v,inj,full,trace,law,hit⟩ := read Ω gen
    exact ⟨nz,e,Γ,v,inj,full,trace,law.1,hit⟩
  have live := quote_live Z enum onto ord reg tab read (supported Z reg alg big emb)
  obtain_dep ⟨f,pf,margin,J,I,H,F,pan,tr,ultra,cols⟩ := integrated_price Z enum onto ord hw reg alg
    tab base live pg emb.function
  refine ⟨f,pf,margin,?_⟩
  intro Y y d r s t yy q hr ys dt
  obtain ⟨u,cy,ms⟩ := cols _ _ ys
  obtain ⟨v,cd,mt⟩ := cols _ _ dt
  obtain ⟨_,_,ff⟩ := pf.1
  exact price_times Z enum onto ord hw reg read pan tr ultra cy cd ms mt
    (ff.input_mem_of_pairMember ys) (ff.input_mem_of_pairMember dt) yy q hr

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
