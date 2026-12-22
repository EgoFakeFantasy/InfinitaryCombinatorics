import Formalizations.UniversalNull.PoolEvaluation
import Formalizations.UniversalNull.RandomRows
import Formalizations.UniversalNull.NameChoice

/-! The same payoff name prices every event by its real section in the full random completion. The section and its membership in that completion are witnesses. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (top : ∀ p, M.mem p B → ent p b R)
    (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ K₀ F₀ Q₀ G₀ R₀ z₀ σ τ U₀ : M.Domain}

section
variable (P₀ : kpair_convention_l.Interpretation M)
set_predicate ActualPrices_d / actualPrices_m (u Γ E w P A T D) in M using P₀ :=
  ⟪∃ K H z g, regular_sat_l(A,T,K,H,z) ∧ BooleanZF.cba_sat_l(K,H,z) ∧
    cellPrice_sat_l(w,P,A,K,H,z,g) ∧ ∀ Y ∈ D, ∃ y ∈ K, rawSection_sat_l(Γ,E,Y,y) ∧
    (∀ r, payoff_sat_l(w,u,Y,r) ↔ entry_sat_l(y,r,g))⟫

set_predicate ExactQuotes_d / exactQuotes_m (u Γ E w P A T D F z V K Q) bound in M using P₀ :=
  ⟪actualPrices_sat_l(u,Γ,E,w,P,A,T,D) ∧ payLaw_sat_l(w,D,V,z,F,Γ,u) ∧
    (∀ x ∈ D, ∀ r, payoff_sat_l(w,u,x,r) →
      (∃ p ∈ Γ, supports_sat_l(D,V,K,F,x,p)) → nonzeroValue_sat_l(r)) ∧
    branchPrices_sat_l(w,Γ,Q,u)⟫
end

def exactChoice : UnarySchema 12 := {code := closedₛ[exactQuotes_m_freeClosed] exactQuotes_m}

include ord step big reg alg pr coord base emb gen va vt gb inj all read chk hw py book vp
  rand old ck cl tab ff map ground data rows ev vr names in
theoremₛ actual_prices :
    ∃ u, ExactQuotes_d tar u Γ r' (ι w) P' A' T' (ι D) (ι F) (ι z) (ι V) (ι K) (ι Q) := by
  have nz := preserves_zfc_l ord Z gen
  have random := Prefix.read_full_random Z ord gen ι hw py names inj all step.base gb va vt vp
  have nat := (checked_law Z nz ι inj all hw py).1
  obtain_dep ⟨K',H',z',fam,empty,order,ba⟩ := ropen_completion_l (ZFC.models_zf_l nz) random.2.2.1
  have ro : Forest.Regular_d _ A' T' K' H' z' := ⟨fam,empty,order⟩
  obtain_dep ⟨g',data'⟩ := exhaustive_probability nz _ _ _ _ _ _ _ nat random ro ba
  obtain_dep ⟨u,pay,law⟩ := section_prices_exact Z ord step big reg alg pr coord base emb gen va vt gb
    ro ba ι inj all read chk hw py book vp rand old ck cl tab ff map random nat ground data rows data'
  obtain_dep ⟨U,fu,fib⟩ := section_map Z ord step big reg gen va vt gb random.2.2.1 ro ι inj all read chk
  refine ⟨u,⟨K',H',z',g',ro,ba,data',?_⟩,law⟩
  intro Y' hy
  obtain_dep ⟨y,yk,yy⟩ := fu.2.2 _ hy
  obtain_dep ⟨Y,yd,rfl⟩ := (all _ _).mp hy
  have exactY := (fib _ yd _).mp yy
  exact ⟨y,yk,(raw_section Z ord step reg gen ι inj all read chk ev vr yd y).mpr exactY,
    pay _ yd _ exactY⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
