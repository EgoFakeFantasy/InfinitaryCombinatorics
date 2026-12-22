import Formalizations.UniversalNull.MixedPrice

/-! In disintegration over the random coordinate, prescribe the entire
old state along the image of the first algebra, all at once. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (top : ∀ p, M.mem p B → ent p b R) (src : BooleanZF.Cba_d pairs K H z)
    {σ τ : M.Domain}

variable (M : Structure.{u}) in
set_predicate FirstGraph_d / firstGraph_m (F σ Q) in M :=
  ⟪∀ y s, entry_sat_l(y,s,Q) ↔ ∃ Y, entry_sat_l(Y,y,F) ∧ entry_sat_l(Y,s,σ)⟫

include emb in
theoremₛ first_graph (ps : Probability_d pairs w K H z σ) :
    ∃ Q, FirstGraph_d M F σ Q := by
  obtain ⟨L,_,fs⟩ := ps.1
  obtainₛ U,un := ⟪D ∪ L⟫
  obtainₛ Q,graph,read := ⟪y,s ∈ U | ∃ Y, entry_sat_l(Y,y,F) ∧ entry_sat_l(Y,s,σ)⟫ using pairs
  refine ⟨Q,fun y s => (read _ _).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨Y,yy,ys⟩
  exact ⟨(un _).mpr (.inl (emb.1.function.output_mem_of_pairMember yy)),
    (un _).mpr (.inr (fs.output_mem_of_pairMember ys)),Y,yy,ys⟩

include hw in
theoremₛ product_reverse (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (h : ProductValue_d pairs w r s t) :
    ProductValue_d pairs w s r t := by
  obtain ⟨c,v⟩ := (product_iff (Z := Z) hr hs ht hw).mp h
  refine (product_iff (Z := Z) hs hr ht hw).mpr ⟨c,fun n => ?_⟩
  rw [mul_comm (digit hs n)]
  exact v n

include emb hw data in
theoremₛ column_factor (ps : Charge_d pairs w K H z σ)
    (pu : Charge_d pairs w D V z u) (first : Marginal_d M F σ u)
    (second : Marginal_d M h g u) (law : RectangleLaw_d pairs w D V F h g u)
    (yy : ent Y y F) (ys : ent Y s σ) :
    M.mem y D ∧ Disintegration.Factor_d pairs w I z h D V u y s := by
  have hy := emb.1.function.output_mem_of_pairMember yy
  have hs := (ps.2.1 _ _ ys).1
  refine ⟨hy,hs,?_⟩
  intro a ai _ x d i j ax m xi dj
  obtain ⟨_,_,pg⟩ := data.1.1
  obtain ⟨_,_,fu⟩ := pu.1
  obtain ⟨r,_,ar⟩ := pg.2.2 _ ai
  obtain ⟨v,_,yv⟩ := fu.2.2 _ hy
  have hr := (data.1.2.1 _ _ ar).1
  have hv := (pu.2.1 _ _ yv).1
  have hi := (pu.2.1 _ _ xi).1
  have hj := (pu.2.1 _ _ dj).1
  have eq := first _ _ _ _ yy ys yv
  exact product_congr (Z := Z) hv hr hj hs hi hj hw ⟨eq.2,eq.1⟩ (second _ _ _ _ ax ar xi)
    (from_near hj hj (0 : Mesh Z hw) fun _ => Near.refl _)
    (product_reverse Z hw hr hv hj (law _ _ _ _ _ _ _ _ ax ar yy
      (BooleanZF.meet_comm_d pairs m) yv dj))

include emb hw data in
theoremₛ reverse_factor (ps : Probability_d pairs w K H z σ)
    (pu : Probability_d pairs w D V z u) (first : Marginal_d M F σ u)
    (second : Marginal_d M h g u) (law : RectangleLaw_d pairs w D V F h g u)
    (req : FirstGraph_d M F σ Q) (ys : ent y s Q) :
    M.mem y D ∧ Disintegration.Factor_d pairs w I z h D V u y s := by
  obtain ⟨Y,yy,ys⟩ := (req _ _).mp ys
  exact column_factor Z emb hw data (charge_of_price Z ps) (charge_of_price Z pu) first second law yy ys

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
