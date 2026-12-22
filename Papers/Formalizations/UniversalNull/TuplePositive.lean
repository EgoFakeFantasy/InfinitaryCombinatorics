import Formalizations.UniversalNull.TuplePiece

/-! Every row occurs. Separate the tapes on a positive ground section,
write the row into its distinct cells and use one common cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)
variable (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M b w Q)
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C

include Z hw py fe index in
theoremₛ separated_center : ∃ m u, M.mem m w ∧ M.mem u P ∧ SeparatedTapes_d M w E J m u := by
  obtain_dep ⟨A,T,random⟩ := full_order Z hw py
  obtain_dep ⟨m,hm,v,hv,_,sep⟩ := separate_tapes Z hw fe index random random.2.1.2.1
  obtain ⟨mv,pos⟩ := (random.1 v).mp hv
  apply Classical.byContradiction
  intro no
  exact pos (CantorMass.singleton Z hw py ((py w).mpr (fun _ h => h))
    (fun u hu => (no ⟨m,u,hm,mv.1 u hu,sep u hu⟩).elim))

include hw py fe index labels ha rows sys in
theoremₛ tuple_at (hf : M.mem f D) :
    ∃ p Y, M.mem p B ∧ Clopen_d M w P Y ∧ (∃ u, M.mem u Y) ∧ TupleTags_d pairs w P E J L p Y f := by
  obtain_dep ⟨m,u,hm,hu,sep⟩ := separated_center Z hw py fe index
  obtainₛ U,pn := ⟪𝒫(m)⟫
  obtainₛ I,slots := ⟪m × U⟫ using pairs
  obtain_dep ⟨σ,inje,sel⟩ := select_slots Z hw py index hm (fun _ h => h) pn slots sep
  obtainₛ h,fh,_read := ⟪i ∈ I ↦ x ∈ K | x = a⟫ using pairs
  have ff := (rows.1 f).mp hf
  obtain_dep ⟨g,fg,write,_⟩ := assign_slots Z fh inje ff
  obtain_dep ⟨p,hp,lev,recG⟩ := install Z hw py hm pn slots sys ha fg
  obtain_dep ⟨l,r,hl,hr,_,deep,bound⟩ := tuple_depth Z hw fe index hm hm
  obtain_dep ⟨Y,cyl⟩ := tube Z P r u
  refine ⟨p,Y,hp,clopen_tube hr cyl,⟨u,(cyl u).mpr ⟨hu,agree_self r u⟩⟩,?_⟩
  refine tag_slots Z hw py index hm pn slots deep hl bound lev fg recG (σ := σ) ?_ ?_ cyl
  · intro c hc
    obtain_dep ⟨i,hi,ci⟩ := inje.1.2.2 c hc
    exact ⟨i,hi,ci,sel c i ci⟩
  intro c _ i ci x y ix cy
  exact fg.1.2 i x y ix (write c i y ci cy) ▸ labels.refl x (fg.output_mem_of_pairMember ix)

include hw py fe index labels ha rows sys ord top names pool step ck in
theoremₛ tuple_positive (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hf : M.mem f D) :
    ∃ y, M.mem y C ∧ TupleRect_d pairs w P E J L B R b A Q f y := by
  obtain_dep ⟨p,Y,hp,cl,pos,tag⟩ := tuple_at Z hw py fe index labels ha rows sys hf
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf step.base Y
  have nq := check_name_l M (check_range_l M zf) step.base ck
  obtain_dep ⟨s,y,yp,hy,rect⟩ := rectangle Z enum onto hw py ord step.base top names pool
    step ck nq cu nu cl pos hp
  exact ⟨y,hy,p,s,Y,u,yp,cl,cu,rect,tag⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
