import Formalizations.UniversalNull.RelativePiece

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)
variable (mark : MarkRelation_d M v O b k P s B W e J μ)
variable (reads : StageReads M w P s R v O b B W e J) (os : Cond_order_d M s R s)
    (table : BirthTable_d pairs w P s R v O b B W e J d A L C H)
variable (top : ∀ p, M.mem p e → ent p d J) (pool : Name_pool_d M e A t N)
    (ck : Check_d M d w L) (dom : ∀ p q, ent p q J → M.mem p e)

include hw py ord names step reads os table top pool ck in
theoremₛ birth_nonempty (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hp : M.mem p s) : ∃ y, M.mem y C ∧ ent p y H := by
  obtain_dep ⟨k,_,hk⟩ := hw.1.1
  obtain_dep ⟨μ,mark⟩ := mark_relation Z v O b k P s B W e J
  obtain_dep ⟨Δ,g,const⟩ := (reads _ hk _ mark).1 _ hp
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
  obtain_dep ⟨U,sl⟩ := Prefix.slice_exists Z w P n k P
  have cl := Prefix.push_clopen Z hw py hn sl (CantorMass.full hw P)
  obtain_dep ⟨y,hy,ty⟩ := Prefix.attach Z hw py hn k w
  have pos : M.mem y U := (sl y).mpr ⟨hy,w,(py w).mpr (fun _ h => h),ty⟩
  obtain_dep ⟨r,gr,lab⟩ := uniform_label Z ord mark g hk hp (os.refl _ hp) (U := U) (by
    intro a ha
    obtain_dep ⟨_,x,hx,xa⟩ := (sl a).mp ha
    exact ⟨x,hx,⟨n,hn,sn,xa⟩,const _ hx⟩) hw py
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf step.base U
  have nk := check_name_l M (check_range_l M zf) step.base ck
  obtain_dep ⟨h,z,pr,hz,rect⟩ := rectangle Z enum onto hw py ord step.base top names pool
    step ck nk cu nu cl ⟨y,pos⟩ (g.proper _ gr).1
  exact ⟨z,hz,(table _ _).mpr ⟨hp,hz,r,h,U,u,pr,cl,cu,rect,lab⟩⟩

include os table in
theoremₛ birth_up (hp : M.mem p s) (hq : M.mem q s) (pq : ent p q R)
    (py' : ent p y H) : ent q y H := by
  obtain_dep ⟨_,hy,r,h,U,u,pr,cl,cu,rect,hr,k,hk,a,ha,ap,read⟩ := (table _ _).mp py'
  exact (table _ _).mpr ⟨hq,hy,r,h,U,u,pr,cl,cu,rect,hr,k,hk,a,ha,os.trans _ _ _ ha hp hq ap pq,read⟩

include hw py ord names step reads os table dst ck dom in
theoremₛ birth_dense (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ed : DenseLabels_d M s R E) (hx : M.mem x C) :
    ∃ y, M.mem y C ∧ ent y x K ∧ ∃ p, M.mem p s ∧ M.mem p E ∧ ent p y H := by
  obtain_dep ⟨y,yx,p,hp,pe,raw⟩ := dense_rectangle Z ord names step dst ck enum onto
    (CarriesLabel_d pairs w P s R v O b B W e J)
    (fun {_} zn ι inj all {_} gen {_ _ _ _} fact hr =>
      relative_piece Z hw py ord reads os gen zn ι inj all ed fact hr)
    (fun {_ _ _ _} _ rq => carry_stronger Z ord (dom _ _ rq) rq) hx
  exact ⟨y,yx.1,yx.2.2,p,hp,pe,(table _ _).mpr ⟨hp,yx.1,raw⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
