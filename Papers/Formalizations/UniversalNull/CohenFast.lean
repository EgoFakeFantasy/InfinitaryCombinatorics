import Formalizations.UniversalNull.CohenExtension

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
variable (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ord : Cond_order_d M B R z) (ed : M.MemberSubset e B) (dd : M.MemberSubset d B)
local_alias "step" => ord.trans
variable (grid : CohenGrid_d M e d R F L)

include Z hw strings ord ed dd grid

theoremₛ cohen_fast
    (make : ∀ a p x, Cell_d M e d F L a p x → ∀ i, M.mem i w → (¬ ∃ y, ent i y p) →
      ∀ n, M.mem n w → ∃ r, M.mem r e ∧ ent r x R ∧ Answer_d M C i n r) :
    Fast_d M w e e d R C := by
  intro K l hl u hu
  obtain_dep ⟨a,p,x,cell,xu⟩ := grid.1 u hu
  obtain_dep ⟨i,hi,il,empty⟩ := free_coord Z hw ((strings p).mp cell.2.2.1) hl
  by_cases yes : ∃ s, M.mem s d ∧ ent s a R ∧ ∃ m, M.mem m w ∧ Says_d M d R K i m s
  · obtain_dep ⟨s,hs,sa,m,hm,b,hb,sb,ans⟩ := yes
    obtain_dep ⟨y,cy,yx⟩ := grid.2.2.1 a p x cell s hs sa p cell.2.2.1 (fun _ h => h)
    obtain_dep ⟨n,sn,hn⟩ := hw.1.2 m hm
    obtain_dep ⟨r,hr,ry,out⟩ := make s p y cy i hi empty n hn
    have ra := ed r hr
    have ya := ed y cy.1
    have rb := (step) r y b ra ya (dd b hb) ry ((grid.2.1 s p y cy b hb).mpr sb)
    have rx := (step) r y x ra ya (ed x cell.1) ry yx
    exact ⟨r,hr,(step) r x u ra (ed x cell.1) (ed u hu) rx xu,.inr
      ⟨i,hi,il,n,hn,m,hm,sn.predecessor_mem,⟨r,hr,ord.refl r ra,out⟩,b,hb,rb,ans⟩⟩
  exact ⟨x,cell.1,xu,.inl (empty_cell ord ed dd grid cell hi yes)⟩

include alphabet in
theoremₛ cohen_marks (H : M.Domain) :
    ∃ W, Paid_d pairs w T e R W ∧ ∀ α, ∃ C, Earns_d pairs w T d e R H W α C ∧
      Fast_d M w e e d R C := by
  obtain_dep ⟨W,read,paid⟩ := clopen_letters Z grid w T
  refine ⟨W,paid,?_⟩
  intro α
  obtain_dep ⟨C,earn,put⟩ := ticket_table Z w T e d R H W α
  refine ⟨C,earn,cohen_fast Z hw strings ord ed dd grid ?_⟩
  intro a p x cell i hi empty n hn
  obtain_dep ⟨r,hr,rx,yes⟩ :=
    next_ticket Z hw alphabet strings ord ed dd grid read cell hi empty hn H α
  exact ⟨r,hr,rx,put i hi n hn r hr yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
