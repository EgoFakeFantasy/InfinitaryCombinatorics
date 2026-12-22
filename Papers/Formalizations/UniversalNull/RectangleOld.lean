import Formalizations.UniversalNull.RefineSources

/-! For products, replace the unrestricted second base condition by a genuine side condition while retaining positivity. -/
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
open Forest Insertion Samples

variable {Δ Θ Φ Ψ Γ Λ : M.Domain}
    (ob : Cond_order_d M B R B) (oc : Cond_order_d M C S C)
    (od : Cond_order_d M D V D)
    (first : ProjectSection_d pairs B R C S f Δ) (second : ProjectSection_d pairs B R D V g Θ)

theoremₛ rectangle_meet (alg : BooleanZF.Cba_d pairs A S o) (pos : PositivePart_d M A S o B R)
    (left : ∀ i u, ent i u Δ → M.mem u B)
    (right : ∀ j v, ent j v Θ → M.mem v B) (rect : HasRectangle_d M B R Δ Θ p) :
    ∃ i j u v d, ent i u Δ ∧ ent j v Θ ∧ BooleanZF.Meet_d pairs A S u v d ∧ d ≠ o ∧ ent d p S := by
  obtain_dep ⟨i,j,u,v,l,iu,jv,hl,lu,lv,all⟩ := rect
  have hu := left _ _ iu
  have hv := right _ _ jv
  obtain_dep ⟨d,m⟩ := alg.meet _ _ ((pos.1 _).mp hu).1 ((pos.1 _).mp hv).1
  have ln := (pos.1 _).mp hl
  have ld := (m.2 _ ln.1).mpr ⟨((pos.2 _ _).mp lu).2.2,((pos.2 _ _).mp lv).2.2⟩
  have nz : d ≠ o := fun eq => ln.2 (alg.order.antisymm _ _ ln.1 alg.bot_mem
    (eq ▸ ld) (alg.bot_le _ ln.1))
  have hd := (pos.1 _).mpr ⟨m.1,nz⟩
  obtain ⟨du,dv⟩ := BooleanZF.meet_bounds_d pairs alg.order m
  exact ⟨i,j,u,v,d,iu,jv,m,nz,((pos.2 _ _).mp
    (all d hd ((pos.2 _ _).mpr ⟨hd,hu,du⟩) ((pos.2 _ _).mpr ⟨hd,hv,dv⟩))).2.2⟩

include ob oc od first second in
theoremₛ product_rectangle
    (density : ∀ s, M.mem s D → ∃ a b m d e r y, M.mem m D ∧ ent m a V ∧ ent m b V ∧
      ent a r Θ ∧ ent b y Θ ∧ ent d r Δ ∧ ent e y Γ ∧
      ∀ t, M.mem t D → ent t a V → ent t b V → ent t s V)
    (rect : HasRectangle_d M B R Δ Θ p) : HasRectangle_d M B R Δ Γ p := by
  obtain_dep ⟨i,j,u,v,l,iu,jv,hl,lu,lv,all⟩ := rect
  obtain_dep ⟨s,hs,ls⟩ := second.1.1.2.2 _ hl
  obtain_dep ⟨a,b,m,d,e,r,y,hm,ma,mb,ar,by',dr,ey,cover⟩ := density _ hs
  obtain_dep ⟨l',hl',ll,lm⟩ := second.1.2.2.2 _ _ ls _ hm (cover m hm ma mb)
  have lu' := ob.trans _ _ _ hl' hl (first.2.1.output_mem_of_pairMember iu) ll lu
  have lr := (second.2.2.2 _ _ _ _ lm ar).mpr ma
  obtain_dep ⟨q,w,qw,lw,wu,wr⟩ := common_in_source Z oc first hl' iu dr lu' lr
  refine ⟨q,e,w,y,l',qw,ey,hl',lw,(second.2.2.2 _ _ _ _ lm by').mpr mb,?_⟩
  intro k hk kw ky
  have hw := first.2.1.output_mem_of_pairMember qw
  obtain_dep ⟨t,ht,kt⟩ := second.1.1.2.2 _ hk
  have kr := ob.trans _ _ _ hk hw (first.2.1.output_mem_of_pairMember dr) kw wr
  have ts := cover t ht ((second.2.2.2 _ _ _ _ kt ar).mp kr) ((second.2.2.2 _ _ _ _ kt by').mp ky)
  have sj := (second.2.2.2 _ _ _ _ ls jv).mp lv
  have tj := od.trans _ _ _ ht hs (second.2.1.input_mem_of_pairMember jv) ts sj
  exact all k hk (ob.trans _ _ _ hk hw (first.2.1.output_mem_of_pairMember iu) kw wu)
    ((second.2.2.2 _ _ _ _ kt jv).mpr tj)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
