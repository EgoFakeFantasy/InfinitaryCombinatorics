import Formalizations.UniversalNull.NamedArrows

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
variable (en : ∀ d, M.mem d D → ∀ p, M.mem p d → M.mem p B)
    (apart : ∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e)
    (self : ∀ d, M.mem d D → ent d d S)
    (trans : ∀ f e d, M.mem f D → M.mem e D → M.mem d D → ent f e S → ent e d S → ent f d S)
variable (named : NamedPoints_d M D N) (law : ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q)
    (he : M.mem e D) (hd : M.mem d D) (ed : ent e d S)
variable (arrows : ∀ e d, M.mem e D → M.mem d D → ent e d S → NamedArrow_d M V N e d)
    (orders : ∀ e, M.mem e D → Cond_order_d M e V e)
    (loc : ∀ x, M.mem x B → ∃ d, M.mem d D ∧ M.mem x d)

include Z en apart self trans named law arrows orders loc in
theoremₛ named_fibres : Fibres M B R B D S := by
  have localR d (hd : M.mem d D) p q (hp : M.mem p d) (hq : M.mem q d) :=
    at_owner apart self named law hd hp hq
  have nz d (hd : M.mem d D) p (hp : M.mem p d) := proper Z (en d hd p hp)
  refine ⟨⟨?_,?_,?_⟩,self,trans,fun d hd p hp => ⟨en _ hd _ hp,nz _ hd _ hp⟩,
    fun _ h _ => loc _ h,?_,?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨d,hd,xd⟩ := loc _ hx
    exact (localR _ hd _ _ xd xd).mpr ((orders _ hd).refl _ xd)
  · intro x y z hx hy hz
    obtain_dep ⟨f,hf,xf⟩ := loc _ hx
    obtain_dep ⟨e,he,ye⟩ := loc _ hy
    obtain_dep ⟨d,hd,zd⟩ := loc _ hz
    exact named_trans apart trans law arrows orders hf he hd xf ye zd
  · intro p hp pb
    obtain_dep ⟨_,_,d,hd,_,bd,_⟩ := (law _ _).mp pb
    exact (KP.mem_irrefl_d kp _ (en _ hd _ bd)).elim
  · exact fun _ _ he hd _ _ hx hy xy => ((point_order_at apart law he hd hx hy).mp xy).1
  · intro e d he hd ed p hp
    obtain_dep ⟨x,hx,xp⟩ := (arrows _ _ he hd ed).1 _ hp
    exact ⟨x,hx,(retained_order apart named law he hd ed hp hx xp hx).mpr
      ((orders _ he).refl _ hx)⟩
  · rintro e d he hd ed x y hx hy ⟨l,ll,ly⟩
    obtain_dep ⟨f,hf,hl⟩ := loc _ ll.1
    obtain_dep ⟨r,hr,rx,ry⟩ := reflect_tags Z apart named law he hd ed arrows hx hy hf hl ll.2.2 ly
    exact ⟨r,hr,(localR _ he _ _ hr hx).mpr rx,ry⟩
  intro e d he hd ed x hx
  have arr := arrows _ _ he hd ed
  obtain_dep ⟨q,hq,project⟩ := arr.2.2 _ hx
  refine ⟨q,hq,?_⟩
  intro p hp pq
  obtain_dep ⟨y,hy,yp⟩ := arr.1 _ hp
  obtain_dep ⟨r,rr,ry⟩ := project _ hp ((localR _ hd _ _ hp hq).mp pq) _ hy yp
  exact ⟨r,⟨en _ he _ rr.1,nz _ he _ rr.1,(localR _ he _ _ rr.1 hx).mpr rr.2.2⟩,
    (retained_order apart named law he hd ed hp hy yp rr.1).mpr ry⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
