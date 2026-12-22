import Formalizations.UniversalNull.BlockProjection

/-! A nonzero fixed event contains an earlier event or an earlier rectangle with the prescribed second factor. Adjunction gives the bound in the ambient algebra. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}
variable {Ω₀ Ω₁ Ω₂ Ω₃ κ₀ κ₁ κ₂ κ₃ ρ₀ ρ₁ G₅ Γ₅ : M.Domain}
variable (algD : Cba_d pairs D V z) (pos : PositivePart_d M D V z I J)
    (dst : Cba_d pairs Y' L' z) (pp : PositivePart_d M Y' L' z B' R')
    (iso : Cbh_d pairs D V z Y' L' z r) (bij : M.IsSetBijectionFromTo pairs r D Y')
    (ps : ProjectSection_d pairs B' R' B₀ R₀ π Δ)
    (cap : KeyBlock_d M w P X U F₀ Ω Γ' B' Δ)
    (cover : BlockCover_d pairs w P X U F₀ Ω z B R Γ Φ Ψ r Y' L' B' R' Γ')

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate LiftRectangle_d / liftRectangle_m (D V z I Φ Ψ Δ Θ p) in M using Λ :=
  ⟪∃ x i s v d, x ∈ I ∧ inLift_sat_l(D,V,z,Φ,Ψ,Δ,x) ∧ entry_sat_l(i,s,Θ) ∧ entry_sat_l(s,v,Φ) ∧
    v ∈ I ∧ BooleanZF.meet_sat_d(D,V,x,v,d) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) ∧
    entry_sat_l(d,p,V)⟫

include algD pos dst pp iso bij ps in
theoremₛ rectangle_below (ay : ent a y Δ) (py' : ent p y r)
    (hu : M.mem u B₀) (hv : M.mem v B₀) (hl : M.mem l B₀)
    (lu : ent l u R₀) (lv : ent l v R₀)
    (low : ∀ t, M.mem t B₀ → ent t u R₀ → ent t v R₀ → ent t a R₀) :
    ∃ i j x b d, ent u i Δ ∧ ent v j Δ ∧ ent x i r ∧ ent b j r ∧
      M.mem x I ∧ M.mem b I ∧ Meet_d pairs D V x b d ∧ d ≠ z ∧ ent d p V := by
  obtain_dep ⟨i,x,ui,hx,xi⟩ := block_representative Z pos pp iso bij ps hu
  obtain_dep ⟨j,b,vj,hb,bj⟩ := block_representative Z pos pp iso bij ps hv
  obtain_dep ⟨s,t,ls,ht,ts⟩ := block_representative Z pos pp iso bij ps hl
  obtain_dep ⟨d,md⟩ := algD.meet _ _ ((pos.1 _).mp hx).1 ((pos.1 _).mp hb).1
  have td := (md.2 _ ((pos.1 _).mp ht).1).mpr
    ⟨(represent_le Z algD dst pp iso bij ps ls ui ts xi).mp lu,
     (represent_le Z algD dst pp iso bij ps ls vj ts bj).mp lv⟩
  have nz := positive_above Z algD ((pos.1 _).mp ht).1 ((pos.1 _).mp ht).2 td
  refine ⟨i,j,x,b,d,ui,vj,xi,bj,hx,hb,md,nz,?_⟩
  obtain_dep ⟨k,_,dk⟩ := iso.function.2.2 _ md.1
  have hk := (copy_positive Z pos pp iso bij dk).mp ((pos.1 _).mpr ⟨md.1,nz⟩)
  obtain_dep ⟨c,hc,kc⟩ := ps.1.1.2.2 _ hk
  have le q m n (qm : ent q m Δ) (nm : ent n m r) (dn : ent d n V) : ent c q R₀ :=
    (ps.2.2.2 _ _ _ _ kc qm).mp ((pp.2 _ _).mpr
      ⟨hk,ps.2.1.output_mem_of_pairMember qm,(embedding_le Z algD dst iso bij.1.2 dk nm).mp dn⟩)
  obtain ⟨dx,db⟩ := meet_bounds_d pairs algD.order md
  have ca := low _ hc (le _ _ _ ui xi dx) (le _ _ _ vj bj db)
  exact (embedding_le Z algD dst iso bij.1.2 dk py').mpr
    (((pp.2 _ _).mp ((ps.2.2.2 _ _ _ _ kc ay).mpr ca)).2.2)

include algD pos dst pp iso bij cover in
theoremₛ block_rectangle (hp : M.mem p I) (py' : ent p y r)
    (fixed : ∀ σ τ, ent σ τ Γ' → ent y y τ)
    (legs : ProductBases_d pairs w P F₀ z B R Γ θ W Θ) :
    LiftRectangle_d pairs D V z I Φ Ψ θ Θ p := by
  obtain_dep ⟨_,_,B₀,R₀,_,_,Γ₂,π,Δ,_,ps,_,cap,tr⟩ := cover
  obtain_dep ⟨a,ay⟩ := block_point Z pos pp iso bij cap hp py' fixed
  obtain_dep ⟨f,g,⟨early,side,dense⟩,row,other⟩ := tr.2 _ _ _ legs
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,prev,_⟩ := early
  obtain_dep ⟨m,n,u,v,l,mu,nv,hl,lu,lv,low⟩ := dense _ (ps.2.1.input_mem_of_pairMember ay)
  obtain_dep ⟨i,j,x,b,d,ui,vj,xi,bj,hx,hb,md,nz,dp⟩ := rectangle_below Z algD pos dst pp iso bij ps
    ay py' (prev.2.1.output_mem_of_pairMember mu) (side.1.output_mem_of_pairMember nv) hl lu lv low
  obtain_dep ⟨s,b',ns,sb,bj'⟩ := other _ _ _ nv vj
  exact ⟨x,n,s,b,d,hx,trace_lift Z algD dst iso bij row mu ui xi,ns,bij.1.2 _ _ _ bj' bj ▸ sb,hb,
    md,nz,dp⟩

include algD pos dst pp iso bij cover in
theoremₛ packed_dense (hp : M.mem p I) (py' : ent p y r)
    (fixed : ∀ σ τ, ent σ τ Γ' → ent y y τ) (dense : DenseBases_d pairs w P F₀ z B R Γ Ξ) :
    ∃ θ, M.mem θ Ξ ∧ ∃ x, M.mem x I ∧ ent x p V ∧ InLift_d pairs D V z Φ Ψ θ x := by
  obtain_dep ⟨_,_,B₀,R₀,_,_,Γ₂,π,Δ,_,ps,_,cap,tr⟩ := cover
  obtain_dep ⟨a,ay⟩ := block_point Z pos pp iso bij cap hp py' fixed
  obtain_dep ⟨W,ds,row⟩ := tr.1 _ dense
  obtain_dep ⟨f,hf,m,u,mu,ua⟩ := ds.2.2 _ (ps.2.1.input_mem_of_pairMember ay)
  obtain_dep ⟨θ,hθ,early⟩ := row _ hf
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,prev,_⟩ := ds.2.1 _ hf
  obtain_dep ⟨i,x,ui,hx,xi⟩ := block_representative Z pos pp iso bij ps
    (prev.2.1.output_mem_of_pairMember mu)
  exact ⟨θ,hθ,x,hx,(represent_le Z algD dst pp iso bij ps ui ay xi py').mp ua,
    trace_lift Z algD dst iso bij early mu ui xi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
