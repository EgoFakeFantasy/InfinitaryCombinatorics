import Formalizations.UniversalNull.TagOrders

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

variable (M : Structure.{u}) in
set_predicate NamedArrow_d / namedArrow_m (V N e d) in M :=
  ⟪(∀ p ∈ d, ∃ x ∈ e, retains_sat_l(N,x,p)) ∧
    (∀ p ∈ d, ∀ q ∈ d, ∀ x ∈ e, ∀ y ∈ e, retains_sat_l(N,x,p) → retains_sat_l(N,y,q) →
      (entry_sat_l(p,q,V) → entry_sat_l(x,y,V)) ∧
      (cmp_sat_l(e,V,e,x,y) → cmp_sat_l(d,V,d,p,q))) ∧
    ∀ x ∈ e, ∃ q ∈ d, ∀ p ∈ d, entry_sat_l(p,q,V) →
      ∀ y ∈ e, retains_sat_l(N,y,p) → cmp_sat_l(e,V,e,x,y)⟫

variable (arrows : ∀ e d, M.mem e D → M.mem d D → ent e d S → NamedArrow_d M V N e d)
    (orders : ∀ e, M.mem e D → Cond_order_d M e V e)

include he hd ed apart law named in
theoremₛ retained_order (hp : M.mem p d) (hx : M.mem x e) (r : Retains_d M N x p)
    (hy : M.mem y e) : ent y p R ↔ ent y x V := by
  refine (point_order_at apart law he hd hy hp).trans ⟨?_,fun h => ⟨ed,x,hx,r,h⟩⟩
  rintro ⟨_,t,ht,tp,yt⟩
  obtain rfl := retained_unique named he hd ht hx hp tp r
  exact yt

include trans apart law arrows orders in
theoremₛ named_trans (hf : M.mem f D) (he : M.mem e D) (hd : M.mem d D)
    (hx : M.mem x f) (hy : M.mem y e) (hz : M.mem z d)
    (xy : ent x y R) (yz : ent y z R) : ent x z R := by
  obtain_dep ⟨fe,l,hl,ly,xl⟩ := (point_order_at apart law hf he hx hy).mp xy
  obtain_dep ⟨ed,m,hm,mz,ym⟩ := (point_order_at apart law he hd hy hz).mp yz
  have arr := arrows f e hf he fe
  obtain_dep ⟨u,hu,um⟩ := arr.1 _ hm
  have lu := (arr.2.1 _ hy _ hm _ hl _ hu ly um).1 ym
  exact (point_order_at apart law hf hd hx hz).mpr
    ⟨trans _ _ _ hf he hd fe ed,u,hu,fun i h => um i (mz i h),
      (orders _ hf).trans _ _ _ hx hl hu xl lu⟩

include Z apart named law he hd ed arrows in
theoremₛ reflect_tags (hx : M.mem x e) (hy : M.mem y d)
    (hf : M.mem f D) (hl : M.mem l f) (lx : ent l x R) (ly : ent l y R) :
    ∃ r, M.mem r e ∧ ent r x V ∧ ent r y R := by
  obtain_dep ⟨fe,x',hx',rx,lx'⟩ := (point_order_at apart law hf he hl hx).mp lx
  obtain_dep ⟨_,y',hy',ry,ly'⟩ := (point_order_at apart law hf hd hl hy).mp ly
  obtain_dep ⟨q,hq,qy⟩ := (arrows _ _ he hd ed).1 _ hy
  have arr := arrows _ _ hf he fe
  obtain_dep ⟨z,hz,zq⟩ := arr.1 _ hq
  obtain rfl := retained_unique named hf hd hy' hz hy ry (fun i h => zq i (qy i h))
  obtain_dep ⟨r,rr,rq⟩ := (arr.2.1 _ hx _ hq _ hx' _ hy' rx zq).2
    ⟨l,⟨hl,proper Z hl,lx'⟩,ly'⟩
  exact ⟨r,rr.1,rr.2.2,(retained_order apart named law he hd ed hy hq qy rr.1).mpr rq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
