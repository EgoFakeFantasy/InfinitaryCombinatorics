import Formalizations.UniversalNull.PrefixReindex
import Formalizations.UniversalNull.RandomTrace

/-! A prefix permutation defined on a dense set acts on every finite-level forest, even when the domain has grown. -/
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
open Forest Insertion BooleanZF Support RandomInput Prefix
variable (sys : System_d pairs w P X T R b D V) (dense : DenseReals_d M w P Q)
    (points : ∀ k, M.mem k w → ∀ x, M.mem x Q →
      ∃ l, M.mem l w ∧ ∃ y, M.mem y Q ∧ Point_d M f k x l y)
    (modulus : ∀ n, M.mem n w → ∃ m, M.mem m w ∧ M.MemberSubset n m ∧
      (∀ k x l y, Point_d M f k x l y → ¬ M.mem k m → k = l ∧ x = y) ∧
      ∀ k, M.mem k w → ∀ x, M.mem x Q → ∀ u, M.mem u Q → Agree_d M m x u →
        ∀ l y j v, Point_d M f k x l y → Point_d M f k u j v → l = j ∧ Agree_d M n y v)

include hw sys dense in
theoremₛ dense_agreement (hp : M.mem p D) (hq : M.mem q D)
    (test : ∀ k, M.mem k w → ∀ x, M.mem x Q → ∀ a, Forest.Label_d M p k x a ↔ Forest.Label_d M q k x a) :
    p = q := by
  obtain_dep ⟨fp,n,hn,lp⟩ := (sys.2.1 _).mp hp
  obtain_dep ⟨fq,m,hm,lq⟩ := (sys.2.1 _).mp hq
  obtain_dep ⟨d,hd,nd,md⟩ := join_nat Z hw hn hm
  apply Forest.label_ext Z sys.1 fp fq
  intro k hk x hx a
  obtain_dep ⟨y,hy,xy⟩ := dense.2 x hx d hd
  have hy' := dense.1 y hy
  exact ⟨fun h => lq.2 k hk y hy' x hx (trim md (flip xy)) a
    ((test k hk y hy a).mp (lp.2 k hk x hx y hy' (trim nd xy) a h)),
    fun h => lp.2 k hk y hy' x hx (trim nd (flip xy)) a
      ((test k hk y hy a).mpr (lq.2 k hk x hx y hy' (trim md xy) a h))⟩

include hw sys dense in
theoremₛ dense_refine (hp : M.mem p D) (hq : M.mem q D)
    (test : Refine_d M w Q R p q) : ent p q V := by
  obtain_dep ⟨_,n,hn,lp⟩ := (sys.2.1 _).mp hp
  obtain_dep ⟨_,m,hm,lq⟩ := (sys.2.1 _).mp hq
  obtain_dep ⟨d,hd,nd,md⟩ := join_nat Z hw hn hm
  refine (sys.2.2 _ _).mpr ⟨hp,hq,?_⟩
  intro k hk x hx a c ha hc
  obtain_dep ⟨y,hy,xy⟩ := dense.2 x hx d hd
  exact test k hk y hy a c (lp.2 k hk x hx y (dense.1 y hy) (trim nd xy) a ha)
    (lq.2 k hk x hx y (dense.1 y hy) (trim md xy) c hc)

include sys dense points modulus in
theoremₛ dense_reindex (hp : M.mem p D) :
    ∃ q, M.mem q D ∧ Reindexed_d M w Q f p q := by
  obtain_dep ⟨fp,n,hn,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨m,hm,nm,off,uniform⟩ := modulus n hn
  obtainₛ q,fq,read := ⟪r ∈ X ↦ a ∈ T | ∃ k ∈ w, ∃ x ∈ P, kpair_sat_l(r,k,x) ∧
    ∃ u ∈ Q, CantorMass.agree_sat_l(m,x,u) ∧ ∃ l ∈ w, ∃ y ∈ Q,
      Prefix.point_sat_l(f,k,u,l,y) ∧ Forest.label_sat_l(p,l,y,a)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨k,hk,x,hx,rx⟩ := (sys.1 r).mp hr
    obtain_dep ⟨u,hu,xu⟩ := dense.2 x hx m hm
    obtain_dep ⟨l,hl,y,hy,uy⟩ := points k hk u hu
    obtain_dep ⟨a,_,ay⟩ := Forest.lookup Z sys.1 fp hl (dense.1 _ hy)
    exact ⟨a,k,hk,x,hx,rx,u,hu,xu,l,hl,y,hy,uy,ay⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ay⟩
    exact Forest.label_mem Z fp ay
  case unique =>
    rintro r _ a c ⟨k,hk,x,_,rx,u,hu,xu,l,hl,y,hy,uy,ay⟩
      ⟨k',_,x',_,rx',t,ht,xt,j,_,v,hv,tv,cv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx rx'
    obtain ⟨rfl,yv⟩ := uniform _ hk _ hu _ ht (link (flip xu) xt) _ _ _ _ uy tv
    exact Forest.unique Z fp (lp.2 _ hl _ (dense.1 _ hy) _ (dense.1 _ hv) yv _ ay) cv
  have write {k x u l y a} (hk : M.mem k w) (hx : M.mem x P) (hu : M.mem u Q)
      (xu : Agree_d M m x u) (hl : M.mem l w) (hy : M.mem y Q) (uy : Point_d M f k u l y)
      (ay : Forest.Label_d M p l y a) : Forest.Label_d M q k x a := by
    obtain_dep ⟨r,rx⟩ := (pairs).total k x
    exact ⟨r,rx,(read r a).mpr ⟨(sys.1 r).mpr ⟨k,hk,x,hx,rx⟩,k,hk,x,hx,rx,u,hu,xu,l,hl,y,hy,uy,ay⟩⟩
  refine ⟨q,(sys.2.1 q).mpr ⟨fq,m,hm,?_,?_⟩,?_⟩
  · intro k hk out x hx
    obtain_dep ⟨u,hu,xu⟩ := dense.2 x hx m hm
    obtain_dep ⟨l,hl,y,hy,uy⟩ := points k hk u hu
    obtain ⟨rfl,rfl⟩ := off _ _ _ _ uy out
    exact write hk hx hu xu hl hy uy (lp.1 _ hk (fun h => out (nm _ h)) _ (dense.1 _ hu))
  · rintro k hk x hx t ht xt a ⟨r,rx,ra⟩
    obtain_dep ⟨_,k',_,x',_,rx',u,hu,xu,l,hl,y,hy,uy,ay⟩ := (read _ _).mp ra
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx rx'
    exact write hk ht hu (link (flip xt) xu) hl hy uy ay
  intro k hk x hx l hl y hy xy a
  have back := fun {c} (h : Forest.Label_d M p l y c) =>
    write hk (dense.1 _ hx) hx (fun _ _ => Iff.rfl) hl hy xy h
  refine ⟨fun h => ?_,back⟩
  obtain_dep ⟨c,_,hc⟩ := Forest.lookup Z sys.1 fp hl (dense.1 _ hy)
  exact (Forest.unique Z fq (back hc) h) ▸ hc

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
