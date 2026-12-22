import Formalizations.UniversalNull.Swap

/-! A normalized forest condition is a label function on ω × 2^ω.
The bounded support and the bounds on prefix lengths are internal.
Subdivision with unchanged labels yields exactly the same condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

section
variable (M : Structure.{u})
set_predicate Label_d / label_m (p k x a) in M :=
  ⟪∃ i, kpair_sat_l(i,k,x) ∧ entry_sat_l(i,a,p)⟫

set_predicate Level_d / level_m (w P b p n) in M :=
  ⟪(∀ k ∈ w, k ∉ n → ∀ x ∈ P, Label_d(p,k,x,b)) ∧
    ∀ k ∈ w, ∀ x ∈ P, ∀ y ∈ P, CantorMass.agree_sat_l(n,x,y) →
      ∀ a, Label_d(p,k,x,a) → Label_d(p,k,y,a)⟫

set_predicate Refine_d / refine_m (w P R p q) in M :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ∀ a c, Label_d(p,k,x,a) → Label_d(q,k,x,c) → entry_sat_l(a,c,R)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Tree_d / tree_m (w P X T b p) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p,X,T) ∧ ∃ n ∈ w, level_sat_l(w,P,b,p,n)⟫

set_predicate System_d / system_m (w P X T R b D V) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(X,w,P) ∧
    (∀ p, p ∈ D ↔ Tree_d(w,P,X,T,b,p)) ∧
    ∀ p q, entry_sat_l(p,q,V) ↔ p ∈ D ∧ q ∈ D ∧ refine_sat_l(w,P,R,p,q)⟫
end

theoremₛ build (w P T R b : M.Domain) :
    ∃ X D V, System_d pairs w P X T R b D V := by
  obtainₛ X,prod := ⟪w × P⟫ using pairs
  obtainₛ W,box := ⟪X × T⟫ using pairs
  obtainₛ D,cut := ⟪p ∈ 𝒫(W) | tree_sat_l(w,P,X,T,b,p)⟫ using pairs
  obtainₛ V,graph,read := ⟪p,q ∈ D | refine_sat_l(w,P,R,p,q)⟫ using pairs
  refine ⟨X,D,V,prod,fun p => (cut p).trans ⟨And.right,?_⟩,read⟩
  intro tree
  refine ⟨?_,tree⟩
  intro u hu
  obtain_dep ⟨i,a,ia⟩ := tree.1.1.1 u hu
  have e : ent i a p := ⟨u,ia,hu⟩
  exact (box u).mpr ⟨i,tree.1.input_mem_of_pairMember e,a,tree.1.output_mem_of_pairMember e,ia⟩

theoremₛ lookup (prod : M.IsCartesianProduct pairs X w P)
    (fn : M.IsSetFunctionFromTo pairs p X T) (hk : M.mem k w) (hx : M.mem x P) :
    ∃ a, M.mem a T ∧ Label_d M p k x a := by
  obtain_dep ⟨i,key⟩ := (pairs).total k x
  obtain_dep ⟨a,ha,ia⟩ := fn.2.2 i ((prod i).mpr ⟨k,hk,x,hx,key⟩)
  exact ⟨a,ha,i,key,ia⟩

theoremₛ unique (fn : M.IsSetFunctionFromTo pairs p X T)
    (h : Label_d M p k x a) (l : Label_d M p k x c) : a = c := by
  obtain_dep ⟨i,key,ia⟩ := h
  obtain_dep ⟨j,key',jc⟩ := l
  have eq := kpair_unique_l M Z.1 key key'
  exact fn.1.2 i a c ia (eq.symm ▸ jc)

theoremₛ label_mem (fn : M.IsSetFunctionFromTo pairs p X T)
    (h : Label_d M p k x a) : M.mem a T := by
  obtain_dep ⟨i,_,ia⟩ := h
  exact fn.output_mem_of_pairMember ia

theoremₛ label_ext (prod : M.IsCartesianProduct pairs X w P)
    (fp : M.IsSetFunctionFromTo pairs p X T) (fq : M.IsSetFunctionFromTo pairs q X T)
    (same : ∀ k, M.mem k w → ∀ x, M.mem x P → ∀ a, Label_d M p k x a ↔ Label_d M q k x a) :
    p = q := by
  have sub u v (fu : M.IsSetFunctionFromTo pairs u X T)
      (h : ∀ k, M.mem k w → ∀ x, M.mem x P → ∀ a, Label_d M u k x a → Label_d M v k x a) :
      M.MemberSubset u v := by
    intro d hd
    obtain_dep ⟨i,a,key⟩ := fu.1.1 d hd
    have ia : ent i a u := ⟨d,key,hd⟩
    obtain_dep ⟨k,hk,x,hx,ix⟩ := (prod i).mp (fu.input_mem_of_pairMember ia)
    obtain_dep ⟨j,jx,e,jk,he⟩ := h k hk x hx a ⟨i,ix,ia⟩
    have eq := kpair_unique_l M Z.1 ix jx
    subst j
    exact (kpair_unique_l M Z.1 jk key) ▸ he
  exact Z.1.eq_of_same_members p q fun d =>
    ⟨sub p q fp (fun k hk x hx a => (same k hk x hx a).mp) d,
      sub q p fq (fun k hk x hx a => (same k hk x hx a).mpr) d⟩

theoremₛ level_mono (level : Level_d M w P b p n) (nm : M.MemberSubset n m) :
    Level_d M w P b p m :=
  ⟨fun k hk h => level.1 k hk (fun kn => h (nm k kn)),
    fun k hk x hx y hy h => level.2 k hk x hx y hy (trim nm h)⟩

theoremₛ order (sys : System_d pairs w P X T R b D V) (labels : Cond_order_d M T R T) :
    Cond_order_d M D V D := by
  constructor
  · intro p hp
    have fn := ((sys.2.1 p).mp hp).1
    apply (sys.2.2 p p).mpr
    refine ⟨hp,hp,?_⟩
    intro k _ x _ a c ha hc
    exact (unique Z fn ha hc) ▸ labels.refl a (label_mem Z fn ha)
  · intro p q r hp hq hr pq qr
    refine (sys.2.2 p r).mpr ⟨hp,hr,?_⟩
    intro k hk x hx a c ha hc
    obtain_dep ⟨d,hd,key⟩ := lookup Z sys.1 ((sys.2.1 q).mp hq).1 hk hx
    exact labels.trans a d c (label_mem Z ((sys.2.1 p).mp hp).1 ha) hd
      (label_mem Z ((sys.2.1 r).mp hr).1 hc) (((sys.2.2 p q).mp pq).2.2 k hk x hx a d ha key)
      (((sys.2.2 q r).mp qr).2.2 k hk x hx d c key hc)
  intro p _ bad
  exact (KP.mem_irrefl_d kp D ((sys.2.2 p D).mp bad).2.1).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
