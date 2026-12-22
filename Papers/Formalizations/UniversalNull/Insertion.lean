import Formalizations.UniversalNull.Rectangles

/-! The change of parentheses used in the insertion of a petal.
Here H is the enlarged old top, B is the sampling stage and U is the
common base. The A coordinate is retained pointwise. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => KPair_d M
variable {H R A S B J U T p q g r D V L W E K l f x y h a b i j k : M.Domain}

section
variable (M : Structure.{u})
set_predicate Expand_d / expand_m (p x y) in M :=
  ⟪∃ h a b t, kpair_sat_l(x,h,a) ∧ entry_sat_l(h,b,p) ∧ kpair_sat_l(t,b,a) ∧ kpair_sat_l(y,h,t)⟫
end
section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Iso_d / iso_m (p D V E K f) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(f,D,E) ∧
    (∀ x y, entry_sat_l(x,y,f) → expand_sat_l(p,x,y)) ∧
    ∀ x y u v, entry_sat_l(x,u,f) → entry_sat_l(y,v,f) →
      (entry_sat_l(x,y,V) ↔ entry_sat_l(u,v,K))⟫
end

/-- Expand the pair (h,a) into (h,(p(h),a)). -/
theoremₛ rebracket (top : Projection_d pairs H R B J p)
    (comp : ∀ h u, ent h u r ↔ ∃ b, ent h b p ∧ ent b u g)
    (fst : ∀ t b, ent t b l ↔ M.mem t L ∧ ∃ a, kp t b a)
    (mid : Grid_d M B J A S g q L W)
    (flat : Grid_d M H R A S r q D V)
    (nested : Grid_d M H R L W p l E K) :
    ∃ f, Iso_d pairs p D V E K f := by
  obtainₛ f,fn,read := ⟪x ∈ D ↦ y ∈ E | expand_sat_l(p,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨h,hh,a,_,e,_⟩ := (flat.1 x).mp hx
    obtain_dep ⟨b,_,hb⟩ := top.1.2.2 h hh
    obtain_dep ⟨t,d⟩ := (pairs).total b a
    obtain_dep ⟨y,m⟩ := (pairs).total h t
    exact ⟨y,h,a,b,t,e,hb,d,m⟩
  case unique =>
    rintro x _ y z ⟨h,a,b,t,e,hb,d,m⟩ ⟨i,j,c,s,n,ic,k,v⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e n
    have eq := top.1.1.2 _ _ _ hb ic
    subst c
    have same := kpair_unique_l M Z.1 d k
    subst s
    exact kpair_unique_l M Z.1 m v
  case bound =>
    rintro x y hx ⟨h,a,b,t,e,hb,d,m⟩
    obtain_dep ⟨i,hi,j,hj,n,u,iu,ju⟩ := (flat.1 x).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M n e
    obtain_dep ⟨c,ic,cu⟩ := (comp _ _).mp iu
    have eq := top.1.1.2 _ _ _ hb ic
    subst c
    have ht := (mid.1 t).mpr ⟨b,top.1.output_mem_of_pairMember hb,_,hj,d,u,cu,ju⟩
    exact (nested.1 y).mpr ⟨_,hi,t,ht,m,b,hb,(fst t b).mpr ⟨ht,_,d⟩⟩
  have expand x y (e : ent x y f) := ((read x y).mp e).2
  refine ⟨f,⟨⟨fn,?_⟩,?_⟩,expand,?_⟩
  · intro x z y xy zy
    obtain_dep ⟨h,a,b,t,e,_,d,m⟩ := expand x y xy
    obtain_dep ⟨i,j,c,s,n,_,k,v⟩ := expand z y zy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M m v
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M d k
    exact kpair_unique_l M Z.1 e n
  · intro y hy
    obtain_dep ⟨h,hh,t,ht,m,b,hb,tb⟩ := (nested.1 y).mp hy
    obtain_dep ⟨_,a,d⟩ := (fst t b).mp tb
    obtain_dep ⟨c,_,j,hj,k,u,cu,ju⟩ := (mid.1 t).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M d k
    obtain_dep ⟨x,e⟩ := (pairs).total h a
    have hx := (flat.1 x).mpr ⟨h,hh,a,hj,e,u,(comp h u).mpr ⟨b,hb,cu⟩,ju⟩
    exact ⟨x,hx,(read x y).mpr ⟨hx,h,a,b,t,e,hb,d,m⟩⟩
  intro x z y v xy zv
  obtain_dep ⟨h,a,b,t,e,hb,d,m⟩ := expand x y xy
  obtain_dep ⟨i,j,c,s,n,ic,k,w⟩ := expand z v zv
  have hy := fn.output_mem_of_pairMember xy
  have hv := fn.output_mem_of_pairMember zv
  have inner y h t (hy : M.mem y E) (m : kp y h t) : M.mem t L := by
    obtain_dep ⟨_,_,_,ht,d,_⟩ := (nested.1 y).mp hy
    exact (kpair_injective_l M d m).2 ▸ ht
  constructor
  · intro le
    obtain ⟨hi,aj⟩ := (coord e n).mp ((flat.2 x z).mp le).2.2
    exact (nested.2 y v).mpr ⟨hy,hv,(coord m w).mpr ⟨hi,
      (mid.2 t s).mpr ⟨inner y h t hy m,inner v i s hv w,
        (coord d k).mpr ⟨top.2.2.1 h i b c hb ic hi,aj⟩⟩⟩⟩
  intro le
  obtain ⟨hi,ts⟩ := (coord m w).mp ((nested.2 y v).mp le).2.2
  exact (flat.2 x z).mpr ⟨fn.input_mem_of_pairMember xy,fn.input_mem_of_pairMember zv,
    (coord e n).mpr ⟨hi,((coord d k).mp ((mid.2 t s).mp ts).2.2).2⟩⟩


section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
set_predicate Insertion_d / insertion_m () bound in M using I, hE :=
  ⟪∀ H R B J A S U T p g q,
    cond_order_sat_l(H,R,H) → cond_order_sat_l(B,J,B) → cond_order_sat_l(A,S,A) →
    cond_order_sat_l(U,T,U) → projection_sat_l(H,R,B,J,p) → projection_sat_l(B,J,U,T,g) →
    projection_sat_l(A,S,U,T,q) →
    ∃ r L W l D V E K f,
      projection_sat_l(H,R,U,T,r) ∧
      (∀ h u, entry_sat_l(h,u,r) ↔ ∃ b, entry_sat_l(h,b,p) ∧ entry_sat_l(b,u,g)) ∧
      grid_sat_l(B,J,A,S,g,q,L,W) ∧ cond_order_sat_l(L,W,L) ∧
      projection_sat_l(L,W,B,J,l) ∧
      (∀ t b, entry_sat_l(t,b,l) ↔ t ∈ L ∧ ∃ a, kpair_sat_l(t,b,a)) ∧
      grid_sat_l(H,R,A,S,r,q,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      grid_sat_l(H,R,L,W,p,l,E,K) ∧ cond_order_sat_l(E,K,E) ∧
      refines_sat_l(B,J,A,S,U,T,g,q,L) ∧ refines_sat_l(H,R,A,S,U,T,r,q,D) ∧
      refines_sat_l(H,R,L,W,B,J,p,l,E) ∧ iso_sat_l(p,D,V,E,K,f)⟫
end

theoremₛ insert_rectangles : Insertion_d pairs := by
  intro H R B J A S U T p g q oh ob oa _ top base other
  obtain_dep ⟨r,proj,comp⟩ := compose Z top base
  obtain_dep ⟨L,W,mid⟩ := make_grid Z B J A S g q
  obtain_dep ⟨l,pr,fst⟩ := first Z base other mid
  obtain_dep ⟨D,V,flat⟩ := make_grid Z H R A S r q
  obtain_dep ⟨E,K,nested⟩ := make_grid Z H R L W p l
  obtain_dep ⟨f,iso⟩ := rebracket Z top comp fst mid flat nested
  have ol := order Z mid ob oa
  exact ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,fst,flat,order Z flat oh oa,nested,
    order Z nested oh ol,refine_rectangle Z base other mid.1,
    refine_rectangle Z proj other flat.1,refine_rectangle Z top pr nested.1,iso⟩

def insertion : Sentence := ⟨insertion_m,insertion_m_freeClosed⟩

theoremₛ derives_insertion : Derives ZFC insertion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (insertion_sat_l I z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (insert_rectangles z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
