import MicroCofinality
import YesMetaZFC.SetTheory.Card.FiniteFiber

/-! # Finite batches of instructions

A predicate is small if a finite set of the ground bounds all its
solutions. We can take a finite union indexed by an internal finite
set when a binary formula describes the fibers. No external
enumeration of a finite set is involved. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

def Tiny (Z : M.Models ZF) (ω : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ A, Finite_d (pairs Z) ω A ∧ ∀ x, P x → M.mem x A

variable {Z : M.Models ZF} {P₁ P₂ : M.Domain → Prop}

theoremₛ Tiny.sub (h : Tiny Z ω P₁) (g : ∀ x, P₂ x → P₁ x) : Tiny Z ω P₂ :=
  h.imp fun _ t => ⟨t.1,fun _ a => t.2 _ (g _ a)⟩

theoremₛ Tiny.finite (h : Tiny Z ω P₁) (g : ∀ x, M.mem x A → P₁ x) :
    Finite_d (pairs Z) ω A := by
  obtain ⟨_,f,k⟩ := h
  exact ZF.finite_subset_l (pairs Z) Z f fun x m => k x (g x m)

theoremₛ Tiny.union (h : Tiny Z ω P₁) (hw : M.IsOmega ω) (g : Tiny Z ω P₂) :
    Tiny Z ω (fun x => P₁ x ∨ P₂ x) := by
  obtain ⟨A,f,k⟩ := h
  obtain ⟨B,d,l⟩ := g
  obtainₛ C, u := ⟪A ∪ B⟫
  exact ⟨C,ZF.finite_union_l (pairs Z) Z hw f d u,fun x m =>
    (u x).mpr (m.imp (k x) (l x))⟩

theoremₛ tiny_single (Z : M.Models ZF) (hw : M.IsOmega ω) (x : M.Domain) :
    Tiny Z ω (fun y => y = x) := by
  obtain ⟨A,f,g⟩ := singleton_ex Z hw x
  exact ⟨A,f,fun y e => (g y).mpr e⟩

theoremₛ tiny_one (Z : M.Models ZF) (hw : M.IsOmega ω)
    (h : ∀ x y, P₁ x → P₁ y → x = y) : Tiny Z ω P₁ := by
  classical
  by_cases b : ∃ x, P₁ x
  · obtain ⟨x,k⟩ := b
    exact (tiny_single Z hw x).sub fun y m => h _ _ m k
  exact (tiny_single Z hw ω).sub fun _ m => (b ⟨_,m⟩).elim

theoremₛ tiny_fiber (Z : M.Models ZF) (hw : M.IsOmega ω) {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (A U : M.Domain)
    (R : M.Domain → M.Domain → Prop)
    (read : ∀ a x, φ.denote ρ a x ↔ R a x)
    (fa : Finite_d (pairs Z) ω A) (each : ∀ a, M.mem a A → Tiny Z ω (R a)) :
    Tiny Z ω (fun x => M.mem x U ∧ ∃ a, M.mem a A ∧ R a x) := by
  let I := pairs Z
  obtain ⟨_,_,F,g,data⟩ := ZF.fiber_function_l I Z φ ρ A U
  obtainₛ D, d := ⟪ranₛ(F)⟫ using I
  obtainₛ B, u := ⟪⋃D⟫
  have gf : M.IsSetFunctionFromTo I F A D :=
    ⟨g.1,g.2.1,fun a ha => (g.2.2 a ha).imp fun _ v => ⟨(d _).mpr ⟨a,v.2⟩,v.2⟩⟩
  have on : M.IsSetSurjectiveOnto I F A D :=
    fun _ h => ((d _).mp h).imp fun _ e => ⟨g.input_mem_of_pairMember e,e⟩
  refine ⟨B,ZF.finite_union_family_l I Z hw (ZF.finite_image_l I Z hw fa gf on) ?_ u,?_⟩
  · intro V vd
    obtain ⟨a,e⟩ := (d _).mp vd
    obtain ⟨aa,r⟩ := (data _ _).mp e
    exact (each _ aa).finite fun x xv => (read _ _).mp ((r x).mp xv).2
  rintro x ⟨xu,a,aa,m⟩
  obtain ⟨V,vd,e⟩ := gf.2.2 a aa
  exact (u _).mpr ⟨V,vd,(((data a V).mp e).2 _).mpr ⟨xu,(read a x).mpr m⟩⟩

theoremₛ triple_ex (Z : M.Models ZF) (a b c : M.Domain) : ∃ w, Rd_triple_d w a b c := by
  obtain ⟨p,h⟩ := (pairs Z).total b c
  obtain ⟨w,k⟩ := (pairs Z).total a p
  exact ⟨w,p,h,k⟩

set_predicate Args_d / args_m (w m i x y k a b) in M :=
  ⟪∃ q r s, Rd_triple_d(q,i,x,y) ∧ Rd_triple_d(r,k,a,b) ∧
    kpair_sat_l(s,q,r) ∧ kpair_sat_l(w,m,s)⟫

set_predicate Inputs_d / inputs_m (p m i x y k a b) in M :=
  ⟪m ∈ p ∧ i ∈ p ∧ x ∈ p ∧ y ∈ p ∧ k ∈ p ∧ a ∈ p ∧ b ∈ p⟫

theoremₛ args_ex (Z : M.Models ZF) (m i x y k a b : M.Domain) :
    ∃ w, Args_d w m i x y k a b := by
  obtain ⟨q,g⟩ := triple_ex Z i x y
  obtain ⟨r,h⟩ := triple_ex Z k a b
  obtain ⟨s,t⟩ := (pairs Z).total q r
  obtain ⟨w,e⟩ := (pairs Z).total m s
  exact ⟨w,q,r,s,g,h,t,e⟩

theoremₛ Args_d.inj (h : Args_d w m i x y k a b) (g : Args_d w n j u v l c d) :
    m = n ∧ i = j ∧ x = u ∧ y = v ∧ k = l ∧ a = c ∧ b = d := by
  obtain ⟨_,_,_,t,r,e,o⟩ := h
  obtain ⟨_,_,_,t',r',e',o'⟩ := g
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M o o'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M e e'
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t t'
  exact ⟨rfl,rfl,rfl,rfl,pc_triple_inj_l r r'⟩

theoremₛ args_bound (Z : M.Models ZF) (hw : M.IsOmega ω) (fp : Finite_d (pairs Z) ω p) :
    ∃ A, Finite_d (pairs Z) ω A ∧ ∀ w m i x y k a b, Args_d w m i x y k a b →
      Inputs_d p m i x y k a b → M.mem w A := by
  let I := pairs Z
  obtainₛ D, d := ⟪p × p⟫ using I
  obtainₛ T, t := ⟪p × D⟫ using I
  obtainₛ B, s := ⟪T × T⟫ using I
  obtainₛ A, u := ⟪p × B⟫ using I
  have fd := ZF.finite_product_l I Z hw fp fp d
  have ft := ZF.finite_product_l I Z hw fp fd t
  have fb := ZF.finite_product_l I Z hw ft ft s
  have triple q i x y (h : Rd_triple_d q i x y) (r : M.mem i p)
      (b : M.mem x p) (c : M.mem y p) : M.mem q T := by
    obtain ⟨z,f,g⟩ := h
    exact (t _).mpr ⟨i,r,z,(d z).mpr ⟨x,b,y,c,f⟩,g⟩
  refine ⟨A,ZF.finite_product_l I Z hw fp fb u,?_⟩
  rintro w m i x y k a b ⟨q,r,z,h,g,e,f⟩ ⟨v,j,l,y',n,c,b'⟩
  exact (u w).mpr ⟨m,v,z,(s z).mpr
    ⟨q,triple _ _ _ _ h j l y',r,triple _ _ _ _ g n c b',e⟩,f⟩


end InfinitaryCombinatorics.Jensen.Fine
