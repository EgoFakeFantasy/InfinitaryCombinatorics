import FineGuide

/-! # Which points survive in a row?

Require each value to lie above the finite parameters, each parameter
bound to have been passed strictly, and every remaining index to be
strictly below its value. If β is present in the ambient level, also
require the cap to contain it. These tests will be invariant under
collapse at a limit point. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e z d C : M.Domain}

structure Driver (Z : M.Models ZF) (ω U B W s β p q b a : M.Domain) : Prop
    extends Approach Z ω U B W s β p q b a where
  guide : Guide_d (pairs Z) ω U B W s β p q a
  gen : Hull_d U B s β p p U

set_predicate Passed_d / passed_m (U B W s p q i z) in M :=
  ⟪∀ r, Above_d(q,z,r) → ∀ t v, Rise_d(U,B,W,s,p,r,z,t) →
    Rise_d(U,B,W,s,p,q,i,v) → Earlier_d(W,v,t)⟫

set_predicate Ready_d / ready_m (U B W s β p q b i z) in M :=
  ⟪Passed_d(U,B,W,s,p,q,i,z) ∧ ∀ x, Value_d(U,B,W,s,β,p,q,b,i,x) → z ∈ x⟫

set_predicate Marked_d / marked_m (U B W s β p q b i) in M :=
  ⟪β ∈ U → ∀ X, Cap_d(U,B,W,s,β,p,q,b,i,X) → β ∈ X⟫

set_predicate Fast_d / fast_m (U B W s β p q b a i) in M :=
  ⟪∀ j ∈ a, Incl_d(i,j) → ∀ y, Value_d(U,B,W,s,β,p,q,b,j,y) → j ∈ y⟫

set_predicate Keep_d / keep_m (U B W s β p q b a i) in M :=
  ⟪i ∈ a ∧ Fast_d(U,B,W,s,β,p,q,b,a,i) ∧ Marked_d(U,B,W,s,β,p,q,b,i) ∧
    ∀ z ∈ q, Ready_d(U,B,W,s,β,p,q,b,i,z)⟫

set_predicate Row_d / row_m (U B W s β p q b a C) in M :=
  ⟪∀ x, x ∈ C ↔ ∃ i, Keep_d(U,B,W,s,β,p,q,b,a,i) ∧ Value_d(U,B,W,s,β,p,q,b,i,x)⟫

variable {Z : M.Models ZF}

theoremₛ Driver.wide (H : Driver Z ω U B W s β p q b a) :
    Rise_d U B W s p q a s := H.guide.2.2.1.2.2.2

theoremₛ Driver.peak (H : Driver Z ω U B W s β p q b a) :
    Peak_d U B W s β p q b a β := H.toApproach.cofinal H.wide

theoremₛ Driver.qb (H : Driver Z ω U B W s β p q b a) :
    M.MemberSubset q β := H.guide.2.2.1.2.1

theoremₛ Driver.pins (H : Driver Z ω U B W s β p q b a) :
    Pins_d U B W s p q a := H.guide.2.2.1.2.2.1

theoremₛ Earlier_d.extend (h : Earlier_d W t r) (ts : M.MemberSubset t s)
    (rs : Seg_d W s r) : Earlier_d W s r :=
  ⟨rs,h.2.imp fun _ he => ⟨ts _ he.1,he.2⟩⟩

theoremₛ Passed_d.later (H : Approach Z ω U B W s β p q b a)
    (h : Passed_d U B W s p q i z) (ia : M.mem i a)
    (ij : M.MemberSubset i j) : Passed_d U B W s p q j z := by
  intro r above t v g k
  obtain ⟨u,l⟩ := H.toBasis.rise (H.iu (H.ib ia)) H.pu H.qu
  have early := h r above t u g l
  have uv := l.mono H.ord k ij
  exact early.extend uv ((g.seg H.ord).between (k.seg H.ord).1 (sub_comp early.1.1 uv))

theoremₛ Ready_d.later (H : Approach Z ω U B W s β p q b a)
    (h : Ready_d U B W s β p q b i z) (ia : M.mem i a)
    (ij : M.MemberSubset i j) : Ready_d U B W s β p q b j z := by
  obtain ⟨x,g⟩ := H.atIndex ia
  exact ⟨h.1.later H ia ij,fun y v => g.mono H.toCritical v ij z (h.2 x g)⟩

theoremₛ Marked_d.later (H : Approach Z ω U B W s β p q b a)
    (h : Marked_d U B W s β p q b i) (ia : M.mem i a)
    (ij : M.MemberSubset i j) : Marked_d U B W s β p q b j := by
  obtain ⟨X,g⟩ := H.cap ia
  exact fun bu Y k => g.mono H.toCritical k ij β (h bu X g)

theoremₛ Keep_d.later (H : Approach Z ω U B W s β p q b a)
    (h : Keep_d U B W s β p q b a i) (ja : M.mem j a)
    (ij : M.MemberSubset i j) : Keep_d U B W s β p q b a j :=
  ⟨ja,fun l la jl => h.2.1 l la (sub_comp ij jl),h.2.2.1.later H h.1 ij,
    fun z zq => (h.2.2.2 z zq).later H h.1 ij⟩

theoremₛ Keep_d.lt (h : Keep_d U B W s β p q b a i) (v : Value_d U B W s β p q b i x) :
    M.mem i x := h.2.1 i h.1 (sub_id i) x v

theoremₛ Keep_d.above (h : Keep_d U B W s β p q b a i) (v : Value_d U B W s β p q b i x) :
    M.MemberSubset q x := fun z zq => (h.2.2.2 z zq).2 x v

theoremₛ Driver.pass (H : Driver Z ω U B W s β p q b a) (zq : M.mem z q) :
    ∃ i, M.mem i a ∧ Passed_d U B W s p q i z := by
  obtain ⟨r,above⟩ := above_ex Z q z
  have ru : M.MemberSubset r U := fun y hy => H.qu y ((above y).mp hy).1
  obtain ⟨t,g⟩ := H.toBasis.rise (H.iu (H.qb _ zq)) H.pu ru
  have old := g.small Z H.ord ((H.pins z zq).2 r above)
  obtain ⟨i,ia,v,k,early⟩ := H.toApproach.past H.wide old
  refine ⟨i,ia,?_⟩
  intro d above' u w f l
  obtain rfl := Z.1.eq_of_same_members _ _ fun x => (above x).trans (above' x).symm
  obtain rfl := g.unique Z f
  obtain rfl := k.unique Z l
  exact early

theoremₛ max_ex (Z : M.Models ZF) (ao : M.IsOrdinal a)
    (ia : M.mem i a) (ja : M.mem j a) :
    ∃ k, M.mem k a ∧ M.MemberSubset i k ∧ M.MemberSubset j k := by
  rcases ao.compare_eq_l Z.1 ia ja with e|ij|ji
  · subst j; exact ⟨i,ia,sub_id i,sub_id i⟩
  · exact ⟨j,ja,(ao.mem ja).transitive i ij,sub_id j⟩
  · exact ⟨i,ia,sub_id i,(ao.mem ia).transitive j ji⟩

theoremₛ Driver.ready (H : Driver Z ω U B W s β p q b a) (zq : M.mem z q) :
    ∃ i, M.mem i a ∧ Ready_d U B W s β p q b i z := by
  obtain ⟨i,ia,h⟩ := H.pass zq
  obtain ⟨j,ja,y,w,zy⟩ := (H.peak z).mp (H.qb z zq)
  obtain ⟨k,ka,ik,jk⟩ := max_ex Z H.al.1 ia ja
  exact ⟨k,ka,h.later H.toApproach ia ik,fun x v => w.mono H.toCritical v jk z zy⟩

end InfinitaryCombinatorics.Jensen.Fine
