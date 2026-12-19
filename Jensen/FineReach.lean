import FineFixed

/-! # The cut reached by a hull

The reach of a seed is the downward closure of all instructions it can
activate. At a proper reach the same hull can be computed using just
that initial segment. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

structure Basis (Z : M.Models ZF) (ω U B W s : M.Domain) : Prop where
  hw : M.IsOmega ω
  base : Stock_d (pairs Z) ω U B
  top : Stock_d (pairs Z) ω U s
  ord : Order W s

structure Critical (Z : M.Models ZF) (ω U B W s β p b : M.Domain) : Prop
    extends Basis Z ω U B W s where
  bl : M.IsLimitOrdinal β
  bu : M.MemberSubset β U
  pu : M.MemberSubset p U
  fp : Finite_d (pairs Z) ω p
  th : Threshold_d B s β p b
  prev : ∀ t, Earlier_d W s t → Abundant_d B t β p

variable {Z : M.Models ZF}

theoremₛ Basis.cut (H : Basis Z ω U B W s) (sub : M.MemberSubset t s) :
    Basis Z ω U B W t :=
  ⟨H.hw,H.base,fun e h => H.top e (sub e h),H.ord.sub sub⟩

theoremₛ Basis.hull (H : Basis Z ω U B W s) (iu : M.MemberSubset i U)
    (pu : M.MemberSubset p U) (qu : M.MemberSubset q U) :
    ∃ X, Hull_d U B s i p q X := hull_exists Z H.base.shut H.top.shut iu pu qu

theoremₛ Critical.iu (H : Critical Z ω U B W s β p b) (ib : M.mem i β) :
    M.MemberSubset i U := sub_comp (H.bl.1.transitive i ib) H.bu

set_predicate Rise_d / rise_m (U B W s p q i t) in M :=
  ⟪∃ X, Hull_d(U,B,s,i,p,q,X) ∧ Reach_d(W,s,X,t)⟫

theoremₛ Basis.rise (H : Basis Z ω U B W s) (iu : M.MemberSubset i U)
    (pu : M.MemberSubset p U) (qu : M.MemberSubset q U) :
    ∃ t, Rise_d U B W s p q i t := by
  obtain ⟨X,h⟩ := H.hull iu pu qu
  obtain ⟨t,m⟩ := reach_ex Z W s X
  exact ⟨t,X,h,m⟩

theoremₛ Rise_d.seg (h : Rise_d U B W s p q i t) (o : Order W s) : Seg_d W s t := by
  obtain ⟨_,_,r⟩ := h
  exact r.seg o

theoremₛ Rise_d.read (Z : M.Models ZF) (h : Rise_d U B W s p q i t)
    (g : Hull_d U B s i p q X) : Reach_d W s X t := by
  obtain ⟨Y,d,r⟩ := h
  obtain rfl := d.unique Z g
  exact r

theoremₛ Rise_d.unique (Z : M.Models ZF) (h : Rise_d U B W s p q i t)
    (g : Rise_d U B W s p q i r) : t = r := by
  obtain ⟨X,d,f⟩ := h
  have e := g.read Z d
  exact Z.1.eq_of_same_members _ _ fun x => (f x).trans (e x).symm

theoremₛ Rise_d.le (h : Rise_d U B W s p q i t) {u}
    (o : Order W s) (g : Rise_d U B W s p u j r)
    (sub : ∀ x, M.mem x i ∨ M.mem x q → M.mem x j ∨ M.mem x u) :
    M.MemberSubset t r := by
  obtain ⟨X,hx,f⟩ := h
  obtain ⟨Y,hy,k⟩ := g
  have step x (a : M.mem x i ∨ M.mem x q) :=
    (sub x a).elim (hy.2.1.1 x) (hy.2.1.2.2.1 x)
  exact f.mono o k (hx.below hy (sub_id _) (fun x xt => step x (Or.inl xt))
    hy.2.1.2.1 (fun x xq => step x (Or.inr xq)))

theoremₛ Rise_d.mono (h : Rise_d U B W s p q i t)
    (o : Order W s) (g : Rise_d U B W s p q j r)
    (ij : M.MemberSubset i j) : M.MemberSubset t r :=
  h.le o g fun x h => h.imp_left (ij x)

theoremₛ Rise_d.full (h : Rise_d U B W s p q i s) {u}
    (H : Basis Z ω U B W s) (ju : M.MemberSubset j U)
    (pu : M.MemberSubset p U) (uu : M.MemberSubset u U)
    (sub : ∀ x, M.mem x i ∨ M.mem x q → M.mem x j ∨ M.mem x u) :
    Rise_d U B W s p u j s := by
  obtain ⟨r,g⟩ := H.rise ju pu uu
  have e := sub_eq Z (g.seg H.ord).1 (h.le H.ord g sub)
  subst r
  exact g

theoremₛ Rise_d.small (Z : M.Models ZF) (h : Rise_d U B W s p q i t) (o : Order W s)
    (n : ¬ Rise_d U B W s p q i s) : Earlier_d W s t :=
  (earlier_or_eq Z (h.seg o)).resolve_right fun eq => n (eq ▸ h)

theoremₛ Rise_d.cut_hull (Z : M.Models ZF) (h : Rise_d U B W s p q i t)
    (g : Hull_d U B s i p q X) (tr : M.MemberSubset t r)
    (rs : M.MemberSubset r s) : Hull_d U B r i p q X :=
  g.restrict Z rs fun e es hit => tr e ((h.read Z g).hit es hit)

/-- When the whole hull of i misses a final interval of the schedule,
its trace on β is bounded by an earlier fixed point. -/
theoremₛ Critical.bound (H : Critical Z ω U B W s β p b) (ib : M.mem i β)
    (g : Hull_d U B s i p p X) (n : ¬ Rise_d U B W s p p i s) :
    ∃ j, M.mem j β ∧ ∀ x, M.mem x β → M.mem x X → M.mem x j := by
  obtain ⟨t,r⟩ := H.toBasis.rise (H.iu ib) H.pu H.pu
  have st := r.small Z H.ord n
  obtain ⟨j,jb,ij,Y,d,sub⟩ := H.prev t st i ib
  have xy := (r.cut_hull Z g (sub_id t) st.1.1).2.2 Y
    ⟨sub_comp ij d.1,d.2⟩
  exact ⟨j,jb,fun x xb xx => sub x xb (xy x xx)⟩

set_predicate Value_d / value_m (U B W s β p q b i x) in M :=
  ⟪∃ t, Rise_d(U,B,W,s,p,q,i,t) ∧ First_d(B,t,β,p,b,x)⟫

theoremₛ Critical.value (H : Critical Z ω U B W s β p b) (ib : M.mem i β)
    (qu : M.MemberSubset q U) (n : ¬ Rise_d U B W s p q i s) :
    ∃ x, Value_d U B W s β p q b i x := by
  obtain ⟨t,r⟩ := H.toBasis.rise (H.iu ib) H.pu qu
  obtain ⟨x,f⟩ := first_ex Z H.bl.1 H.th.1.1 (H.prev t (r.small Z H.ord n))
  exact ⟨x,t,r,f⟩

theoremₛ Value_d.mem (v : Value_d U B W s β p q b i x) : M.mem x β := by
  obtain ⟨_,_,f⟩ := v
  exact f.1

theoremₛ Value_d.mono (H : Critical Z ω U B W s β p b)
    (v : Value_d U B W s β p q b i x) (w : Value_d U B W s β p q b j y)
    (ij : M.MemberSubset i j) : M.MemberSubset x y := by
  obtain ⟨t,u,f⟩ := v
  obtain ⟨r,k,g⟩ := w
  exact f.mono Z H.bl.1 g (u.mono H.ord k ij)

theoremₛ Value_d.unique (H : Critical Z ω U B W s β p b)
    (v : Value_d U B W s β p q b i x) (w : Value_d U B W s β p q b i y) : x = y :=
  sub_eq Z (v.mono H w (sub_id i)) (w.mono H v (sub_id i))

end InfinitaryCombinatorics.Jensen.Fine
