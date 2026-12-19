import ScheduleBatch

/-! # A countable grid over the finite supports

Each support has exactly one instruction for each internal natural
number. This implies the sparsity bound by an actual injection in
the ground. An unused index is allowed to have empty output. -/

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ticket_d / ticket_m (ω U e p q n) in M using I :=
  ⟪Rd_triple_d(e,p,q,n) ∧ Finite_d(ω,p) ∧ Incl_d(p,U) ∧ n ∈ ω⟫

set_predicate Key_d / key_m (e p n) in M :=
  ⟪∃ q, Rd_triple_d(e,p,q,n)⟫

set_predicate IndexOf_d / indexOf_m (e n) in M :=
  ⟪∃ p, Key_d(e,p,n)⟫

theoremₛ Key_d.unique (h : Key_d e p n) (g : Key_d e q k) : p = q ∧ n = k := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,t⟩ := g
  have u := pc_triple_inj_l s t
  exact ⟨u.1,u.2.2⟩

theoremₛ tickets_bound (Z : M.Models ZF) (ω U : M.Domain) :
    ∃ A, ∀ e p q n, Ticket_d (pairs Z) ω U e p q n → M.MemberSubset q U → M.mem e A := by
  let I := pairs Z
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ T, t := ⟪P × ω⟫ using I
  obtainₛ A, r := ⟪P × T⟫ using I
  refine ⟨A,?_⟩
  rintro e p q n ⟨⟨u,h,k⟩,_,pu,nw⟩ qu
  exact (r _).mpr ⟨p,(pow _).mpr pu,u,(t _).mpr ⟨q,(pow _).mpr qu,n,nw,h⟩,k⟩

structure Grid (Z : M.Models ZF) (ω U E : M.Domain) : Prop where
  info : ∀ {e}, M.mem e E →
    ∃ p q n, Ticket_d (pairs Z) ω U e p q n ∧ M.MemberSubset q U ∧ Finite_d (pairs Z) ω q
  ex : ∀ {n p}, M.mem n ω → Finite_d (pairs Z) ω p → M.MemberSubset p U →
    ∃ e, M.mem e E ∧ Key_d e p n
  uniq : ∀ {e f p n}, M.mem e E → M.mem f E → Key_d e p n → Key_d f p n → e = f

variable {Z : M.Models ZF}

theoremₛ Grid.stock (h : Grid Z ω U E) : Stock_d (pairs Z) ω U E := by
  intro e m
  obtain ⟨p,q,n,⟨r,g,a,_⟩,b,k⟩ := h.info m
  exact ⟨p,q,⟨n,r⟩,a,b,g,k⟩

theoremₛ Grid.key (h : Grid Z ω U E) (m : M.mem e E) : ∃ p n, Key_d e p n := by
  obtain ⟨p,q,n,r,_⟩ := h.info m
  exact ⟨p,n,q,r.1⟩

theoremₛ Grid.read (h : Grid Z ω U E) (m : M.mem e E) (r : Key_d e p n) :
    Finite_d (pairs Z) ω p ∧ M.MemberSubset p U ∧ M.mem n ω := by
  obtain ⟨_,_,_,t,_⟩ := h.info m
  obtain ⟨rfl,rfl⟩ := r.unique ⟨_,t.1⟩
  exact t.2

theoremₛ Grid.sparse (h : Grid Z ω U E) : Sparse_d (pairs Z) ω E := by
  let I := pairs Z
  intro p A read
  have get {e n} (m : M.mem e A) (k : IndexOf_d e n) : Key_d e p n := by
    obtain ⟨q,l,r⟩ := ((read _).mp m).2
    obtain ⟨s,g⟩ := k
    obtain ⟨rfl,rfl⟩ := g.unique ⟨q,r⟩
    exact g
  obtainₛ F, fn, b := ⟪e ∈ A ↦ n ∈ ω | IndexOf_d(e,n)⟫ using I
  case total =>
    intro e m
    obtain ⟨q,n,r⟩ := ((read _).mp m).2
    exact ⟨n,p,q,r⟩
  case unique =>
    exact fun _ m _ _ a c => ((get m a).unique (get m c)).2
  case bound =>
    exact fun _ _ m k => (h.read ((read _).mp m).1 (get m k)).2.2
  refine ⟨F,fn,?_⟩
  intro e f n a c
  obtain ⟨ea,r⟩ := (b e n).mp a
  obtain ⟨fa,s⟩ := (b f n).mp c
  exact h.uniq ((read _).mp ea).1 ((read _).mp fa).1 (get ea r) (get fa s)

/-- Common construction for the base and the varying schedule. -/
theoremₛ grid_of_answers (Z : M.Models ZF) (ω U E : M.Domain)
    (P : M.Domain → M.Domain → M.Domain → Prop)
    (answers : ∀ e, M.mem e E ↔ ∃ p q n, Ticket_d (pairs Z) ω U e p q n ∧
      ∀ z, M.mem z q ↔ P n p z)
    (small : ∀ n p, M.mem n ω → Finite_d (pairs Z) ω p → M.MemberSubset p U →
      Tiny Z ω (P n p))
    (out : ∀ n p, M.mem n ω → Finite_d (pairs Z) ω p → M.MemberSubset p U →
      ∃ q, M.MemberSubset q U ∧ ∀ z, M.mem z q ↔ P n p z) : Grid Z ω U E := by
  refine ⟨?_,?_,?_⟩
  · intro e ee
    obtain ⟨p,q,n,t,a⟩ := (answers e).mp ee
    obtain ⟨rul,fp,pu,nw⟩ := t
    obtain ⟨r,ru,b⟩ := out n p nw fp pu
    exact ⟨p,q,n,⟨rul,fp,pu,nw⟩,fun z v =>
      ru _ ((b _).mpr ((a z).mp v)),(small n p nw fp pu).finite fun z v => (a z).mp v⟩
  · intro n p nw fp pu
    obtain ⟨q,_,a⟩ := out n p nw fp pu
    obtain ⟨e,h⟩ := triple_ex Z p q n
    exact ⟨e,(answers e).mpr ⟨p,q,n,⟨h,fp,pu,nw⟩,a⟩,q,h⟩
  intro e f p n ee fe u v
  obtain ⟨_,q,_,t,a⟩ := (answers e).mp ee
  obtain ⟨_,r,_,s,b⟩ := (answers f).mp fe
  obtain ⟨rfl,rfl⟩ := u.unique ⟨_,t.1⟩
  obtain ⟨rfl,rfl⟩ := v.unique ⟨_,s.1⟩
  obtain rfl := Z.1.eq_of_same_members q r fun z => (a z).trans (b z).symm
  exact pn_triple_unique_l Z.1 t.1 s.1


end InfinitaryCombinatorics.Jensen.Fine
