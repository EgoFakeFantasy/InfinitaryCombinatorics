import FineFinal

/-! # Reading an accumulation point back to its index

The first index whose value reaches the point is a limit and is
itself retained. Continuity identifies its value exactly. The proof
also records strict inequalities for every earlier reach, including
indices discarded from the row. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e z d C : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Value_d.strict (H : Critical Z ω U B W s β p b)
    (ao : M.IsOrdinal a) (ia : M.mem i a) (ja : M.mem j a)
    (v : Value_d U B W s β p q b i x) (w : Value_d U B W s β p q b j y)
    (xy : M.mem x y) : M.mem i j :=
  lt_of_not_sub Z (ao.mem ia) (ao.mem ja) fun ji =>
    KP.mem_irrefl_d (ZF.modelsKP Z) x (w.mono H v ji _ xy)

theoremₛ Approach.initial (H : Approach Z ω U B W s β p q b a)
    (ea : M.mem e a) (el : M.IsLimitOrdinal e) : Approach Z ω U B W s β p q b e :=
  ⟨H.toCritical,H.ib ea,el,H.qu,fun i ie => H.small i (H.al.1.transitive e ea _ ie)⟩

structure Index (U B W s β p q b a d e : M.Domain) : Prop where
  el : M.IsLimitOrdinal e
  keep : Keep_d U B W s β p q b a e
  val : Value_d U B W s β p q b e d
  before : ∀ i, M.mem i e → ∀ x, Value_d U B W s β p q b i x → M.mem x d

theoremₛ Index.less (h : Index U B W s β p q b a d e) : M.mem e d :=
  h.keep.lt h.val

theoremₛ Index.above (h : Index U B W s β p q b a d e) : M.MemberSubset q d :=
  h.keep.above h.val

theoremₛ Index.strict (H : Approach Z ω U B W s β p q b a)
    (h : Index U B W s β p q b a d e) (ie : M.mem i e)
    (g : Rise_d U B W s p q i r) (k : Rise_d U B W s p q e t) :
    Earlier_d W t r := by
  have rt := g.mono H.ord k (h.el.1.transitive _ ie)
  have cut := (g.seg H.ord).between (k.seg H.ord).1 rt
  refine (earlier_or_eq Z cut).resolve_right ?_
  intro eq
  subst r
  obtain ⟨x,u,l,f⟩ := H.atIndex (H.al.1.transitive _ h.keep.1 _ ie)
  obtain ⟨v,w,j⟩ := h.val
  obtain rfl := l.unique Z g
  obtain rfl := w.unique Z k
  have xd := h.before i ie x ⟨_,l,f⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x (j.le Z H.bl.1 f.1 f.2.1 f.2.2.1 _ xd)

theoremₛ Row_d.index (H : Driver Z ω U B W s β p q b a)
    (h : Row_d U B W s β p q b a C) (acc : Acc C β d) :
    ∃ e, Index U B W s β p q b a d e := by
  obtainₛ D, g := ⟪i ∈ a | ∃ x, Value_d(U,B,W,s,β,p,q,b,i,x) ∧ Incl_d(d,x)⟫
  obtain ⟨k,ka,x,v,dx⟩ := (H.peak d).mp acc.1
  obtain ⟨e,ed,min⟩ := H.al.1.least_eq_l Z.1 (fun i hi => ((g i).mp hi).1)
    ⟨k,(g k).mpr ⟨ka,x,v,(H.bl.1.mem v.mem).transitive d dx⟩⟩
  obtain ⟨ea,y,w,dy⟩ := (g e).mp ed
  have eo := H.al.1.mem ea
  have before i (ie : M.mem i e) u (f : Value_d U B W s β p q b i u) : M.mem u d := by
    have ia := H.al.1.transitive e ea i ie
    apply lt_of_not_sub Z (H.bl.1.mem f.mem) (H.bl.1.mem acc.1)
    intro du
    have le := or_sub (H.al.1.mem ia) (min i ((g i).mpr ⟨ia,u,f,du⟩))
    exact KP.mem_irrefl_d (ZF.modelsKP Z) i (le _ ie)
  have next z (zd : M.mem z d) :
      ∃ i, M.mem i e ∧ Keep_d U B W s β p q b a i ∧
        ∃ u, Value_d U B W s β p q b i u ∧ M.mem z u := by
    obtain ⟨u,ud,uc,zu⟩ := acc.2.2 z zd
    obtain ⟨i,m,f⟩ := (h u).mp uc
    exact ⟨i,f.strict H.toCritical H.al.1 m.1 ea w (dy u ud),m,u,f,zu⟩
  obtain ⟨o,od⟩ := acc.2.1
  obtain ⟨l,le,keep,_⟩ := next o od
  have el : M.IsLimitOrdinal e := by
    refine ⟨eo,⟨l,le⟩,?_⟩
    intro j je
    have ja := H.al.1.transitive _ ea _ je
    obtain ⟨u,f⟩ := H.toApproach.atIndex ja
    obtain ⟨i,ie,m,t,k,ut⟩ := next u (before j je u f)
    exact ⟨i,ie,f.strict H.toCritical H.al.1 ja m.1 k ut⟩
  have peak := (H.toApproach.initial ea el).continuous w
  have yd : M.MemberSubset y d := by
    intro z zy
    obtain ⟨i,ie,u,f,zu⟩ := (peak z).mp zy
    exact (H.bl.1.mem acc.1).transitive _ (before i ie u f) _ zu
  obtain rfl := sub_eq Z dy yd
  exact ⟨e,el,keep.later H.toApproach ea (eo.transitive _ le),w,before⟩

theoremₛ Row_d.club (H : Driver Z ω U B W s β p q b a)
    (h : Row_d U B W s β p q b a C) : ClubIn C β := by
  refine ⟨h.sub,fun _ h' => h.unbounded H h',?_⟩
  intro d db ne ub
  obtain ⟨e,f⟩ := h.index H (show Acc C β d from ⟨db,ne,ub⟩)
  exact (h d).mpr ⟨e,f.keep,f.val⟩

end InfinitaryCombinatorics.Jensen.Fine
