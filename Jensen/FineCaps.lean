import FineContinuity

/-! # Simultaneous increase of the cut and the fixed point

For each steering index i let t be its reach and x the first t-fixed
ordinal above the threshold. Its cap is the t-hull of x and p. We
prove that the cap at a limit is the union of the earlier caps. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

structure Approach (Z : M.Models ZF) (ω U B W s β p q b a : M.Domain) : Prop
    extends Critical Z ω U B W s β p b where
  ab : M.mem a β
  al : M.IsLimitOrdinal a
  qu : M.MemberSubset q U
  small : ∀ i, M.mem i a → ¬ Rise_d U B W s p q i s

set_predicate Cap_d / cap_m (U B W s β p q b i X) in M :=
  ⟪∃ t x, Rise_d(U,B,W,s,p,q,i,t) ∧ First_d(B,t,β,p,b,x) ∧ Hull_d(U,B,t,x,p,p,X)⟫

set_predicate Peak_d / peak_m (U B W s β p q b a c) in M :=
  ⟪∀ z, z ∈ c ↔ ∃ i ∈ a, ∃ x, Value_d(U,B,W,s,β,p,q,b,i,x) ∧ z ∈ x⟫

variable {Z : M.Models ZF}

theoremₛ Approach.ib (H : Approach Z ω U B W s β p q b a) (ia : M.mem i a) :
    M.mem i β := H.bl.1.transitive a H.ab i ia

theoremₛ Approach.atIndex (H : Approach Z ω U B W s β p q b a) (ia : M.mem i a) :
    ∃ x, Value_d U B W s β p q b i x :=
  H.toCritical.value (H.ib ia) H.qu (H.small i ia)

theoremₛ Approach.cap (H : Approach Z ω U B W s β p q b a) (ia : M.mem i a) :
    ∃ X, Cap_d U B W s β p q b i X := by
  obtain ⟨x,t,u,f⟩ := H.atIndex ia
  obtain ⟨X,g⟩ := (H.toBasis.cut (u.seg H.ord).1).hull (H.iu f.1) H.pu H.pu
  exact ⟨X,t,x,u,f,g⟩

theoremₛ Cap_d.mono (H : Critical Z ω U B W s β p b)
    (h : Cap_d U B W s β p q b i X) (g : Cap_d U B W s β p q b j Y)
    (ij : M.MemberSubset i j) : M.MemberSubset X Y := by
  obtain ⟨t,x,u,f,hx⟩ := h
  obtain ⟨r,y,v,k,hy⟩ := g
  have tr := u.mono H.ord v ij
  exact hx.below hy tr (sub_comp (f.mono Z H.bl.1 k tr) hy.2.1.1) hy.2.1.2.1 hy.2.1.2.1

theoremₛ Cap_d.enforces (Z : M.Models ZF)
    (h : Cap_d U B W s β p q b i X) (g : Rise_d U B W s p q i t) :
    Shut_d t X := by
  obtain ⟨r,_,u,_,hx⟩ := h
  obtain rfl := g.unique Z u
  exact hx.2.1.2.2.2.2

theoremₛ Cap_d.exact (H : Critical Z ω U B W s β p b)
    (h : Cap_d U B W s β p q b i X) (v : Value_d U B W s β p q b i x) :
    M.MemberSubset x X ∧ ∀ z, M.mem z β → M.mem z X → M.mem z x := by
  obtain ⟨t,y,u,f,hx⟩ := h
  obtain rfl := v.unique H ⟨t,u,f⟩
  exact ⟨hx.2.1.1,hx.fix_iff.mp f.2.2.1⟩

theoremₛ peak_ex (Z : M.Models ZF) (bo : M.IsOrdinal β) (U B W s p q b a : M.Domain) :
    ∃ c, Peak_d U B W s β p q b a c := by
  obtainₛ c, read := ⟪z ∈ β | ∃ i ∈ a, ∃ x, Value_d(U,B,W,s,β,p,q,b,i,x) ∧ z ∈ x⟫
  refine ⟨c,fun z => ⟨fun h => ((read z).mp h).2,fun h => (read z).mpr ⟨?_,h⟩⟩⟩
  obtain ⟨i,_,x,v,zx⟩ := h
  exact bo.transitive x v.mem z zx

theoremₛ Peak_d.upper (h : Peak_d U B W s β p q b a c)
    (ia : M.mem i a) (v : Value_d U B W s β p q b i x) : M.MemberSubset x c :=
  fun z zx => (h z).mpr ⟨i,ia,x,v,zx⟩

theoremₛ Peak_d.ord (h : Peak_d U B W s β p q b a c) (bo : M.IsOrdinal β) :
    M.MemberSubset c β ∧ M.IsOrdinal c := by
  have sub : M.MemberSubset c β := by
    intro z zc
    obtain ⟨_,_,x,v,zx⟩ := (h z).mp zc
    exact bo.transitive _ v.mem _ zx
  refine ⟨sub,bo.of_transitive_subset sub ?_⟩
  intro z zc w wz
  obtain ⟨i,ia,x,v,zx⟩ := (h z).mp zc
  exact h.upper ia v w ((bo.mem v.mem).transitive _ zx _ wz)

theoremₛ Approach.capture (H : Approach Z ω U B W s β p q b a)
    (peak : Peak_d U B W s β p q b a c) (rise : Rise_d U B W s p q a t)
    (h : Hull_d U B t c p p X) (fin : Finite_d (pairs Z) ω r) (sub : M.MemberSubset r X) :
    ∃ i, M.mem i a ∧ ∃ Y, Cap_d U B W s β p q b i Y ∧ M.MemberSubset r Y := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ D, d := ⟪Y ∈ P | ∃ i ∈ a, Cap_d(U,B,W,s,β,p,q,b,i,Y)⟫
  have get i (ia : M.mem i a) : ∃ Y, M.mem Y D ∧ Cap_d U B W s β p q b i Y := by
    obtain ⟨Y,u,x,k,f,g⟩ := H.cap ia
    exact ⟨Y,(d Y).mpr ⟨(pow Y).mpr g.1,i,ia,u,x,k,f,g⟩,u,x,k,f,g⟩
  obtain ⟨o,oa⟩ := H.al.2.1
  obtain ⟨V,vd,_⟩ := get o oa
  have dir : Directed_d D := by
    refine ⟨⟨V,vd⟩,?_⟩
    intro Y yd L ld
    obtain ⟨_,i,ia,f⟩ := (d Y).mp yd
    obtain ⟨_,j,ja,g⟩ := (d L).mp ld
    rcases H.al.1.compare_eq_l Z.1 ia ja with e|ij|ji
    · subst j
      exact ⟨L,ld,f.mono H.toCritical g (sub_id _),sub_id _⟩
    · exact ⟨L,ld,f.mono H.toCritical g ((H.al.1.mem ja).transitive _ ij),sub_id _⟩
    · exact ⟨Y,yd,sub_id _,g.mono H.toCritical f ((H.al.1.mem ia).transitive _ ji)⟩
  have cov : Covered_d D c := by
    intro z zc
    obtain ⟨i,ia,x,v,zx⟩ := (peak z).mp zc
    obtain ⟨Y,yd,g⟩ := get i ia
    exact ⟨Y,yd,(g.exact H.toCritical v).1 z zx⟩
  have cl Y (yd : M.mem Y D) : M.MemberSubset p Y ∧ Shut_d B Y := by
    obtain ⟨_,_,_,_,_,_,_,f⟩ := (d Y).mp yd
    exact ⟨f.2.1.2.1,f.2.1.2.2.2.1⟩
  have en : Enforced D t := by
    intro e et Y yd
    obtain ⟨i,ia,u,g,eu⟩ := H.toBasis.limit_reach H.al rise et
    obtain ⟨L,ld,f⟩ := get i ia
    obtain ⟨_,j,ja,gY⟩ := (d Y).mp yd
    rcases H.al.1.compare_eq_l Z.1 ia ja with eq|ij|ji
    · subst j
      exact ⟨Y,yd,sub_id _,gY.enforces Z g e eu⟩
    · obtain ⟨P',v',v,F,hn⟩ := gY
      exact ⟨Y,yd,sub_id _,hn.2.1.2.2.2.2 e (g.mono H.ord v
        ((H.al.1.mem ja).transitive _ ij) e eu)⟩
    · exact ⟨L,ld,gY.mono H.toCritical f ((H.al.1.mem ia).transitive _ ji),f.enforces Z g e eu⟩
  have cp : Covered_d D p := fun z zp => ⟨V,vd,(cl V vd).1 z zp⟩
  obtain ⟨Y,yd,ry⟩ := h.capture Z H.hw H.base (H.toBasis.cut (rise.seg H.ord).1).top
    dir cov cp cp (fun _ h => (cl _ h).2) en fin sub
  obtain ⟨_,i,ia,f⟩ := (d Y).mp yd
  exact ⟨i,ia,Y,f,ry⟩

end InfinitaryCombinatorics.Jensen.Fine
