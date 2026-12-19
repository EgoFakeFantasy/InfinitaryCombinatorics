import BaseArchive

/-! # No first loss at the empty cut

The full schedule at an earlier level supplies fixed points for all
finite sets of parameters. At a successor use the coordinates of names
as the parameters. At a limit a bounded part of the hierarchy suffices,
even when the level itself has countable cofinality. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

namespace Archive

variable (a : Archive Z ω T A)
include a

theoremₛ good (h : Level_d A U L B W E) : RegularLevel Z ω U L B W E := by
  obtain ⟨_,⟨_,l⟩,b,w,e⟩ := a.read.mp h
  have o := l.well a.hw
  have d := b.grid a.hw l
  have t := e.grid a.hw o
  exact ⟨⟨a.hw,d.stock,t.stock,t.order a.hw o w⟩,l.tr a.hw,o,d.sparse,t.sparse⟩

theoremₛ unique (h : Level_d A U L B W E) (g : Level_d A U N D R F) :
    L = N ∧ B = D ∧ W = R ∧ E = F :=
  (a.read.mp h).unique a.hw (a.read.mp g)

theoremₛ cmp (h : Level_d A U L B W E) (g : Level_d A V N D R F) :
    U = V ∨ M.mem U V ∨ M.mem V U := by
  obtain ⟨_,l⟩ := (a.read.mp h).2.1
  obtain ⟨_,v⟩ := (a.read.mp g).2.1
  rcases l.compare v a.hw with r|r|r
  · exact .inl r.2.1
  · exact .inr (.inl r.2)
  exact .inr (.inr r.2)

theoremₛ down (h : Level_d A U L B W E) (g : Level_d A V N D R F)
    (uv : M.mem U V) (yv : M.MemberSubset Y V) (cl : Shut_d D Y) (uy : M.mem U Y) :
    Shut_d B Y ∧ Shut_d E Y := by
  obtain ⟨_,⟨_,l⟩,b,_,e⟩ := a.read.mp h
  obtain ⟨_,⟨_,v⟩,d,_⟩ := a.read.mp g
  have c := d.closed a.hw v yv cl
  exact ⟨(c.lower (v.tr a.hw _ uv)).shut b,c.activate a.hw (l.under uv) uy e⟩

theoremₛ fixed (h : Level_d A U L B W E) (bl : M.IsLimitOrdinal β)
    (low : Lower_d (pairs Z) ω A β U)
    (v : Layer_d (pairs Z) ω δ V N) (vu : M.mem V U) (bv : M.MemberSubset β V)
    (fq : Finite_d (pairs Z) ω q) (qv : M.MemberSubset q V) (bb : M.mem b β) :
    ∃ i Y, M.mem i β ∧ M.MemberSubset b i ∧ M.MemberSubset Y V ∧
      Floor_d (pairs Z) ω V Y ∧ Prepared_d V N Y ω ∧ M.MemberSubset i Y ∧
      M.MemberSubset q Y ∧ ∀ x, M.mem x β → M.mem x Y → M.mem x i := by
  obtain ⟨D,R,F,r⟩ := a.earlier h v (.inr vu)
  obtain ⟨i,ib,bi,f⟩ := low.abundant vu r bv fq qv b bb
  obtain ⟨Y,c⟩ := (a.good r).toBasis.hull (sub_comp (bl.1.transitive _ ib) bv) qv qv
  obtain ⟨_,_,d,_,t⟩ := a.read.mp r
  obtain ⟨iy,qy,_,cd,cf⟩ := c.2.1
  exact ⟨i,Y,ib,bi,c.1,d.closed a.hw v c.1 cd,(t.closed a.hw (v.well a.hw) c.1).mp cf,
    iy,qy,c.fix_iff.mp f⟩

/-- No cofinality restriction on β above ω. -/
theoremₛ bottom_above_omega (h : Level_d A U L B W E) (bl : M.IsLimitOrdinal β)
    (wb : M.mem ω β) (bu : M.MemberSubset β U)
    (low : Lower_d (pairs Z) ω A β U) (empty : ∀ e, ¬ M.mem e s) :
    ¬ Break_d (pairs Z) ω U B s β := by
  classical
  have hw := a.hw
  have wo := hw.isOrdinal (ZF.modelsKP Z)
  rintro ⟨p,b,fp,pu,bb,loss⟩
  obtain ⟨_,⟨γ,l⟩,base,_⟩ := a.read.mp h
  have finish {i X} (ib : M.mem i β) (bi : M.MemberSubset b i)
      (c : Floor_d (pairs Z) ω U X) (ix : M.MemberSubset i X) (px : M.MemberSubset p X)
      (fix : ∀ x, M.mem x β → M.mem x X → M.mem x i) : False :=
    loss _ ib bi ⟨X,⟨ix,px,px,c.shut base,fun e m => (empty e m).elim⟩,fix⟩
  rcases l.cases wo with eq|⟨δ,V,N,d,v,_,step,_⟩|⟨wg,lim⟩
  · subst γ
    have u := l.start.1
    have bw : M.MemberSubset β ω := u ▸ bu
    exact KP.mem_irrefl_d (ZF.modelsKP Z) ω (bw _ wb)
  · have bv : M.MemberSubset β V := by
      intro x xb
      obtain ⟨y,yb,xy⟩ := bl.2.2 _ xb
      exact step.children (bu _ yb) x xy
    obtain ⟨q,fq,qv,g⟩ := step.compact Z hw fp pu
    obtain ⟨i,Y,ib,bi,yv,c,f,iy,qy,k⟩ := a.fixed h bl low v (v.mem l hw d) bv fq qv bb
    obtain ⟨X,_,cx,sp,cut⟩ := base_extension hw v step yv c f
    exact finish ib bi cx (sub_comp iy cut.left) (g.sub qy sp)
      (fun z zb zx => k z zb ((cut z).mpr ⟨zx,bv _ zb⟩))
  obtainₛ r, add := ⟪p ∪ {b}⟫
  have ru : M.MemberSubset r U :=
    fun z m => ((add _).mp m).elim (pu z) (fun e => e.symm ▸ bu _ bb)
  obtain ⟨δ,V,N,d,v,rv⟩ := (l.limit wo wg lim).compact hw
    (ZF.finite_insert_l (pairs Z) Z hw fp add) ru
  have pv : M.MemberSubset p V := fun z m => rv _ ((add _).mpr (.inl m))
  by_cases bv : M.MemberSubset β V
  · obtain ⟨i,Y,ib,bi,yv,c,_,iy,py,k⟩ := a.fixed h bl low v (v.mem l hw d) bv fp pv bb
    exact finish ib bi (c.lift hw v yv U) iy py k
  have height := (v.stage hw).2.2.2
  have db := lt_of_not_sub Z v.ord bl.1 (fun s => bv (sub_comp s height.sub))
  have bd := (height b).mpr ⟨rv b ((add b).mpr (.inr rfl)),bl.1.mem bb⟩
  exact finish db (v.ord.transitive _ bd) ((v.floor hw).lift hw v (sub_id _) U)
    height.sub pv (fun z zb zv => (height z).mpr ⟨zv,bl.1.mem zb⟩)

theoremₛ bottom (h : Level_d A U L B W E) (bl : M.IsLimitOrdinal β)
    (unc : ¬ M.IsCofinality (pairs Z) ω β) (bu : M.MemberSubset β U)
    (low : Lower_d (pairs Z) ω A β U) (empty : ∀ e, ¬ M.mem e s) :
    ¬ Break_d (pairs Z) ω U B s β := by
  apply a.bottom_above_omega h bl _ bu low empty
  apply lt_of_not_sub Z (a.hw.isOrdinal (ZF.modelsKP Z)) bl.1
  intro bw
  apply unc
  refine (ZF.cf_omega_countable_l (pairs Z) Z a.hw).mpr
    ⟨β,⟨bl,sub_id _,fun x => ⟨bl.2.2 x,?_⟩⟩,ZF.exists_inclusionInjection Z (pairs Z) bw⟩
  rintro ⟨y,yb,xy⟩
  exact bl.1.transitive _ yb _ xy

end Archive

end InfinitaryCombinatorics.Jensen.Fine
