import FineChain

/-! # Bounded reaches give countable cofinality

If every proper seed has bounded reach, its hull has bounded trace on
β. Iterate strict upper bounds from the threshold. The union must be
β, since otherwise continuity would give a forbidden fixed point. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

set_predicate Extend_d / extend_m (U B s β p i k) in M :=
  ⟪i ∈ k ∧ ∃ Y, Hull_d(U,B,s,i,p,p,Y) ∧ ∀ z ∈ β, z ∈ Y → z ∈ k⟫

theoremₛ Critical.bounded (H : Critical Z ω U B W s β p b) (zfc : M.Models ZFC)
    (small : ∀ i, M.mem i β → ¬ Rise_d U B W s p p i s) :
    M.IsCofinality (pairs Z) ω β := by
  let I := pairs Z
  obtainₛ R, _rel, edge := ⟪i, k ∈ β | Extend_d(U,B,s,β,p,i,k)⟫ using I
  have next i (ib : M.mem i β) : ∃ k, M.mem k β ∧ Rd_entry_d i k R := by
    obtain ⟨X,g⟩ := H.toBasis.hull (H.iu ib) H.pu H.pu
    obtain ⟨l,lb,sub⟩ := H.bound ib g (small i ib)
    obtain ⟨m,mb,im,lm⟩ := max_ex Z H.bl.1 ib lb
    obtain ⟨k,kb,mk⟩ := H.bl.2.2 m mb
    exact ⟨k,kb,(edge i k).mpr ⟨ib,kb,sub_lt Z (H.bl.1.mem ib) im mk (H.bl.1.mem kb),
      X,g,fun x xb xx => (H.bl.1.mem kb).transitive m mk _ (lm _ (sub x xb xx))⟩⟩
  have mono x y (e : Rd_entry_d x y R) : M.MemberSubset x y := by
    obtain ⟨_,yb,xy,_⟩ := (edge _ _).mp e
    exact (H.bl.1.mem yb).transitive x xy
  obtain ⟨D,bd,db,_,cnt,step⟩ := countable_chain zfc H.hw H.th.1.1 next mono
  obtainₛ c, u := ⟪⋃D⟫
  have into {x} (xd : M.mem x D) : M.MemberSubset x c :=
    fun y yx => (u y).mpr ⟨x,xd,yx⟩
  have mem {x} (xd : M.mem x D) : M.mem x c := by
    obtain ⟨y,yd,e⟩ := step _ xd
    exact into yd _ ((edge _ _).mp e).2.2.1
  have cb : M.MemberSubset c β := by
    intro z zc
    obtain ⟨x,xd,zx⟩ := (u z).mp zc
    exact H.bl.1.transitive _ (db _ xd) _ zx
  have cl : M.IsLimitOrdinal c := by
    refine ⟨H.bl.1.of_transitive_subset cb ?_,⟨b,mem bd⟩,?_⟩
    · intro x xc z zx
      obtain ⟨y,yd,xy⟩ := (u x).mp xc
      exact into yd _ ((H.bl.1.mem (db _ yd)).transitive x xy z zx)
    · intro x xc
      obtain ⟨y,yd,xy⟩ := (u x).mp xc
      exact ⟨y,mem yd,xy⟩
  obtain ⟨X,h⟩ := H.toBasis.hull (sub_comp cb H.bu) H.pu H.pu
  have fix : Fix_d B s β p c := by
    apply h.fix_iff.mpr
    intro x xb xx
    obtain ⟨i,ic,Y,k,xy⟩ := H.toBasis.initial_point cl h xx
    obtain ⟨l,ld,il⟩ := (u i).mp ic
    obtain ⟨m,md,e⟩ := step _ ld
    obtain ⟨lb,_,_,T,f,sub⟩ := (edge _ _).mp e
    exact into md x (sub x xb (k.seed_mono f ((H.bl.1.mem lb).transitive _ il) _ xy))
  have eq := sub_eq Z cb (sub_of_not_lt Z H.bl.1 cl.1
    (fun lt => H.th.1.2 _ lt (into bd) fix))
  subst c
  exact (ZF.cf_omega_countable_l I Z H.hw).mpr ⟨D,⟨H.bl,db,u⟩,cnt⟩

end InfinitaryCombinatorics.Jensen.Fine
