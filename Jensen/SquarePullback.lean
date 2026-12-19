import SquareCompletion

/-! # Pulling clubs back through the rank of a club

The rank is oriented from points to indices. This lets us compare the
ranks on a row and its initial segment directly with the upstream
restriction theorem, without choosing any enumerations. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {κ b B C D τ r a i : M.Domain}

set_predicate Pull_d / pull_m (B r C D) in M :=
  ⟪∀ x, x ∈ D ↔ x ∈ B ∧ ∃ i ∈ C, rd_entry0_sat_l(x,i,r)⟫

theoremₛ pull_exists (Z : M.Models ZF) (B r C : M.Domain) : ∃ D, Pull_d B r C D := by
  obtainₛ D, cut := ⟪x ∈ B | ∃ i ∈ C, rd_entry0_sat_l(x,i,r)⟫
  exact ⟨D,cut⟩

theoremₛ pull_mark (Z : M.Models ZF) (rank : Or_subset_rank_d (pairs Z) B τ r)
    (pull : Pull_d B r C D) (ai : Rd_entry_d a i r) :
    M.mem a D ↔ M.mem i C := by
  have f := rank.2.1.1.1
  refine (pull a).trans ⟨?_,fun h => ⟨f.input_mem_of_pairMember ai,i,h,ai⟩⟩
  rintro ⟨_,j,jc,aj⟩
  exact f.1.2 a j i aj ai ▸ jc

theoremₛ rank_lt_iff (Z : M.Models ZF) (rank : Or_subset_rank_d (pairs Z) B τ r)
    {x j} (ai : Rd_entry_d a i r) (xj : Rd_entry_d x j r) :
    M.mem x a ↔ M.mem j i := by
  refine ⟨fun xa => (rank.2.2 a i ai j).mpr
    ⟨x,rank.2.1.1.1.input_mem_of_pairMember xj,xa,xj⟩,?_⟩
  intro ji
  obtain ⟨y,_,ya,yj⟩ := (rank.2.2 a i ai j).mp ji
  exact rank.2.1.1.2 y x j yj xj ▸ ya

theoremₛ rank_limit (Z : M.Models ZF) (bl : M.IsLimitOrdinal b)
    (club : ClubIn B b) (rank : Or_subset_rank_d (pairs Z) B τ r) :
    M.IsLimitOrdinal τ := by
  have ff := rank.2.1.1.1
  refine ⟨rank.1,?_,?_⟩
  · obtain ⟨x,xb⟩ := bl.2.1
    obtain ⟨y,_,yb,_⟩ := club.2.1 x xb
    exact (ff.2.2 y yb).imp fun _ h => h.1
  · intro i it
    obtain ⟨x,hx,xi⟩ := rank.2.1.2 i it
    obtain ⟨y,_,hy,xy⟩ := club.2.1 x (club.1 x hx)
    obtain ⟨j,jt,yj⟩ := ff.2.2 y hy
    exact ⟨j,jt,(rank_lt_iff Z rank yj xi).mp xy⟩

theoremₛ pull_acc (Z : M.Models ZF) (club : ClubIn B b)
    (rank : Or_subset_rank_d (pairs Z) B τ r) (pull : Pull_d B r C D)
    (acc : Acc D b a) : Acc B b a ∧ ∃ i, Rd_entry_d a i r ∧ Acc C τ i := by
  obtain ⟨ab,ne,ub⟩ := acc
  have ff := rank.2.1.1.1
  have cf : CofinalIn B a := fun x xa => (ub x xa).imp fun y h =>
    ⟨h.1,((pull y).mp h.2.1).1,h.2.2⟩
  obtain ⟨i,it,ai⟩ := ff.2.2 a (club.2.2 a ab ne cf)
  refine ⟨⟨ab,ne,cf⟩,i,ai,it,?_,?_⟩
  · obtain ⟨x,xa⟩ := ne
    obtain ⟨y,ya,hy,_⟩ := cf x xa
    obtain ⟨j,_,yj⟩ := ff.2.2 y hy
    exact ⟨j,(rank_lt_iff Z rank ai yj).mp ya⟩
  · intro j ji
    obtain ⟨x,_,xa,xj⟩ := (rank.2.2 a i ai j).mp ji
    obtain ⟨y,ya,yd,xy⟩ := ub x xa
    obtain ⟨_,k,kc,yk⟩ := (pull y).mp yd
    exact ⟨k,(rank_lt_iff Z rank ai yk).mp ya,kc,(rank_lt_iff Z rank yk xj).mp xy⟩

theoremₛ pull_club (Z : M.Models ZF) (bo : M.IsOrdinal b)
    (club : ClubIn B b) (rank : Or_subset_rank_d (pairs Z) B τ r)
    (pull : Pull_d B r C D) (cc : ClubIn C τ) : ClubIn D b := by
  refine ⟨fun x xd => club.1 x ((pull x).mp xd).1,?_,?_⟩
  · intro x xb
    obtain ⟨y,_,hy,xy⟩ := club.2.1 x xb
    obtain ⟨i,it,yi⟩ := rank.2.1.1.1.2.2 y hy
    obtain ⟨j,jt,jc,ij⟩ := cc.2.1 i it
    obtain ⟨a,ha,aj⟩ := rank.2.1.2 j jt
    exact ⟨a,club.1 a ha,(pull a).mpr ⟨ha,j,jc,aj⟩,
      (bo.mem (club.1 a ha)).transitive y ((rank_lt_iff Z rank aj yi).mpr ij) x xy⟩
  · intro a ab ne cf
    obtain ⟨_,i,ai,it,n,c⟩ := pull_acc Z club rank pull (show Acc D b a from ⟨ab,ne,cf⟩)
    exact (pull_mark Z rank pull ai).mpr (cc.2.2 i it n c)

theoremₛ pull_short (Z : M.Models ZF) (rank : Or_subset_rank_d (pairs Z) B τ r)
    (pull : Pull_d B r C D) (short : Short κ C) : Short κ D := by
  let K := ZF.modelsKP Z
  obtain ⟨s,rs,cut⟩ := ZF.exists_restriction Z (pairs Z) r D
  have sf : M.IsSetFunctionFromTo (pairs Z) s D C := by
    have get x (xd : M.mem x D) : ∃ i, M.mem i C ∧ Rd_entry_d x i s := by
      obtain ⟨_,i,ic,xi⟩ := (pull x).mp xd
      exact ⟨i,ic,(cut x i).mpr ⟨xd,xi⟩⟩
    refine ⟨⟨rs,fun x i j xi xj => rank.2.1.1.1.1.2 x i j ((cut x i).mp xi).2
      ((cut x j).mp xj).2⟩,fun x => ?_,get⟩
    exact ⟨fun xd => (get x xd).imp fun _ h => h.2,fun ⟨i,xi⟩ => ((cut x i).mp xi).1⟩
  obtain ⟨f,ff,inc⟩ := short
  obtain ⟨g,gf,eq⟩ := ZF.exists_compositionFunction Z (pairs Z) sf (fn0_function_l K ff)
  refine ⟨g,fn0_of_function_l K gf,?_⟩
  intro x y i j xy xi yj
  obtain ⟨_,k,xk,ki⟩ := (eq x i).mp xi
  obtain ⟨_,l,yl,lj⟩ := (eq y j).mp yj
  exact inc k l i j ((rank_lt_iff Z rank ((cut y l).mp yl).2 ((cut x k).mp xk).2).mp xy) ki lj

end InfinitaryCombinatorics.Jensen.Square
