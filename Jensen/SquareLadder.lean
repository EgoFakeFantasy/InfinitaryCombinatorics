import SquareStatement
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # Rows of countable cofinality

An increasing enumeration of length ω has no proper accumulation point.
We argue about internal ranks, so even in a nonstandard ground there is
no need to iterate through the externally standard natural numbers. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω δ β A C f τ r : M.Domain}

/-- The inverse of the enumeration is the canonical rank on its range. -/
theoremₛ range_rank (Z : M.Models ZF) (cf : M.IsCofinalOrdinalSequence (pairs Z) f δ β)
    (ran : M.IsRangeOf (pairs Z) C f) :
    ∃ r, Or_subset_rank_d (pairs Z) C δ r := by
  let I := pairs Z
  have ff := cf.isSetFunctionFromTo
  have inc := cf.isIncreasing
  have do' := inc.1.1.1
  have bij : M.IsSetBijectionFromTo I f δ C := by
    refine ⟨⟨⟨ff.1,ff.2.1,?_⟩,(cf.isSetInjectionFromTo Z I).2⟩,?_⟩
    · intro i h
      obtain ⟨y,_,iy⟩ := ff.2.2 i h
      exact ⟨y,(ran y).mpr ⟨i,iy⟩,iy⟩
    · intro y h
      obtain ⟨i,iy⟩ := (ran y).mp h
      exact ⟨i,ff.input_mem_of_pairMember iy,iy⟩
  obtain ⟨r,rb,rev⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  refine ⟨r,do',rb,?_⟩
  intro a i ai j
  have ia := (rev a i).mp ai
  have id' := ff.input_mem_of_pairMember ia
  constructor
  · intro ji
    have jd := do'.transitive i id' j ji
    obtain ⟨x,xc,jx⟩ := bij.1.1.2.2 j jd
    exact ⟨x,xc,inc.2 j jd i id' ji x a jx ia,(rev x j).mpr jx⟩
  · rintro ⟨x,_,xa,xj⟩
    have jx := (rev x j).mp xj
    have jd := ff.input_mem_of_pairMember jx
    rcases do'.compare_eq_l Z.1 jd id' with e|l|l
    · subst j
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (ff.1.2 i x a jx ia ▸ xa)).elim
    · exact l
    · have ax := inc.2 i id' j jd l a x ia jx
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) a
        ((cf.isLimitOrdinal.1.mem (ff.output_mem_of_pairMember ia)).transitive x xa a ax)).elim

/-- An accumulation point need not be in the row. The first index
strictly past the cut bounds all earlier ranks by an internal integer. -/
theoremₛ discrete (Z : M.Models ZF) (hw : M.IsOmega ω) (bo : M.IsOrdinal β)
    (sub : M.MemberSubset C β) (unb : CofinalIn C β) (short : Short ω C) :
    ∀ a, ¬ Acc C β a := by
  let K := ZF.modelsKP Z
  obtain ⟨τ,r,le,rank⟩ := (short_iff_rank Z (hw.isOrdinal K) bo sub).mp short
  have ff := rank.2.1.1.1
  rintro a ⟨ab,⟨v,va⟩,cof⟩
  obtain ⟨b,_,bc,ab'⟩ := unb a ab
  obtain ⟨j,jt,bj⟩ := ff.2.2 b bc
  obtainₛ D, cut := ⟪i ∈ j | ∃ x ∈ a, rd_entry0_sat_l(x,i,r)⟫
  have inside {x i} (xa : M.mem x a) (xi : Rd_entry_d x i r) : M.mem i D :=
    (cut i).mpr ⟨(rank.2.2 b j bj i).mpr
      ⟨x,ff.input_mem_of_pairMember xi,(bo.mem (sub b bc)).transitive a ab' x xa,xi⟩,x,xa,xi⟩
  have ord := (rank.1.mem jt).of_transitive_subset (fun i hi => ((cut i).mp hi).1)
    (fun i hi k ki => by
      obtain ⟨_,x,xa,xi⟩ := (cut i).mp hi
      obtain ⟨y,_,yx,yk⟩ := (rank.2.2 x i xi k).mp ki
      exact inside ((bo.mem ab).transitive x xa y yx) yk)
  have lim : M.IsLimitOrdinal D := by
    refine ⟨ord,?_,?_⟩
    · obtain ⟨x,xa,xc,_⟩ := cof v va
      obtain ⟨i,_,xi⟩ := ff.2.2 x xc
      exact ⟨i,inside xa xi⟩
    · intro i hi
      obtain ⟨_,x,xa,xi⟩ := (cut i).mp hi
      obtain ⟨y,ya,yc,xy⟩ := cof x xa
      obtain ⟨k,_,yk⟩ := ff.2.2 y yc
      exact ⟨k,inside ya yk,(rank.2.2 y k yk i).mpr ⟨x,ff.input_mem_of_pairMember xi,xy,xi⟩⟩
  exact KP.mem_irrefl_d K j ((cut j).mp (hw.subset_limitOrdinal K lim j (le j jt))).1

theoremₛ ladder (Z : M.Models ZF) (hw : M.IsOmega ω) (co : M.IsCofinalSubset A β)
    (small : M.CardinalLessOrEqual (pairs Z) A ω) :
    ∃ C, M.MemberSubset C A ∧ ClubIn C β ∧ Short ω C ∧ ∀ a, ¬ Acc C β a := by
  let I := pairs Z
  obtain ⟨f,fn,cf⟩ := ZF.cc_strict_cofinal_l I Z hw co small
  obtainₛ C, ran := ⟪ranₛ(f)⟫ using I via fn
  obtain ⟨r,rank⟩ := range_rank Z cf ran
  have sub := cf.range_isCofinalSubset Z.1 ran
  have unb : CofinalIn C β := fun x xb =>
    ((sub.2.2 x).mp xb).imp fun y h => ⟨sub.2.1 y h.1,h⟩
  have short := short_of_rank Z (fun _ h => h) rank
  have no := discrete Z hw co.1.1 sub.2.1 unb short
  refine ⟨C,?_,⟨sub.2.1,unb,fun a h ne ub => (no a ⟨h,ne,ub⟩).elim⟩,short,no⟩
  exact fun x hx => ((ran x).mp hx).elim fun _ h => fn.output_mem_of_pairMember h

end InfinitaryCombinatorics.Jensen.Square
