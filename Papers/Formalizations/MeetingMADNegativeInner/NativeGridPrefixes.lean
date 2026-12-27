import Formalizations.MeetingMADNegativeInner.DyadicProperIdeal

/-! Literal finite grid prefixes and their binary-subset coding. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W : M.Domain}

variable (M : Structure.{u}) in
set_predicate GridPrefix_d / gridPrefix_m (W n R) in M :=
  ⟪∀ p, p ∈ R ↔ p ∈ W ∧ ∃ i ∈ n, ∃ a, kpair_sat_l(p,i,a)⟫

include Z in
theorem grid_prefix_exists (W n : M.Domain) : ∃ R, GridPrefix_d M W n R := by
  obtainₛ R,law := ⟪p ∈ W | ∃ i ∈ n, ∃ a, kpair_sat_l(p,i,a)⟫
  exact ⟨R,law⟩

variable (M : Structure.{u}) in
set_predicate GridBinaryCode_d / gridBinaryCode_m (J p C) in M :=
  ⟪∃ i a g B, kpair_sat_l(p,i,a) ∧ entry_sat_l(i,g,J) ∧ entry_sat_l(B,a,g) ∧
    B ⊆ i ∧ ∀ x, x ∈ C ↔ x ∈ B ∨ x = i⟫

/-- Encode the row number as the largest member of the nonempty subset.
The other members decode the row position. This is one actual internal
injection of the entire prefix, including nonstandard finite prefixes. -/
theorem grid_prefix_le_power {n R P : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (grid : DyadicGrid_d pairs w K W) (pre : GridPrefix_d M W n R)
    (pow : M.IsPowerSetOf P n) : M.CardinalLessOrEqual pairs R P := by
  obtain ⟨J,book⟩ := dyadic_power_decode_book Z hw grid
  have coords {p} (hp : M.mem p R) : ∃ i a k, M.mem i n ∧ M.mem a k ∧
      Entry_d M i k K ∧ KPair_d M p i a := by
    obtain ⟨pw,i,hi,a,pa⟩ := (pre p).mp hp
    obtain ⟨j,jw,l,b,jl,bl,pb⟩ := (grid.2.2 p).mp pw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pb
    exact ⟨i,a,l,hi,bl,jl,pa⟩
  have bookAt {i k} (ik : Entry_d M i k K) : ∃ g P', Entry_d M i g J ∧ M.IsPowerSetOf P' i ∧
      M.IsSetBijectionFromTo pairs g P' k ∧ (∀ h, Entry_d M i h J → h = g) := by
    obtain ⟨g,ig,⟨l,P',il,pow',bij⟩,uniq⟩ := book i (grid.1.input_mem_of_pairMember ik)
    have eq := grid.1.1.2 i l k il ik
    subst l
    exact ⟨g,P',ig,pow',bij,uniq⟩
  obtainₛ F,fn,law := ⟪p ∈ R ↦ C ∈ P | gridBinaryCode_sat_l(J,p,C)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨i,a,k,hi,ak,ik,pa⟩ := coords hp
    obtain ⟨g,P',ig,pow',bij,_⟩ := bookAt ik
    obtain ⟨B,BP',Ba⟩ := bij.2 a ak
    obtainₛ C,hC := ⟪x ∈ n | x ∈ B ∨ x = i⟫
    have sub : M.MemberSubset B i := (pow' B).mp BP'
    have hC' : ∀ x, M.mem x C ↔ M.mem x B ∨ M.SameMembers x i := by
      intro x
      exact ⟨fun h => ((hC x).mp h).2.elim Or.inl (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)),fun h => (hC x).mpr ⟨h.elim
        (fun hx => ((hw.isOrdinal kp).mem hn).transitive i hi x (sub x hx))
        (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ hi),h.elim Or.inl (fun eq => Or.inr (Z.1.eq_of_same_members x i eq))⟩⟩
    exact ⟨C,i,a,g,B,pa,ig,Ba,sub,hC'⟩
  case unique =>
    rintro p hp C C' ⟨i,a,g,B,pa,ig,Ba,sub,hC⟩ ⟨j,b,h,D,pb,jh,Db,sub',hC'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pb
    obtain ⟨i',a',k,hi,ak,ik,p'⟩ := coords hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa p'
    obtain ⟨g',P',ig',pow',bij,uniq⟩ := bookAt ik
    have hg := uniq g ig
    have hh := uniq h jh
    subst g
    subst h
    have eq := bij.1.2 B D a Ba Db
    subst D
    exact Z.1.eq_of_same_members C C' (fun x => (hC x).trans (hC' x).symm)
  case bound =>
    rintro p C hp ⟨i,a,g,B,pa,ig,Ba,sub,hC⟩
    obtain ⟨j,b,k,hj,bk,jk,pb⟩ := coords hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pb
    exact (pow C).mpr (fun x hx => ((hC x).mp hx).elim
      (fun h => ((hw.isOrdinal kp).mem hn).transitive i hj x (sub x h))
      (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ hj))
  refine ⟨F,fn,fun p q C pC qC => ?_⟩
  obtain ⟨i,a,g,B,pa,ig,Ba,sub,hC⟩ := ((law p C).mp pC).2
  obtain ⟨j,b,h,D,qb,jh,Db,sub',hC'⟩ := ((law q C).mp qC).2
  obtain ⟨i',a',k,hi,ak,ik,p'⟩ := coords (fn.input_mem_of_pairMember pC)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa p'
  obtain ⟨j',b',l,hj,bl,jl,q'⟩ := coords (fn.input_mem_of_pairMember qC)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qb q'
  have ij : i = j := by
    rcases ((hw.isOrdinal kp).mem hn).compare_eq_l Z.1 hi hj with eq | lt | gt
    · exact eq
    · have jC := (hC' j).mpr (.inr (fun _ => Iff.rfl))
      rcases (hC j).mp jC with jb | eq
      · exact (KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem ((hw.isOrdinal kp).transitive n hn i hi)).transitive j (sub j jb) i lt)).elim
      · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members j i eq) ▸ lt)).elim
    · have iC := (hC i).mpr (.inr (fun _ => Iff.rfl))
      rcases (hC' i).mp iC with ib | eq
      · exact (KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem ((hw.isOrdinal kp).transitive n hn j hj)).transitive i (sub' i ib) j gt)).elim
      · exact (KP.mem_irrefl_d kp j ((Z.1.eq_of_same_members i j eq) ▸ gt)).elim
  subst j
  have kl := grid.1.1.2 i k l ik jl
  subst l
  obtain ⟨g',P',ig',pow',bij,uniq⟩ := bookAt ik
  have eg := uniq g ig
  have eh := uniq h jh
  subst g
  subst h
  have BD : B = D := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xb
      rcases (hC' x).mp ((hC x).mpr (.inl xb)) with xd | eq
      · exact xd
      · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members x i eq) ▸ sub x xb)).elim
    · intro xd
      rcases (hC x).mp ((hC' x).mpr (.inl xd)) with xb | eq
      · exact xb
      · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members x i eq) ▸ sub' x xd)).elim
  subst D
  have ab := bij.1.1.1.2 B a b Ba Db
  subst b
  exact kpair_unique_l M Z.1 pa qb

theorem grid_prefix_finite {n R : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (grid : DyadicGrid_d pairs w K W) (pre : GridPrefix_d M W n R) : Finite_d pairs w R := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  have le := grid_prefix_le_power Z hw hn grid pre pow
  obtain ⟨k,hk,F,hF⟩ := ZF.finite_power_l zf pairs hw
    (show Finite_d pairs w n from ⟨n,hn,CantorMass.refl Z n⟩) pow
  exact ⟨k,hk,CantorMass.trans Z le ⟨F,hF⟩⟩

#print axioms grid_prefix_le_power
#print axioms grid_prefix_finite
end Formalizations.MeetingMADNegativeInner
