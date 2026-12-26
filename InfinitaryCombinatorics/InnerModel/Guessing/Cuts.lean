import InfinitaryCombinatorics.InnerModel.Guessing.Accumulation

/-! # Trimming a hit to an interval without a greatest element

Take the first ω points of the intersection. Its supremum can serve as
the right endpoint. Any one of those ω points can serve as the left
endpoint of an *open* interval, even when the original test starts at a
specified boundary. All selections are internal to the given model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Endpoint / endpoint_m (a j) in M :=
  ⟪a ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(a,j)⟫

set_predicate RawCut / rawCut_m (T a b U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ T ∧ a ∈ x ∧ x ∈ b⟫

set_predicate LocalCut / localCut_m (j T U) in M :=
  ⟪∃ a ∈ j, ∃ b, Endpoint(b,j) ∧ RawCut(T,a,b,U)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w j X T V : M.Domain}

include C in
theoremₛ closed_segment (j : M.Domain) :
    ∃ J, ∀ x, M.mem x J ↔ Endpoint x j := by
  obtainₛ J, s := ⟪succₛ(j)⟫ via Z
  refine ⟨J,fun x => (s x).trans (or_congr Iff.rfl ?_)⟩
  exact ⟨Z.1.eq_of_same_members _ _,fun h => h ▸ fun _ => Iff.rfl⟩

theoremₛ first_omega (hw : M.IsOmega w) (jo : M.IsOrdinal j)
    (sub : M.MemberSubset X j) (le : M.CardinalLessOrEqual I w X) :
    ∃ V, M.MemberSubset V X ∧ OfType I V w := by
  obtain_dep ⟨τ,r,rank⟩ := or_subset_rank_l I Z jo sub
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) rank.1 with e | wt | tw
  · subst τ
    exact ⟨X,fun _ h => h,r,rank⟩
  · obtain_dep ⟨a,ax,ar⟩ := rank.2.1.2 w wt
    obtainₛ V, cut := ⟪x ∈ X | x ∈ a⟫ via Z
    have va : M.MemberSubset V a := fun x h => ((cut x).mp h).2
    have ao := jo.mem (sub a ax)
    obtain_dep ⟨σ,s,small⟩ := or_subset_rank_l I Z ao va
    have eq := Jensen.Square.rank_trace Z ao rank small cut ar
    exact ⟨V,fun x h => ((cut x).mp h).1,s,eq ▸ small⟩
  exact (ZF.cardinal_not_le_member_l I Z (ZF.omega_cardinal_l I Z hw) tw
    (transLE C le ⟨r,rank.2.1.1⟩)).elim

theoremₛ no_last_of_type {κ : M.Domain} (lim : M.IsLimitOrdinal κ) (ty : OfType I V κ) :
    (∃ x, M.mem x V) ∧ NoLast V := by
  obtain_dep ⟨r,rank⟩ := ty
  have fn := rank.2.1.1.1
  constructor
  · obtain_dep ⟨i,ik⟩ := lim.2.1
    exact (rank.2.1.2 i ik).imp fun _ h => h.1
  intro x h
  obtain_dep ⟨i,ik,xi⟩ := fn.2.2 x h
  obtain_dep ⟨j,jk,ij⟩ := lim.2.2 i ik
  obtain_dep ⟨y,yv,yj⟩ := rank.2.1.2 j jk
  exact ⟨y,yv,(Jensen.Square.rank_lt_iff Z rank yj xi).mpr ij⟩

theoremₛ infinite_of_no_last (hw : M.IsOmega w) (jo : M.IsOrdinal j)
    (sub : M.MemberSubset V j) (ne : ∃ x, M.mem x V) (nl : NoLast V) :
    M.CardinalLessOrEqual I w V := by
  obtain_dep ⟨τ,r,rank⟩ := or_subset_rank_l I Z jo sub
  have fn := rank.2.1.1.1
  have lim : M.IsLimitOrdinal τ := by
    refine ⟨rank.1,?_,?_⟩
    · obtain_dep ⟨x,xv⟩ := ne
      exact (fn.2.2 x xv).imp fun _ h => h.1
    intro i it
    obtain_dep ⟨x,xv,xi⟩ := rank.2.1.2 i it
    obtain_dep ⟨y,yv,xy⟩ := nl x xv
    obtain_dep ⟨l,lt',yl⟩ := fn.2.2 y yv
    exact ⟨l,lt',(Jensen.Square.rank_lt_iff Z rank yl xi).mp xy⟩
  have eq : M.Equinumerous I V τ := ⟨r,rank.2.1⟩
  exact transLE C (subset_le C (hw.subset_limitOrdinal k lim)) (equi_le C (eq.symm Z I))

theoremₛ trim_hit (hw : M.IsOmega w) (jo : M.IsOrdinal j) (sub : M.MemberSubset T j)
    (count : M.CardinalLessOrEqual I T w) (hit : Hit I w T X) :
    ∃ U, LocalCut j T U ∧ Table I w j U ∧ Hit I w U X ∧
      ∃ a, M.mem a X ∧ ∀ x, M.mem x U → M.mem a x := by
  obtain_dep ⟨S,cap,eq⟩ := hit
  have sj : M.MemberSubset S j := fun x h => sub x ((cap x).mp h).1
  obtain_dep ⟨V,vs,ty⟩ := first_omega C hw jo sj (equi_le C (eq.symm Z I))
  have vj : M.MemberSubset V j := fun x h => sj x (vs x h)
  obtain_dep ⟨⟨a,av⟩,nl⟩ := no_last_of_type C (hw.isLimitOrdinal k) ty
  obtainₛ b, un := ⟪⋃V⟫ via Z
  have vb : M.MemberSubset V b := fun x h => (un x).mpr (nl x h)
  have bo := Structure.IsOrdinal.of_union k un (fun x h => jo.mem (vj x h))
  have bj : Endpoint b j := by
    rcases KP.ordinal_trichotomy_l k bo jo with e | h | h
    · exact Or.inr e
    · exact Or.inl h
    obtain_dep ⟨x,xv,jx⟩ := (un j).mp h
    exact (KP.mem_irrefl_d k j (jo.transitive x (vj x xv) j jx)).elim
  obtainₛ U, cut := ⟪x ∈ T | a ∈ x ∧ x ∈ b⟫ via Z
  have ut : M.MemberSubset U T := fun x h => ((cut x).mp h).1
  have uj : M.MemberSubset U j := fun x h => sub x (ut x h)
  have small := transLE C (subset_le C ut) count
  obtainₛ D, tail' := ⟪x ∈ V | a ∈ x⟫ via Z
  have du : M.MemberSubset D U := by
    intro x h
    obtain ⟨xv,ax⟩ := (tail' x).mp h
    exact (cut x).mpr ⟨((cap x).mp (vs x xv)).1,ax,vb x xv⟩
  have dx : M.MemberSubset D X := fun x h => ((cap x).mp (vs x ((tail' x).mp h).1)).2
  have above x (ax : M.mem a x) (xb : M.mem x b) : ∃ y, M.mem y D ∧ M.mem x y := by
    obtain_dep ⟨y,yv,xy⟩ := (un x).mp xb
    exact ⟨y,(tail' y).mpr ⟨yv,(jo.mem (vj y yv)).transitive x xy a ax⟩,xy⟩
  have large : M.CardinalLessOrEqual I w D := by
    refine infinite_of_no_last C hw jo (fun x h => uj x (du x h)) ?_ ?_
    · obtain_dep ⟨y,yv,ay⟩ := nl a av
      exact ⟨y,(tail' y).mpr ⟨yv,ay⟩⟩
    intro x h
    obtain ⟨_,ax,xb⟩ := (cut x).mp (du x h)
    exact above x ax xb
  refine ⟨U,⟨a,vj a av,b,bj,cut⟩,⟨uj,ZF.equinumerous_of_cardinalLessOrEqual Z I small
    (transLE C large (subset_le C du)),?_⟩,hit_of_piece C small dx du large,
    a,((cap a).mp (vs a av)).2,fun x h => ((cut x).mp h).2.1⟩
  intro x h
  obtain ⟨_,ax,xb⟩ := (cut x).mp h
  obtain_dep ⟨y,yd,xy⟩ := above x ax xb
  exact ⟨y,du y yd,xy⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
