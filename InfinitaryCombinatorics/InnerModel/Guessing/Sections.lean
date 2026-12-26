import InfinitaryCombinatorics.InnerModel.Guessing.Selected

/-! # Countable tables from short traces

Given a list member B, an original type τ, and a test t, pull t back
along the injection at each selected point of B. The union of these
pullbacks is countable when the type of B is strictly below τ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tagged / tagged_m (G t b z) in M using I :=
  ⟪∃ g, Formula.satisfies_orderedPairMem_iff(b,g,G) ∧
    ∃ i ∈ t, Formula.satisfies_orderedPairMem_iff(z,i,g)⟫

set_predicate Selected / selected_m (ν L B τ b) in M using I :=
  ⟪∃ s σ r, Formula.satisfies_orderedPairMem_iff(τ,s,L) ∧
    Or_subset_rank_d(B,σ,r) ∧ Chosen(ν,s,r,b)⟫

set_predicate Portion / portion_m (ν G L B τ t z) in M using I :=
  ⟪∃ b ∈ B, Selected(ν,L,B,τ,b) ∧ Tagged(G,t,b,z)⟫

set_predicate Section / section_m (ν G L β T B τ t) in M using I :=
  ⟪∀ z, z ∈ T ↔ z ∈ β ∧ Portion(ν,G,L,B,τ,t,z)⟫

set_predicate TaggedSlice / taggedSlice_m (w G t b U) in M using I :=
  ⟪∃ g, Formula.satisfies_orderedPairMem_iff(b,g,G) ∧ Slice(b,g,w,t,U)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ β G L t s τ σ r B T : M.Domain}

theoremₛ tagged_union (hw : M.IsOmega w) (inj : Injections I χ μ G)
    (count : M.CardinalLessOrEqual I t w) {Y : M.Domain} (sub : M.MemberSubset Y μ)
    (small : M.CardinalLessOrEqual I Y w) :
    ∃ U, M.CardinalLessOrEqual I U w ∧
      ∀ b, M.mem b Y → ∀ z, Tagged I G t b z → M.mem z U := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ taggedSlice_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases G (fun _ => t)),fun _ => w⟩
  have read b D : φ.denote env b D ↔ TaggedSlice I w G t b D :=
    readₛ taggedSlice_sat_l I Z.1 ..
  obtain_dep ⟨P,size,src,all⟩ := choose_range C φ env read (hw.isOrdinal k) small (by
    intro b by'
    obtain_dep ⟨g,bg,gi,_⟩ := inj b (sub b by')
    obtain_dep ⟨D,db,dt,cov⟩ := dj_piece_l Z gi t
    exact ⟨D,g,bg,db,transLE C dt count,cov⟩)
  obtainₛ U, un := ⟪⋃P⟫ via Z
  refine ⟨U,ZFC.infinite_union_l I C hw (omega_le C hw) size un ?_,?_⟩
  · intro D m
    obtain_dep ⟨_,_,_,_,cut⟩ := src D m
    exact cut.2.1
  rintro b by' z ⟨g,bg,i,it,zi⟩
  obtain_dep ⟨D,m,h,bh,cut⟩ := all b by'
  obtain_dep ⟨g',_,_,unique⟩ := inj b (sub b by')
  have same := (unique g bg).trans (unique h bh).symm
  exact (un z).mpr ⟨D,m,cut.2.2 z i (same ▸ zi) it⟩

theoremₛ section_exists (ν G L β B τ t : M.Domain) :
    ∃ T, Section I ν G L β T B τ t := by
  obtainₛ T, cut := ⟪z ∈ β | Portion(ν,G,L,B,τ,t,z)⟫ via Z using I
  exact ⟨T,cut⟩

theoremₛ section_small (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w)
    (inj : Injections I χ μ G) (mo : M.IsOrdinal μ) (bm : M.mem β μ)
    (sub : M.MemberSubset B β) (rank : Or_subset_rank_d I B σ r)
    (short : M.mem σ τ) (seq : M.IsCofinalOrdinalSequence I s ν τ)
    (unique : ∀ s', M.PairMember I τ s' L → s' = s)
    (count : M.CardinalLessOrEqual I t w) (cut : Section I ν G L β T B τ t) :
    M.CardinalLessOrEqual I T w := by
  obtainₛ Y, read := ⟪b ∈ B | Chosen(ν,s,r,b)⟫ via Z using I
  have ym : M.MemberSubset Y μ := fun b h =>
    mo.transitive β bm b (sub b ((read b).mp h).1)
  have small := selected_countable C one rank short seq
    (U := Y) (fun b h => ((read b).mp h).2)
  obtain_dep ⟨U,uw,all⟩ := tagged_union C hw inj count ym small
  refine transLE C (subset_le C ?_) uw
  intro z h
  obtain_dep ⟨_,b,bb,⟨s',σ',r',pair,other,ch⟩,tag⟩ := (cut z).mp h
  have ss := unique s' pair
  have rr := (Jensen.Square.rank_unique Z (mo.mem bm) sub other rank).2
  subst s' r'
  exact all b ((read b).mpr ⟨bb,ch⟩) z tag

end InfinitaryCombinatorics.DoddJensen.Guessing
