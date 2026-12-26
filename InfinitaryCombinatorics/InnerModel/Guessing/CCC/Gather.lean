import InfinitaryCombinatorics.InnerModel.Guessing.Systems

/-! # Assembling the ground sequence

For each i, take the union of all the possible values at (i,n) for
n below ω and add ω itself. This last step guarantees that each
ground entry has exactly the required size.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
universe u v
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Packet / packet_m (K i n A) in M using I :=
  ⟪∃ p, kpair_sat_l(p,i,n) ∧ Formula.satisfies_orderedPairMem_iff(p,A,K)⟫

set_predicate Gathered / gathered_m (w μ K i T) in M using I :=
  ⟪Counted(w,μ,T) ∧ ∀ n ∈ w, ∀ A, Packet(K,i,n,A) → A ⊆ T⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {μ w K P Q : M.Domain}

theoremₛ gather (hw : M.IsOmega w) (wm : M.MemberSubset w μ)
    (product : M.IsCartesianProduct I P μ w) (pow : M.IsPowerSetOf Q μ)
    (fn : M.IsSetFunctionFromTo I K P Q)
    (small : ∀ p A, M.PairMember I p A K → M.CardinalLessOrEqual I A w) :
    ∃ D, Sequence I w μ D ∧ ∀ i T, M.PairMember I i T D → Gathered I w μ K i T := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ gathered_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases μ (fun _ => K)),fun _ => w⟩
  have read i T : φ.denote env i T ↔ Gathered I w μ K i T := readₛ gathered_sat_l I Z.1 ..
  have refl : M.CardinalLessOrEqual I w w := subset_le C (fun _ h => h)
  have total i (im : M.mem i μ) : ∃ T, Gathered I w μ K i T := by
    let ψ : BinarySchema 2 := ⟨closedₛ packet_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
    let ρ : Env M 2 := ⟨Fin.cases K (fun _ => i),fun _ => K⟩
    have sat n A : ψ.denote ρ n A ↔ Packet I K i n A := readₛ packet_sat_l I Z.1 ..
    obtain_dep ⟨H,size,src,all⟩ := choose_range C ψ ρ sat (hw.isOrdinal k) refl (by
      intro n nw
      obtain_dep ⟨p,code⟩ := I.total i n
      obtain_dep ⟨A,_,pa⟩ := fn.2.2 p ((product p).mpr ⟨i,im,n,nw,code⟩)
      exact ⟨A,p,code,pa⟩)
    obtainₛ V, un := ⟪⋃H⟫ via Z
    have vw := ZFC.infinite_union_l I C hw (omega_le C hw) size un (by
      intro A ah
      obtain_dep ⟨_,_,p,_,pa⟩ := src A ah
      exact small p A pa)
    have vm : M.MemberSubset V μ := by
      intro x m
      obtain_dep ⟨A,ah,xa⟩ := (un x).mp m
      obtain_dep ⟨_,_,p,_,pa⟩ := src A ah
      exact (pow A).mp (fn.output_mem_of_pairMember pa) x xa
    obtainₛ T, add := ⟪w ∪ V⟫ via Z
    have tm : M.MemberSubset T μ := fun x h => ((add x).mp h).elim (wm x) (vm x)
    have wt : M.MemberSubset w T := fun x h => (add x).mpr (.inl h)
    have tw := ZF.infinite_union_two_l I Z hw (omega_le C hw) refl vw add
    refine ⟨T,⟨tm,ZF.equinumerous_of_cardinalLessOrEqual Z I tw (subset_le C wt)⟩,?_⟩
    rintro n nw A ⟨p,code,pa⟩
    obtain_dep ⟨B,bh,q,key,qb⟩ := all n nw
    have eq := fn.1.2 p A B pa ((I.unique key code) ▸ qb)
    exact fun x h => (add x).mpr (.inr ((un x).mpr ⟨B,bh,eq ▸ h⟩))
  obtain_dep ⟨R,D,dn,pick⟩ := choose_graph C φ env read total
  exact ⟨D,⟨⟨R,dn⟩,fun i T it => (pick i T it).1⟩,pick⟩

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
