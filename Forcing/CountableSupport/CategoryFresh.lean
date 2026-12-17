import CategoryProposals
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! Greedy selection by internal dependent choice on the full previous sequence. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
section
variable (M : Structure.{u})
set_predicate Available_d / available_m (w E n z s t) in M :=
  ⟪t ∈ w ∧ n ∈ t ∧ unused_sat_l(s,t) ∧ ∃ b ∈ w, proposal_sat_l(E,z,t,b)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Pick_d / pick_m (w E q s t) in M using I :=
  ⟪t ∈ w ∧ unused_sat_l(s,t) ∧
    ∀ n z, Formula.satisfies_isSequenceOfLength_iff(s,n) → entry_sat_l(n,z,q) →
      (∃ j, available_sat_l(w,E,n,z,s,j)) → available_sat_l(w,E,n,z,s,t)⟫

/-- Choose one unused coordinate per prediction. Choices outside
well-formed offers need only be fresh. Each successful offer gets its
own coordinate, even if their finite domains overlap. -/
theoremₛ pick_coordinates (hw : M.IsOmega w) (fq : M.IsSetFunctionFromTo pairs q w w)
    (E : M.Domain) :
    ∃ r, M.IsSetInjectionFromTo pairs r w w ∧
      ∀ n t z, Entry_d M n t r → Entry_d M n z q →
        ∀ A d, Offer_d pairs w E A d n z → M.mem n t ∧ ∃ b, M.mem b w ∧ Proposal_d M E z t b := by
  let ρ := (((Definable.nilEnv w).push w).push E).push q
  let φ : BinarySchema 3 := {
    code := closedₛ pick_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s t : φ.denote ρ s t ↔ Pick_d pairs w E q s t :=
    readₛ pick_sat_l pairs Z.1 ((ρ.push s).push t)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have funOf {n s} (run : M.IsRecursiveSequence pairs (φ.denote ρ) s n) :
      M.IsSetFunctionFromTo pairs s n w := by
    refine ⟨run.1.2.1,run.1.2.2,?_⟩
    intro i hi
    obtain_dep ⟨t,it⟩ := (run.1.2.2 i).mp hi
    obtain_dep ⟨u,_,ok⟩ := run.2 i hi t it
    exact ⟨t,((rel u t).mp ok).1,it⟩
  have step n s (hn : M.mem n w) (run : M.IsRecursiveSequence pairs (φ.denote ρ) s n) :
      ∃ t, φ.denote ρ s t := by
    obtain_dep ⟨z,nz⟩ := (fq.2.1 n).mp hn
    have same i y (len : M.IsSequenceOfLength pairs s i) (iy : Entry_d M i y q) :
        i = n ∧ y = z := by
      have eq := Z.1.eq_of_same_members i n (fun j => (len.2.2 j).trans (run.1.2.2 j).symm)
      exact ⟨eq,fq.1.2 n y z (eq ▸ iy) nz⟩
    by_cases ok : ∃ j, Available_d M w E n z s j
    · obtain_dep ⟨t,good⟩ := ok
      refine ⟨t,(rel s t).mpr ⟨good.1,good.2.2.1,?_⟩⟩
      intro i y len iy _
      obtain ⟨rfl,rfl⟩ := same i y len iy
      exact good
    obtain_dep ⟨_,_,free⟩ := reservoir Z hw (Stem.infinite_omega hw) hn
    obtain_dep ⟨t,_,ht,_,unused⟩ := free s (funOf run)
    refine ⟨t,(rel s t).mpr ⟨ht,unused,?_⟩⟩
    intro i y len iy ex
    obtain ⟨rfl,rfl⟩ := same i y len iy
    exact (ok ex).elim
  have ord := hw.isOrdinal kp
  obtain_dep ⟨r,run⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw ord φ ρ step
  have fn := funOf run
  have fresh {i j t} (ij : M.mem i j) (it : Entry_d M i t r) (jt : Entry_d M j t r) : False := by
    obtain_dep ⟨s,cut,ok⟩ := run.2 j (fn.input_mem_of_pairMember jt) t jt
    exact ((rel s t).mp ok).2.1 i ((cut.2 i t).mpr ⟨ij,it⟩)
  refine ⟨r,⟨fn,?_⟩,?_⟩
  · intro i j t it jt
    rcases ord.compare_eq_l Z.1 (fn.input_mem_of_pairMember it)
      (fn.input_mem_of_pairMember jt) with eq | lt | gt
    · exact eq
    · exact (fresh lt it jt).elim
    exact (fresh gt jt it).elim
  intro n t z nt nz A d offer
  have hn := fn.input_mem_of_pairMember nt
  obtain_dep ⟨s,cut,ok⟩ := run.2 n hn t nt
  have fs := cut.isSetFunctionFromTo fn (ord.transitive.memberSubset hn)
  have good := ((rel s t).mp ok).2.2 n z (run.1.restriction hn cut) nz (by
    obtain_dep ⟨j,hj,nj,unused,some⟩ := offer.1 s fs
    exact ⟨j,hj,nj,unused,some⟩)
  exact ⟨good.2.1,good.2.2.2⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
