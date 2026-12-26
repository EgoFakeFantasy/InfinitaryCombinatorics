import InfinitaryCombinatorics.InnerModel.Guessing.Enumeration

/-! # Countable requests in a W-witness

The image of an infinite set of test points under the map choosing
higher points can be finite. Enlarge it inside the cofinal set before
invoking W, whose quantifier is only over countably infinite requests.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ ν χ G H γ X D A R : M.Domain}

theoremₛ cover_small (hw : M.IsOmega w) (go : M.IsOrdinal γ)
    (cov : PriorCover I w D γ A) (sub : M.MemberSubset R A)
    (small : M.CardinalLessOrEqual I R w) :
    ∃ i, M.mem i γ ∧ ∃ T, M.PairMember I i T D ∧ M.MemberSubset T γ ∧ M.MemberSubset R T := by
  have inf : M.CardinalLessOrEqual I w A := by
    refine infinite_of_no_last C hw go cov.1 (cov.2.1.1.imp fun _ h => h.2) ?_
    intro x h
    obtain_dep ⟨y,_,xy,ya⟩ := cov.2.1.2 x (cov.1 x h)
    exact ⟨y,ya,xy⟩
  obtain_dep ⟨B,ba,eq⟩ := exact_piece C inf
  obtainₛ U, un := ⟪B ∪ R⟫ via Z
  have ua : M.MemberSubset U A := fun x h => ((un x).mp h).elim (ba x) (sub x)
  have bu : M.MemberSubset B U := fun x h => (un x).mpr (.inl h)
  have uw := ZF.infinite_union_two_l I Z hw (omega_le C hw) (equi_le C eq) small un
  have eu := ZF.equinumerous_of_cardinalLessOrEqual Z I uw
    (transLE C (equi_le C (eq.symm Z I)) (subset_le C bu))
  obtain_dep ⟨i,ig,T,it,tg,ut⟩ := cov.2.2 U ⟨ua,eu⟩
  exact ⟨i,ig,T,it,tg,fun x h => ut x ((un x).mpr (.inr h))⟩

theoremₛ request (hw : M.IsOmega w) (mo : M.IsOrdinal μ) (gm : M.mem γ μ)
    (inj : Injections I χ μ G) (tests : FunctionTests I w ν χ H)
    (cov : PriorCover I w D γ A) (test : Test I ν γ X) :
    ∃ i, M.mem i γ ∧ ∃ T, M.PairMember I i T D ∧ ∃ t, M.mem t H ∧
      ∃ Y, M.MemberSubset Y X ∧ M.Equinumerous I Y w ∧
        ∀ z, M.mem z Y → ∃ b, M.mem b T ∧ Tagged I G t b z := by
  let φ : BinarySchema 1 := ⟨closedₛ later_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have read z b : φ.denote env z b ↔ Later A z b := readₛ later_sat_l ..
  obtain_dep ⟨_,U,fn,pick⟩ := choose_graph C φ env read (X := X) (by
    intro z m
    obtain_dep ⟨b,_,zb,ba⟩ := cov.2.1.2 z (test.1 z m)
    exact ⟨b,ba,zb⟩)
  obtain_dep ⟨f,ff,value⟩ := point_codes C inj fn (fun z b h =>
    ⟨mo.transitive γ gm b (cov.1 b (pick z b h).1),(pick z b h).2⟩)
  obtain_dep ⟨q,order⟩ := test.2.2
  have eq : M.Equinumerous I X ν := ⟨q,order.2.1⟩
  obtain_dep ⟨t,th,Y,yx,ey,hit⟩ := tests.2.2 X f (equi_le C (eq.symm Z I)) ff
  obtainₛ p, part := ⟪U ↾ Y⟫ using I via Z
  have pn := part.isSetFunctionFromTo fn yx
  obtainₛ R, ran := ⟪ranₛ(p)⟫ via Z, pn
  have ra : M.MemberSubset R A := by
    intro b m
    obtain_dep ⟨z,zb⟩ := (ran b).mp m
    exact (pick z b ((part.2 z b).mp zb).2).1
  obtain_dep ⟨i,ig,T,it,_,rt⟩ := cover_small C hw (mo.mem gm) cov ra
    (transLE C (range_le C pn ran) (equi_le C ey))
  refine ⟨i,ig,T,it,t,th,Y,yx,ey,?_⟩
  intro z h
  obtain_dep ⟨j,jt,zj⟩ := hit z h
  obtain_dep ⟨b,g,zb,bg,code⟩ := value z j zj
  exact ⟨b,rt b ((ran b).mpr ⟨z,(part.2 z b).mpr ⟨h,zb⟩⟩),g,bg,j,jt,code⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
