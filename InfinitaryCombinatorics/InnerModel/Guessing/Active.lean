import InfinitaryCombinatorics.InnerModel.Guessing.Sections

/-! # Selecting a small set of active indices

For each point of a test choose a higher selected club point. Code the
test point with that index's injection into χ. One function test then
captures infinitely many coded values, with at most countably many
chosen indices. No injectivity across different indices is assumed.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ChooseAbove / chooseAbove_m (ν s r B z b) in M using I :=
  ⟪b ∈ B ∧ z ∈ b ∧ Chosen(ν,s,r,b)⟫

set_predicate ValueAt / valueAt_m (U G z i) in M using I :=
  ⟪∃ b g, Formula.satisfies_orderedPairMem_iff(z,b,U) ∧
    Formula.satisfies_orderedPairMem_iff(b,g,G) ∧
    Formula.satisfies_orderedPairMem_iff(z,i,g)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ G H X γ B τ s r U R : M.Domain}

theoremₛ point_codes (inj : Injections I χ μ G)
    (fn : M.IsSetFunctionFromTo I U X R)
    (edges : ∀ z b, M.PairMember I z b U → M.mem b μ ∧ M.mem z b) :
    ∃ f, M.IsSetFunctionFromTo I f X χ ∧ ∀ z i, M.PairMember I z i f → ValueAt I U G z i := by
  let φ : BinarySchema 2 := ⟨closedₛ valueAt_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases U (fun _ => G),fun _ => U⟩
  have read z i : φ.denote env z i ↔ ValueAt I U G z i := readₛ valueAt_sat_l I ..
  obtain_dep ⟨_,f,ff,pick⟩ := choose_graph C φ env read (X := X) (by
    intro z h
    obtain_dep ⟨b,_,zb⟩ := fn.2.2 z h
    obtain ⟨bm,lt⟩ := edges z b zb
    obtain_dep ⟨g,bg,gi,_⟩ := inj b bm
    obtain_dep ⟨i,_,zi⟩ := gi.1.2.2 z lt
    exact ⟨i,b,g,zb,bg,zi⟩)
  refine ⟨f,⟨ff.1,ff.2.1,?_⟩,pick⟩
  intro z h
  obtain_dep ⟨i,_,zi⟩ := ff.2.2 z h
  obtain_dep ⟨b,g,zb,bg,q⟩ := pick z i zi
  obtain_dep ⟨g',_,gi,unique⟩ := inj b (edges z b zb).1
  exact ⟨i,gi.1.output_mem_of_pairMember (unique g bg ▸ q),zi⟩

theoremₛ active_indices (inj : Injections I χ μ G) (tests : FunctionTests I w ν χ H)
    (mo : M.IsOrdinal μ) (gm : M.mem γ μ) (club : Oc_club_d γ B)
    (rank : Or_subset_rank_d I B τ r) (seq : M.IsCofinalOrdinalSequence I s ν τ)
    (sub : M.MemberSubset X γ) (ty : OfType I X ν) :
    ∃ t, M.mem t H ∧ ∃ Y, M.MemberSubset Y X ∧ M.Equinumerous I Y w ∧
      ∃ A, M.MemberSubset A γ ∧ M.CardinalLessOrEqual I A w ∧
        ∀ z, M.mem z Y → ∃ b, M.mem b A ∧ M.mem b B ∧ M.mem z b ∧
          Chosen I ν s r b ∧ Tagged I G t b z := by
  let φ : BinarySchema 4 := ⟨closedₛ chooseAbove_m
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env := (⟨fun _ => ν,fun _ => ν⟩ : Env M 1).push s |>.push r |>.push B
  have read z b : φ.denote env z b ↔ ChooseAbove I ν s r B z b :=
    readₛ chooseAbove_sat_l I ..
  obtain_dep ⟨_,U,fn,pick⟩ := choose_graph C φ env read (X := X)
    (fun z h => selected_cofinal C club (mo.mem gm) rank seq (sub z h))
  obtain_dep ⟨f,ff,value⟩ := point_codes C inj fn (fun z b h =>
    ⟨mo.transitive γ gm b (club.1.1 b (pick z b h).1),(pick z b h).2.1⟩)
  obtain_dep ⟨q,order⟩ := ty
  have eq : M.Equinumerous I X ν := ⟨q,order.2.1⟩
  obtain_dep ⟨t,th,Y,yx,ey,hit⟩ := tests.2.2 X f (equi_le C (eq.symm Z I)) ff
  obtainₛ p, part := ⟪U ↾ Y⟫ using I via Z
  have pn := part.isSetFunctionFromTo fn yx
  obtainₛ A, ran := ⟪ranₛ(p)⟫ via Z, pn
  refine ⟨t,th,Y,yx,ey,A,?_,transLE C (range_le C pn ran) (equi_le C ey),?_⟩
  · intro b h
    obtain_dep ⟨z,zb⟩ := (ran b).mp h
    exact club.1.1 b (pick z b ((part.2 z b).mp zb).2).1
  intro z h
  obtain_dep ⟨i,it,zi⟩ := hit z h
  obtain_dep ⟨b,g,zb,bg,code⟩ := value z i zi
  obtain ⟨bb,lt,ch⟩ := pick z b zb
  exact ⟨b,(ran b).mpr ⟨z,(part.2 z b).mpr ⟨h,zb⟩⟩,bb,lt,ch,g,bg,i,it,code⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
