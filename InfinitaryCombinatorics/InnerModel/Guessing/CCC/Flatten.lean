import InfinitaryCombinatorics.InnerModel.Guessing.Systems

/-! # Reading an entire sequence by one function on μ × ω

The enumerations of all the entries form a set in the model. This is
essential for obtaining one ground cover rather than one external
choice of a ground set for each coordinate.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
universe u v
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Enumerates / enumerates_m (w D i f) in M using I :=
  ⟪∀ T, Formula.satisfies_orderedPairMem_iff(i,T,D) →
    Formula.satisfies_isBijectionFromTo_iff(f,w,T)⟫

set_predicate FlatValue / flatValue_m (G p x) in M using I :=
  ⟪∃ i n f, kpair_sat_l(p,i,n) ∧ Formula.satisfies_orderedPairMem_iff(i,f,G) ∧
    Formula.satisfies_orderedPairMem_iff(n,x,f)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {μ w D P : M.Domain}

theoremₛ enumerate (seq : Sequence I w μ D) :
    ∃ A G, M.IsSetFunctionFromTo I G μ A ∧
      ∀ i f, M.PairMember I i f G → Enumerates I w D i f := by
  let φ : BinarySchema 2 := ⟨closedₛ enumerates_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases w (fun _ => D),fun _ => w⟩
  have read i f : φ.denote env i f ↔ Enumerates I w D i f := readₛ enumerates_sat_l I Z.1 ..
  obtain_dep ⟨_,fn⟩ := seq.1
  apply choose_graph C φ env read
  intro i im
  obtain_dep ⟨T,_,it⟩ := fn.2.2 i im
  obtain_dep ⟨f,bij⟩ := (seq.2 i T it).2.symm Z I
  exact ⟨f,fun S is' => (fn.1.2 i T S it is') ▸ bij⟩

theoremₛ flatten (product : M.IsCartesianProduct I P μ w) (seq : Sequence I w μ D) :
    ∃ F, M.IsSetFunctionFromTo I F P μ ∧
      ∀ i T, M.PairMember I i T D → ∀ x, M.mem x T → ∃ n, M.mem n w ∧
        ∀ p, I.Codes p i n → M.PairMember I p x F := by
  obtain_dep ⟨_,fn⟩ := seq.1
  obtain_dep ⟨_,G,gn,enum⟩ := enumerate C seq
  let φ : BinarySchema 1 := ⟨closedₛ flatValue_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have read p x : φ.denote env p x ↔ FlatValue I G p x := readₛ flatValue_sat_l I Z.1 ..
  obtain_dep ⟨_,F,ff,val⟩ := choose_graph C φ env read (X := P) (by
    intro p m
    obtain_dep ⟨i,im,n,nw,code⟩ := (product p).mp m
    obtain_dep ⟨T,_,it⟩ := fn.2.2 i im
    obtain_dep ⟨f,_,edge⟩ := gn.2.2 i im
    obtain_dep ⟨x,_,nx⟩ := (enum i f edge T it).1.1.2.2 n nw
    exact ⟨x,i,n,f,code,edge,nx⟩)
  refine ⟨F,⟨ff.1,ff.2.1,?_⟩,?_⟩
  · intro p m
    obtain_dep ⟨x,_,px⟩ := ff.2.2 p m
    obtain_dep ⟨i,n,f,_,edge,nx⟩ := val p x px
    obtain_dep ⟨T,_,it⟩ := fn.2.2 i (gn.input_mem_of_pairMember edge)
    exact ⟨x,(seq.2 i T it).1 x ((enum i f edge T it).1.1.output_mem_of_pairMember nx),px⟩
  intro i T it x xt
  have im := fn.input_mem_of_pairMember it
  obtain_dep ⟨f,_,edge⟩ := gn.2.2 i im
  have bij := enum i f edge T it
  obtain_dep ⟨n,nw,nx⟩ := bij.2 x xt
  refine ⟨n,nw,?_⟩
  intro p code
  obtain_dep ⟨y,_,py⟩ := ff.2.2 p ((product p).mpr ⟨i,im,n,nw,code⟩)
  obtain_dep ⟨i',n',f',code',edge',ny⟩ := val p y py
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
  obtain rfl := gn.1.2 i f f' edge edge'
  exact (bij.1.1.1.2 n y x ny nx) ▸ py

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
