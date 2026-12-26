import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Measurement

/-! # Internal induction over all finite measured operations

Separation is applied to the model's own operation relation. No
external enumeration of the ordinary or measured programs is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ ProgramCase.adjoin (nf : Rd_entry_d n F O) :
    Adjoinable (M := M) P μ s X Y dst.G β F := by
  apply dst.ops.induction_l (fun _ f => Adjoinable (M := M) P μ s X Y dst.G β f) ?_ ?_ nf
  · let g := dst.G
    obtainₛ Q,read := ⟪p ∈ O | ∃ i L, kpair0_sat_l(p,i,L) ∧ Adjoinable(P,μ,s,X,Y,g,β,L)⟫
    refine ⟨Q,?_⟩
    intro i L
    constructor
    · rintro ⟨p,tag,pq⟩
      haveₛ⟨po,_,_,code,h⟩ := (read p).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag code
      exact ⟨⟨p,tag,po⟩,h⟩
    · rintro ⟨⟨p,tag,po⟩,h⟩
      exact ⟨p,tag,(read p).mpr ⟨po,i,L,tag,h⟩⟩
  intro Q read i L il rule
  rcases rule with rfl | id | left | right | ⟨A,_,ia,op⟩ | ⟨j,_,less⟩
  · exact env.evaluator C dst il
  · exact env.identity C dst il id
  · exact env.coordinate C dst il left
  · exact env.coordinate C dst il right
  · obtain ⟨af,ag⟩ := (read i A).mp ia
    rcases op with test | ret | ⟨B,_,ib,form⟩
    · exact env.quantifier C dst af il test ag
    · exact env.returning C dst af il ret ag
    obtain ⟨bf,bg⟩ := (read i B).mp ib
    rcases form with zip | comp
    · exact env.pairing C dst af bf il zip ag bg
    exact env.compose C dst af bf il comp ag bg
  · rcases less with prior | ⟨A,_,ja,select⟩
    · exact ((read j L).mp prior).2
    obtain ⟨af,ag⟩ := (read j A).mp ja
    exact env.minimum C dst af il select ag

theoremₛ ProgramCase.control (miss : ¬ PlainFill (M := M) X dst.G s β)
    (nf : Rd_entry_d n F O) :
    ∃ R, Guard (M := M) P μ s X Y dst.G β R ∧ Stronger (M := M) X R F ∧
      Tracks (M := M) P μ s X R F := by
  haveₛ⟨R,g,_,r,t⟩ := env.adjoin C dst nf dst.G (env.start C dst miss)
  exact ⟨R,g,r,t⟩

theoremₛ ProgramCase.no_program (miss : ¬ PlainFill (M := M) X dst.G s β)
    (nf : Rd_entry_d n F O) : ¬ PlainFill (M := M) X F s β := by
  haveₛ⟨_,g,strong,_⟩ := env.control C dst miss nf
  rintro ⟨p,px,fill⟩
  exact g.2.2.2.2 ⟨p,px,fun U cl => fill U (strong U cl)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
