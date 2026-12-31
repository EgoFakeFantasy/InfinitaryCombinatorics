import RandomWhole
import RandomFrameStep

/-! The limit step and the full interval induction for preservation of random points. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
theoremₛ fuse {n : Nat} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (prep : Parameters Z w b F T P N E J)
    (rule : Row_rule_d pairs true w φ ρ) (it : Row_iteration_d pairs true w b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (gn : M.mem γ N) (hd : ent γ D F) (hv : ent γ V T)
    (sub : M.MemberSubset D P) (xw : M.MemberSubset x w)
    (earlier : ∀ j, M.mem j γ → Stage Z w b F T N E J x j)
    (an : M.mem α N) (ag : M.mem α γ) (hb : ent α B F) (hr : ent α R T) :
    Interval Z w b α B R D V N E J x := by
  intro m master keep τ K quot name hit Q θ bank qn valid
  have sys := it.1
  have hw := hull.1
  have row := sys.stages α B R hb hr
  have fin := sys.stages γ D V hd hv
  have link := sys.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset ag)
  have dn := hull_lookup Z hull sys.conditions.2.1 prep.fn gn hd
  obtain_dep ⟨U,uq,un⟩ := one_table Z enum onto hw row link master quot name hit valid
  obtain_dep ⟨L,W,sch⟩ := schedule Z hw sys.empty hull.2.2.2.2.1 fin.order dn uq un
  let goal := fun q => Mstr_d M D V D N q →
    Master Z w b D V N E J x q ∧ Succeeds Z w b D V Q E J x w q θ
  have run : ∀ γ₀ A y, M.IsCofinalOrdinalSequence pairs A w γ₀ →
      (∀ i a, ent i a A → M.mem a N ∧ M.mem a γ) →
      ent b α A → KPair_d M y m τ →
      ∃ X H, func H w X ∧ ent b y H ∧
        (∀ i a, ent i a H → Row_pr_thread_d pairs F T b D N A i a) ∧
        (∀ i j a c, M.SuccessorOf j i → ent i a H → ent j c H →
          Row_pr_advance_d pairs F T b D V N A L i a c) ∧
        ∀ q, M.mem q D → Fused pairs F T b D V N A H q → goal q := by
    intro γ₀ A y cof idx start code
    obtain_dep ⟨z,key⟩ := (pairs).total y θ
    have init := frame Z enum onto sys start hb hr sch.first link key code master keep quot name hit valid
      (initial_list Z sys.empty row link fin.order quot name hit valid)
    obtain_dep ⟨G,bz,series⟩ := serial Z hw sys.empty init
      (fun _ _ _ => frame_step Z enum onto hull sys prep gn hd hv sub earlier bank qn sch cof idx)
    obtain_dep ⟨X,H,seq,pr,st,mv⟩ := project_thread Z series
    refine ⟨X,H,seq,pr b z y θ bz key,st,mv,?_⟩
    intro q hq fused good
    have all : Aligned Z w b δ F T γ D V N A L Q E J x W G H q :=
      ⟨hw,sys,hd,hv,hq,prep.alpha,prep.part,bank,⟨γ₀,cof⟩,idx,series,pr,fused⟩
    exact ⟨Aligned.protect Z enum onto all sch (prep.read γ D V gn hd hv sub).1 xw good,
      (Aligned.whole Z enum onto all bz key).1⟩
  obtain_dep ⟨q,_,rest,low,done,make,_⟩ := fuse_schedule_with Z hull prep.fn prep.wn rule it
    lim gn hd hv an ag hb hr master name L goal run
  obtain_dep ⟨_,seq⟩ := sch.dense
  have good := make seq.1 sch.needs
  exact ⟨q,good,rest,low,done good⟩

/-- The iteration argument is independent of the particular factors.
Only adjacent-row preservation remains to be supplied. -/
theoremₛ of_adjacent {n : Nat} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (prep : Parameters Z w b F T D N E J)
    (rule : Row_rule_d pairs true w φ ρ) (it : Row_iteration_d pairs true w b φ ρ δ F T)
    (hd : ent γ D F) (hv : ent γ V T) (xw : M.MemberSubset x w)
    (next : Adjacent Z w b F T N E J x γ) :
    Stage Z w b F T N E J x γ := by
  apply stages Z enum onto hull it.1 hd prep next
  intro i C S lim ni ig hc hs ih
  exact fun _ _ _ => fuse Z enum onto hull prep rule it lim ni hc hs
    (it.1.links i γ C S D V hc hs hd hv ig).mem xw ih

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
