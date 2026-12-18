import RandomAdvance
import RandomShiftSeed
import RandomReadSeed

/-! Composition of strict intervals for the preservation of random points. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
/-- All rows share the two selectors and a trace of the ground
conditions. No parameters depend on the later random point. -/
structure Parameters (w b F T A N E J : M.Domain) : Prop where
  alpha : Alphabet_d pairs w E
  part : Partition_d pairs w J
  wn : M.mem w N
  fn : M.mem F N
  tn : M.mem T N
  read : Readable Z w b F T A N
  shift : ShiftReady Z w b J F T A N
  trace : ∀ α B R γ D, M.mem α N → M.mem γ N → ent α B F → ent α R T → ent γ D F →
    TrialTrace Z w b B R D N

theoremₛ parameters (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (sys : Row_system_d pairs δ F T b)
    (base : M.mem b A) (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J) :
    ∃ L, ∀ χ I N, Hsub_d pairs w χ I N → M.mem w N → M.mem F N → M.mem T N → M.mem L N →
      ∀ u v, Hlift_d M w δ F T b χ I N u v → ∀ G, M.mem G N → Check_graph_d M b G →
        (∀ γ D, ent γ D F → ∃ a, ent D a G) → Parameters Z w b F T A N E J := by
  obtain_dep ⟨P,rd⟩ := read_seed Z hw sys A
  obtain_dep ⟨Q,sh⟩ := shift_seed Z enum onto hw sys J A
  obtain_dep ⟨c,cw,_⟩ := zf_check_l M zf base w
  obtain_dep ⟨L,key⟩ := RandomTree.tag Z P Q c
  refine ⟨L,?_⟩
  intro χ I N hull wn fn tn ln u v lift G gn graph total
  obtain ⟨pn,qn,cn⟩ := tag_from Z hull ln key
  refine ⟨alpha,part,wn,fn,tn,rd χ I N hull wn fn tn pn u v lift,
    sh χ I N hull wn fn tn qn u v lift,?_⟩
  intro α B R γ D an yn hb hr hd
  obtain_dep ⟨t,dt⟩ := total γ D hd
  exact trial_trace Z hull (sys.stages α B R hb hr) (hull_lookup Z hull sys.conditions.2.1 fn an hb)
    (hull_lookup Z hull sys.relations.2.1 tn an hr)
    ⟨hull_lookup Z hull sys.conditions.2.1 fn yn hd,G,t,gn,graph,dt⟩ cw cn lift
    ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) an hb hr

/-- Composition uses an arbitrary column and the whole final order as
the dense request. The middle master need only pass the projected
test. The second interval fills in the remaining digits. -/
theoremₛ combine (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (sys : Row_system_d pairs δ F T b)
    (prep : Parameters Z w b F T A N E J)
    (an : M.mem α N) (bn : M.mem β N) (gn : M.mem γ N)
    (ab : M.MemberSubset α β) (bg : M.MemberSubset β γ)
    (hb : ent α B F) (hr : ent α R T) (hc : ent β C F) (hs : ent β S T)
    (hd : ent γ D F) (hv : ent γ V T) (sub : M.MemberSubset D A)
    (left : Interval Z w b α B R C S N E J x)
    (right : Interval Z w b β C S D V N E J x) :
    Interval Z w b α B R D V N E J x := by
  intro m master keep τ K quot name hit Q θ bank qn valid
  have hw := hull.1
  have row := sys.stages α B R hb hr
  have next := sys.stages β C S hc hs
  have fin := sys.stages γ D V hd hv
  have first := sys.links α β B R C S hb hr hc hs ab
  have last := sys.links β γ C S D V hc hs hd hv bg
  obtain_dep ⟨U,uq,un⟩ := one_table Z enum onto hw row
    (row_link_comp_l zf fin.order ab first last) master quot name hit valid
  obtain_dep ⟨i,_,hi⟩ := hw.1.1
  have dense : Dense_set_d M D V D D := by
    refine ⟨fun r h => ⟨h,fun eq => KP.mem_irrefl_d kp D (eq ▸ h)⟩,fun r h ne => ?_⟩
    exact ⟨r,below_refl_l fin.order h ne,h⟩
  obtain_dep ⟨f,tr,can⟩ := prep.shift α B R β C S γ D V an bn gn hb hr hc hs hd hv sub last
    Q U i D qn bank un ((bank U).mp uq) hi (hull_lookup Z hull sys.conditions.2.1 prep.fn gn hd) dense
  obtain_dep ⟨P,np,reserve⟩ := (prep.read β C S bn hc hs (fun a h => sub a (last.mem a h))).2
  let env := Definable.nilEnv b
  obtain_dep ⟨s,W,ξ,ms,rest,kept,qt,tk,_,record,comp⟩ :=
    advance Z enum onto hull prep.wn prep.alpha bn ab row next first last fin.order bank np reserve
      tr can (prep.trace β C S γ D bn gn hc hs hd) left master keep quot name hit valid env
  have nt := row_name_l first name
  have nf := row_name_l first valid.1
  obtain ⟨ready,transit⟩ := read_record Z hw prep.alpha next last qt nt tk nf env record
  obtain_dep ⟨q,good,sq,low,final,success⟩ := right s ms kept τ W qt nt tk Q ξ bank qn ready
  exact ⟨q,good,rest.comp_l sq ab,comp q sq low,final,
    success_before Z prep.part next fin.order last qt nt tk nf bank ready transit
      (last.below q s good.1 sq) success⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
